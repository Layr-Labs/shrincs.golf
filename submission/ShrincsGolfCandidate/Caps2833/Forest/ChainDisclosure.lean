import ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
import ShrincsGolfCandidate.Caps2833.Security.ForestChain
import ShrincsGolfCandidate.Caps2833.Security.ForestCoverage

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
open ShrincsGolf Forest F5Caps2833.Address F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 320000

def shift (a : Slot) := if a.col.val=depth a.row then 24 else 28

def tag (a : Slot) :=
  if a.col.val=depth a.row then
    4+(256*a.row.val+4096*a.owner)+a.idx*2^20
  else
    12+(256*a.row.val+4096*a.owner)+a.col.val*2^20+a.idx*2^23

def request (a : Slot) (k x : Nat) :=
  nodeQuery (flat a.site) (tag a+k*2^(shift a)) x 0 false

theorem guard_request {raw : BitVec 256} {d : Decoded} (ok : decode raw=some d)
    (r : Fin 12) (j : Fin 5) (g : j.val=depth r) (k x : Nat) :
    request (cut (receipt d) r j) k x=nodeQuery (flat d.position)
      (4+(256*r.val+4096*ownerAt d r)+d.leaves r*2^20+k*2^24) x 0 false := by
  simp only [request,tag,shift,cut,chosen,g,if_true,exact_owner ok,exact_edge ok]
  rfl

theorem sibling_request {raw : BitVec 256} {d : Decoded} (ok : decode raw=some d)
    (r : Fin 12) (j : Fin 5) (g : j.val<depth r) (k x : Nat) :
    request (cut (receipt d) r j) k x=nodeQuery (flat d.position)
      (12+(256*r.val+4096*ownerAt d r)+j.val*2^20+
        ((d.leaves r >>> (rowDepth r.val-(j.val+1))) ^^^ 1)*2^23+k*2^28) x 0 false := by
  simp only [request,tag,shift,cut,Nat.ne_of_lt g,if_false,exact_owner ok,sibling_cut ok r j g]
  rfl

def value (h : Hash) (a : Slot) (seed k : Nat) :=
  chainM (m:=Id) h (flat a.site) (tag a) (shift a) 0 seed k

theorem advance_value (h : Hash) (a : Slot) (seed k : Nat) :
    value h a seed (k+1)=project false (h (request a k (value h a seed k))) := by
  unfold value
  rw [ForestChain.append h _ _ _ 0 seed k 1,Nat.zero_add]
  rfl

/-- Each exception bears either the initial node, the exact recorded canonical input, or
two distinct raw frames with equal projected answers at a particular chain phase. -/
inductive Exception (h : Hash) (a : Slot) (seed : Nat) (qs : List Query)
    (known : Nat → Nat → Prop) (unissued : Prop) (i : Nat) : Prop
  | initial (seen : known 0 seed) (hidden : unissued)
  | target (j : Nat) (bound : j < i) (seen : request a j (value h a seed j)∈qs)
      (hidden : ¬known j (value h a seed j))
  | equalAnswer (j : Nat) (bound : j < i) (q : Query) (seen : q∈qs)
      (distinct : q≠request a j (value h a seed j))
      (answer : project false (h q)=project false (h (request a j (value h a seed j))))

theorem Exception.next {h a seed qs known unissued j} (e : Exception h a seed qs known unissued j) :
    Exception h a seed qs known unissued (j+1) := by
  cases e with
  | initial seen hidden=>exact .initial seen hidden
  | target j lt seen hidden=>exact .target j (by omega) seen hidden
  | equalAnswer j lt q seen ne eq=>exact .equalAnswer j (by omega) q seen ne eq

/-- Input to this deterministic reduction is the provenance of each known projected output:
an issued cut or a raw answer drawn from the supplied attacker-owned log. -/
theorem disclosed_or_exception (h : Hash) (hist : List Receipt) (cap : Caps) (a : Slot)
    (seed : Nat) (qs : List Query) (known : Nat→Nat→Prop) (i : Nat)
    (origin : ∀j < i, known (j+1) (value h a seed (j+1)) →
      Issued hist cap a (j+1) ∨ ∃q∈qs,project false (h q)=value h a seed (j+1))
    (seen : known i (value h a seed i)) :
    Available hist cap a i ∨ Exception h a seed qs known (¬Issued hist cap a 0) i := by
  classical
  induction i with
  | zero =>
    by_cases start : Issued hist cap a 0
    · exact .inl (.start start)
    · exact .inr (.initial seen start)
  | succ i ih =>
    rcases origin i (by omega) seen with start|⟨q,mem,eq⟩
    · exact .inl (.start start)
    rw [advance_value] at eq
    by_cases same : q=request a i (value h a seed i)
    · subst q
      by_cases prior : known i (value h a seed i)
      · rcases ih (fun j lt=>origin j (by omega)) prior with prior|e
        · exact .inl (.advance prior)
        · exact .inr e.next
      · exact .inr (.target i (by omega) mem prior)
    · exact .inr (.equalAnswer i (by omega) q mem same eq)

#print axioms guard_request
#print axioms sibling_request
#print axioms disclosed_or_exception
end ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
open ShrincsGolf Forest F5Caps2833.Occupancy Disclosure ForestReceipt
set_option autoImplicit false
set_option maxHeartbeats 320000

def active (r : Fin 12) (c : Fin 5) := c.val < rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0)
def phase (d : Decoded) (r : Fin 12) (c : Fin 5) :=
  ((rowCaps d.route r.val)[c.val]?).getD 0-d.digits r c.val

theorem decoded_coverage (h : Hash) (hist : List Receipt) (qs : List Query) (seed : Slot→Nat)
    (known : Slot→Nat→Nat→Prop) {raw : BitVec 256} {d : Decoded} (ok : decode raw=some d)
    (origins : ∀r c, active r c → let a:=cut (receipt d) r c
      ∀ j < phase d r c, known a (j+1) (value h a (seed a) (j+1)) →
        Issued hist caps a (j+1) ∨ ∃q∈qs,project false (h q)=value h a (seed a) (j+1))
    (seen : ∀r c, active r c → let a:=cut (receipt d) r c
      known a (phase d r c) (value h a (seed a) (phase d r c))) :
    bgsCoveredList hist (receipt d) ∨ ∃r c, active r c ∧
      let a:=cut (receipt d) r c
      Exception h a (seed a) qs (known a) (¬Issued hist caps a 0) (phase d r c) := by
  classical
  by_cases allIssued : ∀r c, active r c → Available hist caps (cut (receipt d) r c) (phase d r c)
  · exact .inl (signed_coverage ok allIssued)
  push_neg at allIssued
  obtain ⟨r,c,act,absent⟩:=allIssued
  let a:=cut (receipt d) r c
  exact .inr ⟨r,c,act,(disclosed_or_exception h hist caps a (seed a) qs (known a) (phase d r c)
    (origins r c act) (seen r c act)).resolve_left absent⟩
#print axioms decoded_coverage
end ShrincsGolfCandidate.Caps2833.Security.ChainDisclosure
end
