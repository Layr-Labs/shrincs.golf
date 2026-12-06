import Mathlib.Tactic
import ShrincsGolfCandidate.Caps2833.Semantics.TargetBand

set_option Elab.async false

section
namespace F5Caps2833.TopTree
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {α : Type} (leaf : Nat → α) (merge : Nat → Nat → α → α → α)

/-- The level counts upward from the deep leaves. Depth-eight indices 62 through 255
are shallow WOTS leaves. Depth-eight indices zero through 61 combine deep leaves. -/
def row : Nat → Nat → α
 | 0,i => leaf i
 | d+1,i => if d=0 ∧ 62 ≤ i then leaf (i+62)
     else merge (d+1) i (row d (2*i)) (row d (2*i+1))

def climb : Nat → Nat → Nat → α → α
 | 0,_,_,x => x
 | k+1,d,i,x =>
    let j := i/2
    let x' := if i%2=0 then merge (d+1) j x (row leaf merge d (i+1))
              else merge (d+1) j (row leaf merge d (i-1)) x
    climb k (d+1) j x'

theorem one (d i : Nat) (valid : d=0 → i<124) :
    (if i%2=0 then merge (d+1) (i/2) (row leaf merge d i) (row leaf merge d (i+1))
     else merge (d+1) (i/2) (row leaf merge d (i-1)) (row leaf merge d i)) =
    row leaf merge (d+1) (i/2) := by
   rw [row]
   have active : ¬(d=0 ∧ 62 ≤ i/2) := by omega
   rw [if_neg active]
   split <;> rename_i h
   · rw [show 2*(i/2)=i by omega]
   · rw [show 2*(i/2)=i-1 by omega,show i-1+1=i by omega]

theorem climb_exact (k d i : Nat) (valid : d=0 → i<124) :
    climb leaf merge k d i (row leaf merge d i) = row leaf merge (d+k) (i/2^k) := by
  induction k generalizing d i with
  | zero => simp [climb]
  | succ k ih =>
    simp only [climb,one leaf merge d i valid]
    rw [ih (d+1) (i/2) (by omega),Nat.div_div_eq_div_mul,
       show d+1+k=d+(k+1) by omega,pow_succ, Nat.mul_comm 2 (2^k)]

theorem deep_path (o : Fin 124) :
    climb leaf merge 9 0 o.val (leaf o.val) = row leaf merge 9 0 := by
  change climb leaf merge 9 0 o.val (row leaf merge 0 o.val)=_
  rw [climb_exact leaf merge 9 0 o.val (fun _=>o.isLt)]
  have h := o.isLt
  have hz : o.val/2^9=0 := by omega
  rw [hz]

theorem short_path (o : Fin 194) :
    climb leaf merge 8 1 (o.val+62) (leaf (o.val+124)) = row leaf merge 9 0 := by
  have a : row leaf merge 1 (o.val+62) = leaf (o.val+124) := by
    simp [row,show o.val+62+62=o.val+124 by omega]
  rw [←a,climb_exact leaf merge 8 1 (o.val+62) (by omega)]
  have h:=o.isLt
  have hz : (o.val+62)/2^8=0 := by omega
  rw [hz]

#print axioms deep_path
#print axioms short_path
end F5Caps2833.TopTree
end

section
namespace F5Caps2833.HonestLayer
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {α β : Type}

def chain (step : Nat → α → α) (start : Nat) : Nat → α → α
 | 0,x => x
 | k+1,x => chain step (start+1) k (step start x)

theorem chain_append (step : Nat → α → α) (a b s : Nat) (x : α) :
    chain step (s+a) b (chain step s a x) = chain step s (a+b) x := by
   induction a generalizing s x with
   | zero => simp [chain]
   | succ a ih =>
     rw [Nat.succ_add,chain,chain,show s+(a+1)=s+1+a by omega]
     exact ih (s+1) (step s x)

def verifyEndpoints {L : Nat} (step : Fin L → Nat → α → α) (width digit : Fin L → Nat)
    (opened : Fin L → α) : Fin L → α :=
  fun i => chain (step i) (digit i) (width i-digit i) (opened i)

def openEndpoints {L : Nat} (step : Fin L → Nat → α → α) (digit : Fin L → Nat)
    (seeds : Fin L → α) : Fin L → α := fun i=>chain (step i) 0 (digit i) (seeds i)

theorem endpoints_match {L : Nat} (step : Fin L → Nat → α → α) (width digit : Fin L → Nat)
    (fits : ∀ i, digit i ≤ width i) (seeds : Fin L → α) :
    verifyEndpoints step width digit (openEndpoints step digit seeds) = openEndpoints step width seeds := by
  funext i;unfold verifyEndpoints openEndpoints
  have a := chain_append (step i) (digit i) (width i-digit i) 0 (seeds i)
  simpa [Nat.add_sub_of_le (fits i)] using a

/-- Signer deterministically binds the first sibling into the target quotient of the
fixed-sum rank. The same division reconstructs both the decoded rank and original sibling. -/
theorem carried_sibling (D C auth : Nat) (hd : 0<D) (hc : 0<C) (rank : Fin C) :
    let raw := 1+(auth%D)*C+rank.val
    (auth/D*D+((raw-1)/C), (raw-1)%C) = (auth,rank.val) := by
  dsimp only
  have h := TargetBand.decoder_canonical hc (auth%D) rank
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  rw [h1,h2,Nat.mul_comm (auth/D) D,Nat.div_add_mod]

theorem compressed_layer {L C : Nat} (D auth : Nat) (hd : 0<D) (hc : 0<C) (r : Fin C)
    (step : Fin L → Nat → α → α) (width : Fin L → Nat) (digits : Nat → Fin L → Nat)
    (fits : ∀ i, digits r.val i ≤ width i) (seeds : Fin L → α)
    (authenticate : (Fin L → α) → Nat → β) :
    let raw := 1+(auth%D)*C+r.val
    authenticate (verifyEndpoints step width (digits ((raw-1)%C)) (openEndpoints step (digits r.val) seeds))
      (auth/D*D+((raw-1)/C)) = authenticate (openEndpoints step width seeds) auth := by
  dsimp only
  have h := carried_sibling D C auth hd hc r
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  rw [h1,h2,endpoints_match step width (digits r.val) fits seeds]

/-- Full lower XMSS tree. The top has its own mixed-stop recurrence in TopTree. -/
def full (leaf : Nat → α) (merge : Nat → Nat → α → α → α) : Nat → Nat → α
 | 0,i => leaf i
 | d+1,i => merge (d+1) i (full leaf merge d (2*i)) (full leaf merge d (2*i+1))

def climb (merge : Nat → Nat → α → α → α) (siblings : Nat → Nat → α) : Nat → Nat → Nat → α → α
 | 0,_,_,x => x
 | k+1,d,i,x =>
   let j := i/2
   let y := if i%2=0 then merge (d+1) j x (siblings d (i+1))
            else merge (d+1) j (siblings d (i-1)) x
   climb merge siblings k (d+1) j y

theorem full_step (leaf : Nat → α) (merge : Nat → Nat → α → α → α) (d i : Nat) :
    (if i%2=0 then merge (d+1) (i/2) (full leaf merge d i) (full leaf merge d (i+1))
     else merge (d+1) (i/2) (full leaf merge d (i-1)) (full leaf merge d i)) =
     full leaf merge (d+1) (i/2) := by
  rw [full];split <;> rename_i h
  · rw [show 2*(i/2)=i by omega]
  · rw [show 2*(i/2)=i-1 by omega,show i-1+1=i by omega]

theorem normal_climb (leaf : Nat → α) (merge : Nat → Nat → α → α → α) (k d i : Nat) :
    climb merge (full leaf merge) k d i (full leaf merge d i) = full leaf merge (d+k) (i/2^k) := by
  induction k generalizing d i with
  | zero=>simp [climb]
  | succ k ih=>
    simp only [climb,full_step]
    rw [ih,Nat.div_div_eq_div_mul,show d+1+k=d+(k+1) by omega,pow_succ,Nat.mul_comm 2 (2^k)]

theorem normal_path (leaf : Nat → α) (merge : Nat → Nat → α → α → α) (k : Nat) (i : Fin (2^k)) :
    climb merge (full leaf merge) k 0 i.val (leaf i.val) = full leaf merge k 0 := by
  change climb merge (full leaf merge) k 0 i.val (full leaf merge 0 i.val)=_
  rw [normal_climb,Nat.zero_add,Nat.div_eq_of_lt i.isLt]

#print axioms compressed_layer
#print axioms normal_path
end F5Caps2833.HonestLayer
end
