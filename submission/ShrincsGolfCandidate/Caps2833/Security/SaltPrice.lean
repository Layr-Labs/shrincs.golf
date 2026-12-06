import ShrincsGolfCandidate.Caps2833.Security.Source
import ShrincsGolfCandidate.Caps2833.Forest.Properties
import ShrincsGolfCandidate.Caps2833.Semantics.OracleSites
import ShrincsGolfCandidate.Caps2833.Security.RankBinding
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Security.OpeningBinding

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.Salt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev hiRadix : Nat := 20310671369487515648
abbrev highCount : Nat := (2^192+hiRadix-1)/hiRadix

/-- Salt at a specified counter on the physical XOR walk. -/
def trial (v : BitVec 256) (c : Fin (2^64)) : Nat :=
  ((v.toNat%2^64) ^^^ c.val) + 2^64*((v.toNat/2^64)%hiRadix)

def fiber (s : Nat) (c : Fin (2^64)) := Finset.univ.filter (fun v : BitVec 256 => trial v c=s)

theorem card_bound (s : Nat) (c : Fin (2^64)) : (fiber s c).card ≤ highCount := by
  let encode (v : ↥(fiber s c)) : Fin highCount :=
    ⟨(v.val.toNat/2^64)/hiRadix,by have hv:=v.val.isLt;dsimp [highCount,hiRadix];omega⟩
  have inj : Function.Injective encode := by
    intro x y he
    have q : x.val.toNat/2^64/hiRadix = y.val.toNat/2^64/hiRadix := congrArg Fin.val he
    have sx : trial x.val c=s := (Finset.mem_filter.mp x.property).2
    have sy : trial y.val c=s := (Finset.mem_filter.mp y.property).2
    have e:=sx.trans sy.symm
    have small (v : BitVec 256) : (v.toNat%2^64) ^^^ c.val < 2^64 :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) c.isLt
    have a:=small x.val;have b:=small y.val
    unfold trial at e
    have same : (x.val.toNat%2^64) ^^^ c.val=(y.val.toNat%2^64) ^^^ c.val := by omega
    have low : x.val.toNat%2^64=y.val.toNat%2^64 := by
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using congrArg (fun z : Nat=>z ^^^ c.val) same
    have high : x.val.toNat/2^64 % hiRadix = y.val.toNat/2^64 % hiRadix := by omega
    apply Subtype.ext;apply BitVec.eq_of_toNat_eq
    dsimp [hiRadix] at high q
    omega
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective encode inj

theorem single (s : Nat) (c : Fin (2^64)) :
    Pr[fun v : BitVec 256 => trial v c=s | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal (F5Caps2833.Fees.salt : ℝ) := by
  rw [probEvent_uniformSample]
  change ((fiber s c).card : ℝ≥0∞) / _ ≤ _
  have denom : Fintype.card (BitVec 256)=2^256 := by simp
  rw [denom,Nat.cast_pow,Nat.cast_ofNat]
  have upper : ((fiber s c).card : ℝ≥0∞) ≤ (highCount : ℝ≥0∞) := Nat.cast_le.mpr (card_bound s c)
  apply (ENNReal.div_le_div_right upper ((2:ℝ≥0∞)^256)).trans_eq
  have transfer : ((highCount : Nat):ℝ≥0∞)/(2:ℝ≥0∞)^256=ENNReal.ofReal ((highCount:ℝ)/2^256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
  have qeq : ((highCount : Nat):ℚ)/2^256=F5Caps2833.Fees.salt := by decide +kernel
  have req : ((highCount : Nat):ℝ)/2^256=(F5Caps2833.Fees.salt:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] using congrArg (fun x:ℚ=>(x:ℝ)) qeq
  exact transfer.trans (congrArg ENNReal.ofReal req)

#print axioms single
end ShrincsGolfCandidate.Caps2833.Security.Salt
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.Salt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem actual (v : BitVec 256) (c : Fin (2^64)) :
    Forest.initialSalt v ^^^ c.val=trial v c := by
   let x:=Forest.initialSalt v
   have word : Forest.word64 v 0=v.toNat%2^64 := by simp [Forest.word64,BitVec.extractLsb'_toNat]
   have seed : x=v.toNat%2^64+2^64*(v.toNat/2^64%hiRadix) := by
     simp only [x,Forest.initialSalt,word,hiRadix]
   have low : (x^^^c.val)%2^64=(x%2^64)^^^(c.val%2^64) := by
     apply Nat.eq_of_testBit_eq; intro i
     simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor]
     cases decide (i<64) <;> simp
   have hz : c.val >>> 64 = 0 := by rw [Nat.shiftRight_eq_div_pow];exact Nat.div_eq_of_lt c.isLt
   have hh : (x^^^c.val)/2^64=x/2^64 := by
     rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib,hz,Nat.xor_zero,Nat.shiftRight_eq_div_pow]
   have cm : c.val%2^64=c.val:=Nat.mod_eq_of_lt c.isLt
   have loeq : x%2^64=v.toNat%2^64 := by omega
   have hieq : x/2^64=v.toNat/2^64%hiRadix := by omega
   rw [cm,loeq] at low
   rw [hieq] at hh
   change (x^^^c.val)=((v.toNat%2^64)^^^c.val)+2^64*(v.toNat/2^64%hiRadix)
   omega

theorem physical_trial (target : Nat) (c : Fin (2^25)) :
    Pr[fun v : BitVec 256=>Forest.initialSalt v ^^^ c.val=target | ($ᵗ BitVec 256)] ≤
      ENNReal.ofReal (F5Caps2833.Fees.salt:ℝ) := by
  let i : Fin (2^64):=⟨c.val,lt_trans c.isLt (by decide)⟩
  have eq (v:BitVec 256) : Forest.initialSalt v^^^c.val=trial v i :=actual v i
  simp only [eq]
  exact single _ _

#print axioms physical_trial
end ShrincsGolfCandidate.Caps2833.Security.Salt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.FirstHit
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Good := {x : BitVec 256 // (Forest.decode x).isSome=true}
abbrev Bad := {x : BitVec 256 // (Forest.decode x).isSome=false}
abbrev Raw (n:Nat) := Fin n→BitVec 256

def IsFirst {n:Nat} (t:Raw n) (i:Fin n) :=
    (Forest.decode (t i)).isSome=true ∧ ∀j:Fin n,j.val < i.val→(Forest.decode (t j)).isSome=false

abbrev Rows {n:Nat} (i:Fin n) := {t:Raw n // IsFirst t i}
abbrev Rest {n:Nat} (i:Fin n) := (Fin i.val→Bad) × (Fin (n-(i.val+1))→BitVec 256)

def prefixIndex {n:Nat} (i:Fin n) (x:Fin i.val) : Fin n := ⟨x.val,x.isLt.trans i.isLt⟩
def suffixIndex {n:Nat} (i:Fin n) (x:Fin (n-(i.val+1))) : Fin n := ⟨i.val+1+x.val,by have a:=i.isLt;have b:=x.isLt;omega⟩

def take {n:Nat} (i:Fin n) (t:Rows i) : Good×Rest i :=
  (⟨t.val i,t.property.1⟩,
   (fun j=>⟨t.val (prefixIndex i j),t.property.2 _ j.isLt⟩),fun j=>t.val (suffixIndex i j))

def rebuild {n:Nat} (i:Fin n) (x:Good×Rest i) (j:Fin n) : BitVec 256 :=
  if lo:j.val < i.val then (x.2.1 ⟨j.val,lo⟩).val
  else if eq : j=i then x.1.val
  else x.2.2 ⟨j.val-(i.val+1),by have a:=j.isLt;have b:=i.isLt;have v:j.val≠i.val:=fun e=>eq (Fin.ext e);omega⟩

theorem atHit {n:Nat} (i:Fin n) (x:Good×Rest i) : rebuild i x i=x.1.val := by simp [rebuild]
theorem before {n:Nat} (i:Fin n) (x:Good×Rest i) (j:Fin i.val) :
    rebuild i x (prefixIndex i j)=(x.2.1 j).val := by simp [rebuild,prefixIndex,j.isLt]
theorem after {n:Nat} (i:Fin n) (x:Good×Rest i) (j:Fin (n-(i.val+1))) :
    rebuild i x (suffixIndex i j)=x.2.2 j := by
   have lt:¬ (suffixIndex i j).val < i.val:=by dsimp only [suffixIndex];omega
   have neq:suffixIndex i j≠i:=by intro e;have h:=congrArg Fin.val e;dsimp [suffixIndex] at h;omega
   rw [rebuild,dif_neg lt,dif_neg neq]
   apply congrArg x.2.2
   apply Fin.ext
   dsimp only [suffixIndex];omega

/-- At each possible first acceptance time, the successful SHA answer is an
independent uniform accepted word. The clamped prefix contains precisely the
failed cells; the unread suffix retains every unconstrained raw cell. -/
def split {n:Nat} (i:Fin n) : Rows i ≃ Good×Rest i where
  toFun:=take i
  invFun x:=⟨rebuild i x,by
     constructor
     · rw [atHit];exact x.1.property
     · intro j lt
       rw [rebuild,dif_pos lt]
       exact (x.2.1 ⟨j.val,lt⟩).property⟩
  left_inv t:=by
     apply Subtype.ext;funext j
     change rebuild i (take i t) j=t.val j
     by_cases lo:j.val < i.val
     · rw [rebuild,dif_pos lo];rfl
     · by_cases eq:j=i
       · subst j;rw [atHit];rfl
       · rw [rebuild,dif_neg lo,dif_neg eq]
         apply congrArg t.val;apply Fin.ext
         have v:j.val≠i.val:=fun e=>eq (Fin.ext e)
         dsimp [take,suffixIndex];omega
  right_inv x:=by
     apply Prod.ext
     · apply Subtype.ext;exact atHit i x
     · apply Prod.ext
       · funext j;apply Subtype.ext;exact before i x j
       · funext j;exact after i x j

theorem raw_coordinate {n:Nat} (i:Fin n) (r:Rows i) : ((split i r).1).val=r.val i:=rfl

def selected_fiber {n:Nat} (i:Fin n) (g:Good) :
    {r:Rows i // (split i r).1=g} ≃ Rest i where
   toFun r:=(split i r.val).2
   invFun s:=⟨(split i).symm (g,s),by rw [(split i).apply_symm_apply]⟩
   left_inv r:=by apply Subtype.ext;apply (split i).injective;rw [(split i).apply_symm_apply]; exact Prod.ext r.property.symm rfl
   right_inv s:=by change ((split i) ((split i).symm (g,s))).2=s;rw [(split i).apply_symm_apply]

#print axioms split
#print axioms selected_fiber
end
end ShrincsGolfCandidate.Caps2833.Security.FirstHit
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.FirstHit
open ShrincsGolf Forest
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

def row (h:Hash) (msg:Message) (initial beginAt n:Nat) : Raw n :=
  fun i=>h (hmsgQuery (initial ^^^ (beginAt+i.val)) msg)

def trial (h:Hash) (msg:Message) (initial i:Nat) : Option Decoded :=
  decode (h (hmsgQuery (initial^^^i) msg))

def first {A:Type} (t:Nat→Option A) (salt:Nat→Nat) (k:Nat) : Nat→Option (Nat×Nat×A)
 | 0=>none
 | n+1=>match t k with
   | some d=>some (salt k,k+1,d)
   | none=>first t salt (k+1) n

theorem first_at {A:Type} (t:Nat→Option A) (salt:Nat→Nat) (k n i:Nat) (d:A) (lt:i < n)
    (earlier:∀j,j < i→t (k+j)=none) (hit:t (k+i)=some d) :
    first t salt k n=some (salt (k+i),k+i+1,d) := by
   induction n generalizing k i with
   | zero=>omega
   | succ n ih=>
     cases i with
     | zero=>simp only [Nat.add_zero] at hit ⊢;rw [first,hit]
     | succ i=>
       have start:=earlier 0 (Nat.zero_lt_succ i)
       rw [Nat.add_zero] at start
       rw [first,start]
       have skip (j:Nat) (hj:j < i) : t (k+1+j)=none := by
         rw [show k+1+j=k+(j+1) by omega];exact earlier _ (by omega)
       have add:k+1+i=k+(i+1):=by omega
       have hit':t (k+1+i)=some d:=by rw [add];exact hit
       simpa only [add] using ih (k+1) i (by omega) skip hit'

private theorem id_bind {A B:Type} (a:Id A) (b:A→Id B) : (a >>= b)=b a:=rfl

theorem faithful (h:Hash) (msg:Message) (initial k n:Nat) :
    seekSalt (m:=Id) h msg initial k n=first (trial h msg initial) (fun j=>initial^^^j) k n := by
   induction n generalizing k with
   | zero=>rfl
   | succ n ih=>
      simp only [seekSalt,id_bind,first,trial]
      cases e:trial h msg initial k with
      | none=>
        change decode (h (hmsgQuery (initial^^^k) msg))=none at e
        rw [e];exact ih (k+1)
      | some v=>
        change decode (h (hmsgQuery (initial^^^k) msg))=some v at e
        rw [e];rfl

theorem seek_on_fiber (h:Hash) (msg:Message) (initial n:Nat) (i:Fin n)
    (ok:IsFirst (row h msg initial 0 n) i) :
    ∃d,trial h msg initial i.val=some d ∧
        seekSalt (m:=Id) h msg initial 0 n=some (initial^^^i.val,i.val+1,d) := by
   have r (j:Fin n) : row h msg initial 0 n j=h (hmsgQuery (initial^^^j.val) msg) := by
      unfold row;rw [Nat.zero_add]
   have present:=ok.1
   rw [r] at present
   change (trial h msg initial i.val).isSome=true at present
   cases e:trial h msg initial i.val with
   | none=>rw [e] at present;cases present
   | some d=>
     refine ⟨d,rfl,?_⟩
     have miss (j:Nat) (hj:j < i.val) : trial h msg initial (0+j)=none := by
       have hm:=ok.2 ⟨j,hj.trans i.isLt⟩ hj
       rw [r] at hm
       rw [Nat.zero_add]
       change (trial h msg initial j).isSome=false at hm
       cases he:trial h msg initial j with
       | none=>rfl
       | some val=>rw [he] at hm;cases hm
     rw [faithful]
     simpa only [Nat.zero_add] using first_at (trial h msg initial) (fun j=>initial^^^j) 0 n i.val d i.isLt miss (by rw [Nat.zero_add];exact e)

#print axioms faithful
#print axioms seek_on_fiber
end
end ShrincsGolfCandidate.Caps2833.Security.FirstHit
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.SecretRead
noncomputable section
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5Caps2833.OracleSites
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def reads {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ k => q :: k (h q)) p

theorem congr_on_reads {α : Type} (p : OracleComp HashSpec α) (h g : Hash)
    (same : ∀ q ∈ reads h p, h q = g q) :
    evalWithAnswerFn h p = evalWithAnswerFn g p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    have head : h q = g q := same q (List.mem_cons_self ..)
    change evalWithAnswerFn h (f (h q)) = evalWithAnswerFn g (f (g q))
    rw [←head]
    exact ih (h q) (fun u hu => same u (List.mem_cons_of_mem q hu))

def Hits (s : Key) (qs : List Query) : Prop := ∃ q ∈ qs, ∃ x : Point, query s x=q

theorem one (q : Query) :
    (Finset.univ.filter (fun s : Key => ∃ x : Point, query s x=q)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hb).2
  exact (query_inj (hx.trans hy.symm)).1

theorem trace_count (qs : List Query) :
    (Finset.univ.filter (fun s : Key => Hits s qs)).card ≤ qs.length := by
  classical
  induction qs with
  | nil => simp [Hits]
  | cons q qs ih =>
    let A := Finset.univ.filter (fun s : Key => ∃ x : Point, query s x=q)
    let B := Finset.univ.filter (fun s : Key => Hits s qs)
    have eq : Finset.univ.filter (fun s : Key => Hits s (q::qs)) = A ∪ B := by
      apply Finset.ext
      intro s
      have hc : Hits s (q::qs) ↔ (∃ x : Point, query s x=q) ∨ Hits s qs := by
        constructor
        · rintro ⟨u,hu,src⟩
          rcases List.mem_cons.mp hu with eq|tail
          · exact Or.inl (eq ▸ src)
          · exact Or.inr ⟨u,tail,src⟩
        · rintro (head|⟨u,tail,src⟩)
          · exact ⟨q,List.mem_cons_self ..,head⟩
          · exact ⟨u,List.mem_cons_of_mem q tail,src⟩
      constructor
      · intro hs
        have hh : Hits s (q::qs) := (Finset.mem_filter.mp hs).2
        apply Finset.mem_union.mpr
        exact (hc.mp hh).imp (fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
          (fun m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩)
      · intro hs
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,hc.mpr ?_⟩
        rcases Finset.mem_union.mp hs with ma|mb
        · left;exact (Finset.mem_filter.mp ma).2
        · right;exact (Finset.mem_filter.mp mb).2
    rw [eq]
    exact (Finset.card_union_le ..).trans (by have a:=one q; change A.card ≤1 at a; change B.card≤_ at ih; simp only [List.length_cons];omega)

/-- Log entries that could be a private-packet address for any seed. A public
chain, compressor, Merkle node or digest at a different tag incurs no key fee. -/
noncomputable def probes (qs : List Query) :=
  qs.filter (fun q => decide (∃ (s : Key) (x : Point), F5Caps2833.OracleSites.query s x=q))

theorem hits_probes (s : Key) (qs : List Query) : Hits s qs ↔ Hits s (probes qs) := by
  constructor
  · rintro ⟨q,mem,x,eq⟩
    exact ⟨q,List.mem_filter.mpr ⟨mem,decide_eq_true (show ∃ s x, F5Caps2833.OracleSites.query s x=q from ⟨s,x,eq⟩)⟩,x,eq⟩
  · rintro ⟨q,mem,x,eq⟩
    exact ⟨q,(List.mem_filter.mp mem).1,x,eq⟩

theorem probe_count (qs : List Query) :
    (Finset.univ.filter (fun s : Key => Hits s qs)).card ≤ (probes qs).length := by
  have eq : Finset.univ.filter (fun s : Key => Hits s qs) = Finset.univ.filter (fun s : Key => Hits s (probes qs)) := by
    apply Finset.filter_congr
    exact fun s _ => hits_probes s qs
  rw [eq]; exact trace_count _

theorem trace_probability (qs : List Query) :
    Pr[fun s : Key => Hits s qs | ($ᵗ Key)] ≤ qs.length/(2:ℝ≥0∞)^128 := by
  classical
  rw [probEvent_uniformSample]
  simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast trace_count qs) _

/-- After replacing correlated private cells with a separate table, any hash program
that distinguishes the two public oracles must have read its hidden 128-bit seed. -/
theorem adaptive_replacement {α : Type} [DecidableEq α] (p : OracleComp HashSpec α)
    (h : Hash) (g : Key → Hash)
    (same : ∀ s q, (∀ x : Point, query s x ≠ q) → h q = g s q) :
    Pr[fun s : Key => evalWithAnswerFn h p ≠ evalWithAnswerFn (g s) p | ($ᵗ Key)] ≤
        (reads h p).length/(2:ℝ≥0∞)^128 := by
  apply le_trans _ (trace_probability (reads h p))
  apply probEvent_mono
  intro s _ ne
  by_contra absent
  apply ne
  apply congr_on_reads
  intro q hq
  exact same s q (fun x eq => absent ⟨q,hq,x,eq⟩)

#print axioms adaptive_replacement
end
end ShrincsGolfCandidate.Caps2833.Security.SecretRead
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2837.PrivateGroup
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def mean {X : Type} [Fintype X] (f : X → ℚ) : ℚ := (∑ x,f x) / Fintype.card X
def indicator (b : Bool) : ℚ := if b then 1 else 0

theorem mean_le {X : Type} [Fintype X] (f g : X → ℚ) (le : ∀ x,f x≤g x) :
    mean f ≤ mean g := div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => le x)) (Nat.cast_nonneg _)

theorem mean_add {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x=>f x + g x)=mean f+mean g := by rw [mean, Finset.sum_add_distrib, add_div];rfl

theorem mean_const {X : Type} [Fintype X] [Nonempty X] (q : ℚ) :
    mean (fun _ : X=>q)=q := by
  rw [mean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

theorem commute {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℚ) :
    mean (fun x=>mean (f x)) = mean (fun y=>mean (fun x=>f x y)) := by
  simp only [mean,←Finset.sum_div,div_div]
  rw [Finset.sum_comm,mul_comm]

/-- Independently sampled full oracle, overlaid with the true correlated private
cells. Every query outside the selected seed's physical packet address set
continues to read the independent oracle bit for bit. -/
def masked (h : Hash) (s : Key) (pad : Pads) (w : Worlds) : Hash :=
  restore s pad (fun q=>(h q.val).toFin) (fun p=>(w p).1)

theorem outside (h : Hash) (s : Key) (pad : Pads) (w : Worlds)
    (q : Query) (free : ∀x:Point, F5Caps2833.OracleSites.query s x≠q) :
    h q = masked h s pad w q := by
  have clear : q∉Set.range (emb s) := by rintro ⟨x,eq⟩;exact free x eq
  let cells := fun p : Packet=>(pad p,(w p).1)
  let rest : Outside s := fun z=>(h z.val).toFin
  have inv := (split s).apply_symm_apply (cells,rest)
  have ex := congrFun (congrArg Prod.snd inv) ⟨q,clear⟩
  apply BitVec.eq_of_toFin_eq
  exact ex.symm

theorem fixed_program {A : Type} (h : Hash) (pad : Pads) (w : Worlds)
    (prog : OracleComp HashSpec A) (success : A → Bool) :
    mean (fun s : Key=>indicator (success (evalWithAnswerFn (masked h s pad w) prog))) ≤
      indicator (success (evalWithAnswerFn h prog)) + (SecretRead.probes (SecretRead.reads h prog)).length/(2:ℚ)^128 := by
  let qs:=SecretRead.reads h prog
  let b:=success (evalWithAnswerFn h prog)
  have bySeed (s : Key) :
      indicator (success (evalWithAnswerFn (masked h s pad w) prog)) ≤
        indicator b + (if SecretRead.Hits s qs then 1 else 0) := by
    by_cases hit : SecretRead.Hits s qs
    · rw [if_pos hit]; cases b <;> cases success (evalWithAnswerFn (masked h s pad w) prog) <;> norm_num [indicator]
    · rw [if_neg hit,add_zero]
      have eq := SecretRead.congr_on_reads prog h (masked h s pad w) (fun q mem =>
        outside h s pad w q (fun x eq => hit ⟨q,mem,x,eq⟩))
      exact le_of_eq (congrArg (fun z=>indicator (success z)) eq.symm)
  apply (mean_le _ _ bySeed).trans
  rw [mean_add,mean_const];apply add_le_add_right
  dsimp only [mean]
  rw [Finset.sum_boole,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast SecretRead.probe_count qs) (by positivity)

/-- The outside oracle and auxiliary padding may be fixed. The resulting ideal
program sees all assigned labels and an independent public oracle. The extra cost
is the *actual* average number of eligible private-packet probes in that ideal trace. -/
theorem transition {A : Type} (h : Hash) (pad : Pads)
    (prog : Family → OracleComp HashSpec A) (success : A → Bool) :
    mean (fun s:Key => avg (fun w:Worlds =>
      success (evalWithAnswerFn (masked h s pad w) (prog (fun p=>draw (zero p) (w p).1))))) ≤
    avg (fun w:Worlds=>success (evalWithAnswerFn h (prog (fun p=>assigned (w p))))) +
      mean (fun w:Worlds=>(SecretRead.probes (SecretRead.reads h (prog (fun p=>assigned (w p))))).length/(2:ℚ)^128) + invoice := by
  let corr (s:Key) (w:Worlds) := indicator (success (evalWithAnswerFn (masked h s pad w) (prog (fun p=>assigned (w p)))))
  apply (mean_le _ _ (fun s=>adaptive_oracle s pad (fun q=>(h q.val).toFin) prog success)).trans
  change mean (fun s:Key=>mean (corr s)+invoice) ≤ _
  rw [mean_add, mean_const,commute corr]
  apply add_le_add_left
  have upper := mean_le _ _ (fun w=>fixed_program h pad w (prog (fun p=>assigned (w p))) success)
  exact upper.trans_eq (mean_add _ _)

#print axioms transition
end
end ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2837.PrivateGroup
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def unpackWorlds : Worlds ≃ FullTable × Family where
  toFun w := (fun p=>(w p).1,fun p=>(w p).2)
  invFun v p := (v.1 p,v.2 p)
  left_inv _ := rfl
  right_inv _ := rfl

def idealWorlds : Worlds ≃ FullTable × Family :=
  (Equiv.piCongrRight (fun _ : Packet=>coupling)).trans unpackWorlds

theorem mean_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℚ) :
    mean (fun x=>f (e x))=mean f := by
  rw [mean,mean,Fintype.card_congr e,Fintype.sum_equiv e (fun x =>f (e x)) f (fun _=>rfl)]

theorem mean_snd {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] (f : Y → ℚ) :
    mean (fun v : X×Y=>f v.2) = mean f := by
  simp only [mean,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  rw [mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card X:ℚ)≠0)]

theorem assigned_mean (f : Family → ℚ) :
    mean (fun w:Worlds=>f (fun p=>assigned (w p))) = mean f := by
  classical
  letI : Fintype FullTable := Fintype.ofInjective (fun (t:FullTable) => (fun p=>(t p,zero p) : Worlds))
    (fun a b e => funext (fun p => congrArg Prod.fst (congrFun e p)))
  letI : Nonempty FullTable := ⟨fun p=>(oneWorld (shape p)).1⟩
  exact (mean_equiv idealWorlds (fun v=>f v.2)).trans (mean_snd f)

/-- Real raw packet cells are uniformly sampled. The comparison program on the
right instead receives independently uniform coordinates in every packet,
including each of the two short top packets. -/
theorem independent {A : Type} (h : Hash) (pad : Pads)
    (prog : Family → OracleComp HashSpec A) (success : A → Bool) :
    mean (fun s:Key => avg (fun w:Worlds =>
      success (evalWithAnswerFn (masked h s pad w) (prog (fun p=>draw (zero p) (w p).1))))) ≤
    avg (fun labels:Family=>success (evalWithAnswerFn h (prog labels))) +
      mean (fun labels:Family=>(SecretRead.probes (SecretRead.reads h (prog labels))).length/(2:ℚ)^128) + invoice := by
  have result := transition h pad prog success
  let accept (labels : Family) := indicator (success (evalWithAnswerFn h (prog labels)))
  let cost (labels : Family) := (SecretRead.probes (SecretRead.reads h (prog labels))).length/(2:ℚ)^128
  change _ ≤ mean (fun w:Worlds=>accept (fun p=>assigned (w p))) + mean (fun w:Worlds=>cost (fun p=>assigned (w p)))+invoice at result
  rw [assigned_mean,assigned_mean] at result
  exact result

#print axioms independent
end
end ShrincsGolfCandidate.Caps2833.Security.PacketHybrid
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.Wots
open Logical ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem readRank_exact (z : Layer) (v carry rank : Nat) (hw : 0<z.words)
    (hit : readRank z v=some (carry,rank)) :
    v=1+carry*z.words+rank ∧ rank<z.words ∧ carry<z.divisor := by
  unfold readRank at hit
  split at hit
  · contradiction
  · rename_i h
    obtain ⟨eqC,eqR⟩:=Prod.mk.inj (Option.some.inj hit)
    subst carry;subst rank
    have parts:=Nat.div_add_mod (v-1) z.words
    have quo : (v-1)/z.words<z.divisor := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm];omega)
    exact ⟨by rw [Nat.mul_comm ((v-1)/z.words)];omega,Nat.mod_lt _ hw,quo⟩

theorem target_of_cut (s : Bool) (l : Fin 4) (honest sibling v carry rank q : Nat)
    (inside : honest<(params s l.val).words) (hit : readRank (params s l.val) v=some (carry,rank))
    (sib : q*(params s l.val).divisor+carry=sibling)
    (adv : ∀ i : Fin (params s l.val).len,
      digits (params s l.val) honest i.val ≤ digits (params s l.val) rank i.val) :
    v=1+(sibling%(params s l.val).divisor)*(params s l.val).words+honest := by
  obtain ⟨value,small,range⟩:=readRank_exact _ _ _ _ (layerFacts s l).2.1 hit
  have eq:=RankBinding.dominated s l honest rank inside small adv
  have key : sibling%(params s l.val).divisor=carry := by
    rw [←sib,Nat.mul_comm q,Nat.mul_add_mod,Nat.mod_eq_of_lt range]
  rwa [key,eq]

/-- At one fresh challenge address the old signature fixes a single projected
digest. The wire quotient, the placed counter and the supplied chain values may
all have been chosen by the adaptive caller. -/
theorem one_answer (s : Bool) (l : Fin 4) (honest sibling : Nat)
    (inside : honest<(params s l.val).words) :
    Pr[fun v : BitVec 256 => ∃ (carry rank q : Nat),
      readRank (params s l.val) (project 112 v)=some (carry,rank) ∧
      q*(params s l.val).divisor+carry=sibling ∧
      (∀ i : Fin (params s l.val).len,
        digits (params s l.val) honest i.val ≤ digits (params s l.val) rank i.val) | ($ᵗ BitVec 256)] ≤
      ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) := by
  apply le_trans _ (Projection.logical_price false
    (1+(sibling%(params s l.val).divisor)*(params s l.val).words+honest))
  apply probEvent_mono
  rintro v _ ⟨carry,rank,q,hit,sib,adv⟩
  exact target_of_cut s l honest sibling _ carry rank q inside hit sib adv

#print axioms one_answer
end ShrincsGolfCandidate.Caps2833.Security.Wots
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.WotsInputs
open ShrincsGolf Logical F5Caps2833 OpeningBinding
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem counter_return (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig)
    (a : Nat) (xs : List Nat) (c : Nat) (o : Opening)
    (hit : atCounter h s p l child a xs c=some o) : o.counter=c := by
   cases read:answerAt h p l child c with
   | none=>simp [atCounter,read] at hit
   | some z=>rcases z with ⟨b,r⟩
             by_cases fit:b=a%(params (route p) l.val).divisor <;> simp [atCounter,read,fit] at hit
             subst o;rfl

theorem signed_cell (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
    (reported : signOpening h s p l child=some o) :
    ∃a xs, authWith h s p l=a::xs ∧ atCounter h s p l child a xs o.counter=some o := by
   cases ha:authWith h s p l with
   | nil=>simp [signOpening,ha] at reported
   | cons a xs=>
     simp only [signOpening,ha] at reported
     obtain ⟨c,_,_,found,_⟩:=firstSome_hit _ _ _ reported
     obtain e:=counter_return h s p l child a xs c o found
     exact ⟨a,xs,rfl,e ▸ found⟩

/-- The signer entry fixes the quotient as well as the carry: there is no
second wire encoding of an authenticated sibling. -/
theorem cell_opening (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig)
    (o : Opening) (v : View) (a : Nat) (xs : List Nat) (found : view h p l child o=some v)
    (sib : v.siblings=a::xs)
    (cuts : o.chains=endpoints h s (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank)) :
    atCounter h s p l child a xs o.counter=some o := by
   have parts:=fields found
   have cell:=parts.1
   let z:=params (route p) l.val
   have read : readRank z (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) o.counter child)))=some (v.carry,v.rank):=cell
   obtain ⟨_,_,cap⟩:=Wots.readRank_exact z _ _ _ (layerFacts _ _).2.1 read
   have e:=List.cons.inj (parts.2.1.symm.trans sib)
   have addr : o.quotient*z.divisor+v.carry=a:=e.1
   have rem : a%z.divisor=v.carry := by rw [←addr,Nat.mul_comm o.quotient,Nat.mul_add_mod,Nat.mod_eq_of_lt cap]
   have quo : a/z.divisor=o.quotient := by
     rw [←addr,Nat.add_comm,Nat.mul_comm o.quotient,Nat.add_mul_div_left _ _ (layerFacts _ _).1,Nat.div_eq_of_lt cap,Nat.zero_add]
   change atCounter h s p l child a xs o.counter=some o
   simp only [atCounter,cell,Option.bind_some]
   change (if v.carry ≠ a%z.divisor then none else
     some ⟨o.counter,a/z.divisor,endpoints h s (route p) l.val (treeId p l) (leafId p l) (digits z v.rank),xs⟩)=some o
   rw [rem,if_neg (by simp),quo,←cuts,←e.2]

theorem signed_equal (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig)
    (honest o : Opening) (v : View) (returned : signOpening h s p l child=some honest)
    (found : view h p l child o=some v) (siblings : v.siblings=authWith h s p l)
    (counter : o.counter=honest.counter)
    (cuts : o.chains=endpoints h s (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) v.rank)) :
    o=honest := by
   obtain ⟨a,xs,auth,real⟩:=signed_cell h s p l child honest returned
   have checked:=cell_opening h s p l child o v a xs found (siblings.trans auth) cuts
   rw [counter,real] at checked
   exact (Option.some.inj checked).symm

#print axioms signed_equal
end ShrincsGolfCandidate.Caps2833.Security.WotsInputs
end
