import ShrincsGolfCandidate.Caps2833.Security.ForestCalls
import ShrincsGolfCandidate.Caps2833.Security.Disclosure
import ShrincsGolfCandidate.Caps2833.Security.OpeningBinding
import ShrincsGolfCandidate.Caps2833.Security.SaltGate

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical LeafWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Read an alleged bounded input using only the public request. A malformed
request outside the encoding's range produces none. -/
def unpack {A:Type} (encode:A→Query) (q:Query) : Option A := by
  classical
  exact if e:∃x,encode x=q then some e.choose else none

theorem unpack_ok {A:Type} {f:A→Query} (inj:Function.Injective f) (x:A) : unpack f (f x)=some x := by
  classical
  unfold unpack
  have found:∃y,f y=f x:=⟨x,rfl⟩
  rw [dif_pos found,inj found.choose_spec]

theorem unpack_sound {A:Type} {f:A→Query} {q:Query} {x:A} (eq:unpack f q=some x) : f x=q := by
  classical
  unfold unpack at eq
  split at eq
  · rename_i h;cases Option.some.inj eq;exact h.choose_spec
  · contradiction

abbrev ChainIn := Fin ChainSize
abbrev MerkleIn := Fin MerkleSize
abbrev LeafIn (n:Nat) := Fin n → ChainIn

def chainFrame (l lf tree c j:Nat) (v:ChainIn):=chainQuery l lf tree c j v.val

def leafFrame (l lf tree n:Nat) (v:LeafIn n) := leafQuery l lf tree (List.ofFn (fun i=>(v i).val))

def mergeFrame (l level j tree:Nat) (v:MerkleIn×MerkleIn) := mergeQuery l level j tree v.1.val v.2.val

theorem chainFrame_inj (l lf tree c j:Nat) : Function.Injective (chainFrame l lf tree c j) := by
  intro x y he; apply Fin.ext;exact WotsChain.input x.isLt y.isLt he

theorem leafFrame_inj (l lf tree n:Nat) (valid:n≤23) : Function.Injective (leafFrame l lf tree n) := by
  let out (v:LeafIn n):=List.ofFn (fun i=>(v i).val)
  have cap (v:LeafIn n) : ∀x∈out v,x<2^129:=by
    intro x hx;obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
    rw [←hi]; exact (v i).isLt.trans_le (by decide : ChainSize≤2^129)
  intro x y he
  have eq:=LeafWords.equal (xs:=out x) (ys:=out y) (by simp [out]) (by simpa only [out,List.length_ofFn] using valid) (cap x) (cap y) he
  funext i;apply Fin.ext
  have read:=congrArg (fun ls:List Nat=>ls[i.val]?) eq
  simpa only [out,List.getElem?_ofFn,i.isLt,dif_pos,Option.some.injEq,Fin.eta] using read

theorem mergeFrame_inj (l level j tree:Nat) : Function.Injective (mergeFrame l level j tree) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  let frame (x y:Nat) := [32+256*l+4096*level+65536*j,tree,x,x/2^64,y,y/2^64,0,0]
  have same:=WotsChain.one_words (as:=frame a b) (bs:=frame c d) rfl rfl eq
  have lo:=same 2;have hi:=same 3;have lo':=same 4;have hi':=same 5
  change a.val%2^64=c.val%2^64 at lo;change a.val/2^64%2^64=c.val/2^64%2^64 at hi
  change b.val%2^64=d.val%2^64 at lo';change b.val/2^64%2^64=d.val/2^64%2^64 at hi'
  have bound (z:MerkleIn):z.val<2^128:=z.isLt.trans_le (by decide : MerkleSize≤2^128)
  have join (x y:Nat) (bx:x<2^128) (by_:y<2^128) (low:x%2^64=y%2^64) (high:x/2^64%2^64=y/2^64%2^64) : x=y := by omega
  exact Prod.ext (Fin.ext (join a c (bound a) (bound c) lo hi)) (Fin.ext (join b d (bound b) (bound d) lo' hi'))

theorem forestFrame_inj (pos tag:Nat) (top:Bool) (hp:pos<2^64) (ht:tag<2^64) :
  Function.Injective (fun v:Fin (if top then 2^128 else 2^129) × Fin (if top then 2^128 else 2^129) =>Forest.nodeQuery pos tag v.1.val v.2.val top) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have allv:∀x∈[a.val,b.val,c.val,d.val],x<(if top then 2^128 else 2^129):=by
   intro x mem;simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
   rcases mem with h|h|h|h
   · exact h.symm ▸ a.isLt
   · exact h.symm ▸ b.isLt
   · exact h.symm ▸ c.isLt
   · exact h.symm ▸ d.isLt
  have pair:=ForestFrame.node_injective top hp hp ht ht allv eq
  exact Prod.ext (Fin.ext pair.2.2.1) (Fin.ext pair.2.2.2)

#print axioms unpack_ok
#print axioms leafFrame_inj
#print axioms mergeFrame_inj
#print axioms forestFrame_inj
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Advance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section
section Prefix
variable {N : Nat}

/-- The unmemoised cells among the first `n`. -/
noncomputable def unseen (memo : Fin N → Option (BitVec 256)) (n : Nat) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun c : Fin N => c.val < n ∧ memo c = none)

/-- What the memoised cells among the first `n` are charged. -/
noncomputable def seenSum (memo : Fin N → Option (BitVec 256)) (n : Nat) : ℝ≥0∞ := by
  classical
  exact ∑ c : Fin N, if c.val < n ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0

theorem mem_unseen (memo : Fin N → Option (BitVec 256)) (n : Nat) (c : Fin N) :
    c ∈ unseen memo n ↔ c.val < n ∧ memo c = none := by
  classical
  unfold unseen
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

theorem unseen_zero (memo : Fin N → Option (BitVec 256)) : (unseen memo 0).card = 0 := by
  rw [Finset.card_eq_zero]
  ext c
  rw [mem_unseen]
  constructor
  · intro h
    exact absurd h.1 (Nat.not_lt_zero _)
  · intro h
    exact absurd h (Finset.notMem_empty c)

theorem unseen_succ_none (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N)
    (free : memo ⟨n, h⟩ = none) : (unseen memo (n + 1)).card = (unseen memo n).card + 1 := by
  classical
  have fresh : (⟨n, h⟩ : Fin N) ∉ unseen memo n := by
    rw [mem_unseen]
    intro hit
    exact absurd hit.1 (Nat.lt_irrefl n)
  have eq : unseen memo (n + 1) = insert (⟨n, h⟩ : Fin N) (unseen memo n) := by
    ext c
    rw [Finset.mem_insert, mem_unseen, mem_unseen]
    constructor
    · rintro ⟨lt, none⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | eq'
      · exact Or.inr ⟨lt', none⟩
      · exact Or.inl (Fin.ext eq')
    · rintro (rfl | ⟨lt, none⟩)
      · exact ⟨Nat.lt_succ_self n, free⟩
      · exact ⟨Nat.lt_succ_of_lt lt, none⟩
  rw [eq, Finset.card_insert_of_notMem fresh]

theorem unseen_succ_some (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N)
    (used : memo ⟨n, h⟩ ≠ none) : unseen memo (n + 1) = unseen memo n := by
  ext c
  rw [mem_unseen, mem_unseen]
  constructor
  · rintro ⟨lt, none⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt' | eq'
    · exact ⟨lt', none⟩
    · have same : c = ⟨n, h⟩ := Fin.ext eq'
      rw [same] at none
      exact absurd none used
  · rintro ⟨lt, none⟩
    exact ⟨Nat.lt_succ_of_lt lt, none⟩

theorem seenSum_zero (memo : Fin N → Option (BitVec 256)) : seenSum memo 0 = 0 := by
  classical
  unfold seenSum
  apply Finset.sum_eq_zero
  intro c _
  rw [if_neg]
  intro h
  exact absurd h.1 (Nat.not_lt_zero _)

theorem seenSum_succ (memo : Fin N → Option (BitVec 256)) (n : Nat) (h : n < N) :
    seenSum memo (n + 1) = seenSum memo n +
      (if memo ⟨n, h⟩ ≠ none then rejectRate ^ n * gateRate else 0) := by
  classical
  unfold seenSum
  have point (c : Fin N) :
      (if c.val < n + 1 ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0) =
        (if c.val < n ∧ memo c ≠ none then rejectRate ^ c.val * gateRate else 0) +
          (if c = ⟨n, h⟩ then (if memo c ≠ none then rejectRate ^ c.val * gateRate else 0) else 0) := by
    rcases Nat.lt_trichotomy c.val n with lt | eq | gt
    · have ne : c ≠ ⟨n, h⟩ := fun e => absurd (congrArg Fin.val e) (Nat.ne_of_lt lt)
      rw [if_neg ne, add_zero]
      by_cases used : memo c ≠ none
      · rw [if_pos ⟨Nat.lt_succ_of_lt lt, used⟩, if_pos ⟨lt, used⟩]
      · rw [if_neg (fun hh => used hh.2), if_neg (fun hh => used hh.2)]
    · have same : c = ⟨n, h⟩ := Fin.ext eq
      rw [if_pos same, if_neg (show ¬ (c.val < n ∧ memo c ≠ none) from
        fun hh => absurd hh.1 (by rw [eq]; exact Nat.lt_irrefl n)), zero_add]
      by_cases used : memo c ≠ none
      · rw [if_pos ⟨by rw [eq]; exact Nat.lt_succ_self n, used⟩, if_pos used]
      · rw [if_neg (fun hh => used hh.2), if_neg used]
    · have ne : c ≠ ⟨n, h⟩ := fun e => absurd (congrArg Fin.val e) (Nat.ne_of_gt gt)
      rw [if_neg ne, add_zero, if_neg (fun hh => absurd hh.1 (by omega)),
        if_neg (fun hh => absurd hh.1 (by omega))]
  rw [Finset.sum_congr rfl (fun c _ => point c), Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_univ _)]

/-- The probability that the unmemoised cells of a prefix all reject is covered by the untouched
prefix plus the charge of its memoised cells. -/
theorem prefix_linear (memo : Fin N → Option (BitVec 256)) :
    ∀ n, n ≤ N → rejectRate ^ (unseen memo n).card ≤ rejectRate ^ n + seenSum memo n
  | 0, _ => by
    rw [unseen_zero, pow_zero]
    exact le_self_add
  | n + 1, hn => by
    have h : n < N := hn
    have ih := prefix_linear memo n (Nat.le_of_lt h)
    by_cases free : memo ⟨n, h⟩ = none
    · rw [unseen_succ_none memo n h free, seenSum_succ memo n h, if_neg (fun used => used free),
        add_zero, pow_succ, pow_succ]
      calc rejectRate ^ (unseen memo n).card * rejectRate
          ≤ (rejectRate ^ n + seenSum memo n) * rejectRate := mul_le_mul' ih le_rfl
        _ = rejectRate ^ n * rejectRate + seenSum memo n * rejectRate := add_mul _ _ _
        _ ≤ rejectRate ^ n * rejectRate + seenSum memo n * 1 :=
            add_le_add le_rfl (mul_le_mul' le_rfl rejectRate_le_one)
        _ = rejectRate ^ n * rejectRate + seenSum memo n := by rw [mul_one]
    · rw [unseen_succ_some memo n h free, seenSum_succ memo n h, if_pos free]
      calc rejectRate ^ (unseen memo n).card ≤ rejectRate ^ n + seenSum memo n := ih
        _ = rejectRate ^ n * (rejectRate + gateRate) + seenSum memo n := by rw [rate_add, mul_one]
        _ = rejectRate ^ (n + 1) + (seenSum memo n + rejectRate ^ n * gateRate) := by
            rw [mul_add, pow_succ]
            ac_rfl

end Prefix

#print axioms prefix_linear
end
end ShrincsGolfCandidate.Caps2833.Security.Advance
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Advance
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section
/-- Charge of one memo cell: nothing if it is free, `gateRate` if it is memoised, and one more if
the memoised answer is accepting. -/
noncomputable def cellWeight : Option Answer → ℝ≥0∞
  | none => 0
  | some v => gateRate + (if hmsgAccept v = true then 1 else 0)

/-- Linear bound for the probability that a fresh row is predicted. -/
noncomputable def scan (memo : Memo) : ℝ≥0∞ :=
  ∑ c : Counter, rejectRate ^ c.val * cellWeight (memo c)

theorem conflict_bound (memo : Memo) :
    Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] ≤ scan memo := by
  classical
  by_cases anyHit : ∃ n : Nat, ∃ c : Counter, c.val = n ∧ ∃ v, memo c = some v ∧ hmsgAccept v = true
  · obtain ⟨c0, c0val, v0, memo0, acc0⟩ := Nat.find_spec anyHit
    have minimal : ∀ c : Counter, (∃ v, memo c = some v ∧ hmsgAccept v = true) →
        Nat.find anyHit ≤ c.val := fun c h => Nat.find_min' anyHit ⟨c, rfl, h⟩
    have sub : ∀ a : Answers, conflict memo a →
        ∀ c ∈ unseen memo (Nat.find anyHit), hmsgAccept (a c) = false := by
      rintro a ⟨k, firstK, seenK⟩ c hc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp seenK
      have good : hmsgAccept (overlay memo a k) = true := first_good firstK
      have gv : hmsgAccept v = true := by
        have : overlay memo a k = v := by unfold overlay; rw [hv]; rfl
        rw [this] at good
        exact good
      have le := minimal k ⟨v, hv, gv⟩
      have hc' := (mem_unseen memo _ c).mp hc
      have rej := first_before firstK c (lt_of_lt_of_le hc'.1 le)
      have : overlay memo a c = a c := by unfold overlay; rw [hc'.2]; rfl
      rw [this] at rej
      exact rej
    have step1 : Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] ≤
        rejectRate ^ (unseen memo (Nat.find anyHit)).card := by
      rw [← all_reject]
      exact probEvent_mono (fun a _ h => sub a h)
    have bound : Nat.find anyHit ≤ 2 ^ 25 := by
      rw [← c0val]
      exact Nat.le_of_lt c0.isLt
    refine step1.trans ((prefix_linear memo _ bound).trans ?_)
    have head : rejectRate ^ (Nat.find anyHit) =
        ∑ c : Counter, if c = c0 then rejectRate ^ c.val else 0 := by
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), c0val]
    unfold scan seenSum
    rw [head, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    by_cases isHead : c = c0
    · subst isHead
      rw [if_pos rfl, if_neg (fun hh => absurd hh.1 (by rw [c0val]; exact Nat.lt_irrefl _)), add_zero,
        memo0]
      change rejectRate ^ c.val ≤
        rejectRate ^ c.val * (gateRate + (if hmsgAccept v0 = true then 1 else 0))
      rw [if_pos acc0]
      calc rejectRate ^ c.val = rejectRate ^ c.val * 1 := (mul_one _).symm
        _ ≤ rejectRate ^ c.val * (gateRate + 1) := mul_le_mul' le_rfl le_add_self
    · rw [if_neg isHead, zero_add]
      by_cases used : c.val < Nat.find anyHit ∧ memo c ≠ none
      · rw [if_pos used]
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp used.2
        rw [hv]
        change rejectRate ^ c.val * gateRate ≤
          rejectRate ^ c.val * (gateRate + (if hmsgAccept v = true then 1 else 0))
        exact mul_le_mul' le_rfl le_self_add
      · rw [if_neg used]
        exact zero_le
  · have never : ∀ a : Answers, ¬ conflict memo a := by
      rintro a ⟨k, firstK, seenK⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp seenK
      have good : hmsgAccept (overlay memo a k) = true := first_good firstK
      have : overlay memo a k = v := by unfold overlay; rw [hv]; rfl
      rw [this] at good
      exact anyHit ⟨k.val, k, rfl, v, hv, good⟩
    have zero : Pr[fun a : Answers => conflict memo a | ($ᵗ Answers)] = 0 := by
      rw [probEvent_eq_zero_iff]
      intro a _
      exact never a
    rw [zero]
    exact zero_le

#print axioms conflict_bound
#print axioms gate_probability
end
end ShrincsGolfCandidate.Caps2833.Security.Advance
end
