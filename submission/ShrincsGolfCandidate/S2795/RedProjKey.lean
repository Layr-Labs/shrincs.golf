import ShrincsGolfCandidate.S2795.RedProjGen
import ShrincsGolfCandidate.S2795.RedDetFact
import ShrincsGolfCandidate.S2795.DigestProof

/-!
# Projection: the digest game of a key (`RedProjKey.lean`)

`decKey car W`: an answer counts if its gate is open, its carry is the one of the key (`car`), and all four leaves of its position have a
word (`W`). `isKey_decKey`: this is the digest game of `IsKey`. `walk_first`: the abstract line stops at the first trial with a digest, as
the signer does.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

namespace Proj

open Classical in
/-- What an answer of the message hash is worth to the signer of a key. -/
noncomputable def decKey (car : Nat → Nat) (W : CWords) (a : BitVec 256) : Option GoodDigest :=
  (decodeHMsgTarget car a).filter fun g => decide (AliveAt W g.pos)

theorem decodeHMsgTarget_iff {car : Nat → Nat} {a : BitVec 256} {g : GoodDigest} :
    decodeHMsgTarget car a = some g ↔ decodeHMsg a = some (g, car g.pos.lf3.val) := by
  unfold decodeHMsgTarget
  rcases decodeHMsg a with _ | ⟨gd, c⟩
  · simp
  · dsimp only
    split_ifs with h
    · simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun e => ⟨e, by rw [← e]; exact h⟩, fun e => e.1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
      rintro ⟨rfl, e⟩; exact h e

theorem decKey_iff {car : Nat → Nat} {W : CWords} {a : BitVec 256} {g : GoodDigest} :
    decKey car W a = some g ↔ decodeHMsgTarget car a = some g ∧ AliveAt W g.pos := by
  classical unfold decKey; rw [Option.filter_eq_some_iff, decide_eq_true_iff]

/-! ### Counting answers -/

/-- Number of answers with the property `p`. -/
noncomputable def cnt {A : Type} (p : A → Prop) : Nat := Nat.card {a // p a}

section
variable {A : Type} [Fintype A] {f : A → Option GoodDigest} {S : Finset HTPos} {M : Nat}

theorem cnt_eq (p : A → Prop) [DecidablePred p] : cnt p = (Finset.univ.filter p).card := by
  unfold cnt; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
omit [Fintype A] in
theorem cnt_congr {p q : A → Prop} (h : ∀ a, p a ↔ q a) : cnt p = cnt q := by rw [funext fun a => propext (h a)]

theorem prob_unifFiber {β : Type} [DecidableEq β] [SampleableType A] (f : A → β) {b : β} (hb : ∃ a, f a = b) (E : A → Prop) :
    Pr[E | unifFiber f b] = (cnt fun a => f a = b ∧ E a : ℝ≥0∞) / (cnt fun a => f a = b : ℝ≥0∞) := by
  classical
  rw [probEvent_unifFiber f hb, cnt_eq, cnt_eq]

theorem sum_fst {P C : Type} [Fintype P] [Fintype C] (q : P → Prop) [DecidablePred q] (w : P → Nat) :
    (∑ x : P × C, if q x.1 then w x.1 else 0) = (∑ p ∈ Finset.univ.filter q, w p) * Fintype.card C := by
  rw [Fintype.sum_prod_type, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (Finset.sum_const (s := (Finset.univ : Finset C)) (if q p then w p else 0)).trans (by rw [Finset.card_univ, smul_eq_mul, mul_comm])

/-- All accepted answers, if a digest at a usable position has its weight times `M` answers. -/
theorem card_isSome (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) : (cnt fun a => (f a).isSome = true) = wgt S * Fintype.card Choice * M := by
  let _ : Fintype GoodDigest := Fintype.ofEquiv _ (⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩ : GoodDigest ≃ HTPos × Choice).symm
  have _ : DecidableEq A := Classical.decEq A
  have e : (Finset.univ.filter fun a => (f a).isSome = true) =
      (Finset.univ.filter fun g : GoodDigest => g.pos ∈ S).biUnion fun g => Finset.univ.filter fun a => f a = some g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Option.isSome_iff_exists]
    exact ⟨fun ⟨g, h⟩ => ⟨g, h2 a g h, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩
  have hd : ∀ g ∈ Finset.univ.filter fun g : GoodDigest => g.pos ∈ S, ∀ g' ∈ Finset.univ.filter fun g : GoodDigest => g.pos ∈ S, g ≠ g' →
      Disjoint (Finset.univ.filter fun a => f a = some g) (Finset.univ.filter fun a => f a = some g') := fun g _ g' _ hne =>
    Finset.disjoint_left.2 fun a h h' => hne (Option.some.inj ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2))
  have e1 : (cnt fun a => (f a).isSome = true) = ∑ g : GoodDigest, if g.pos ∈ S then g.pos.slot * M else 0 := by
    rw [cnt_eq, e, Finset.card_biUnion hd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g.pos ∈ S
    · rw [if_pos hg, if_pos hg, ← h1 g hg, cnt_eq]
    · rw [if_neg hg, if_neg hg]
  have e2 : (∑ g : GoodDigest, if g.pos ∈ S then g.pos.slot * M else 0) = ∑ x : HTPos × Choice, if x.1 ∈ S then x.1.slot * M else 0 :=
    ((⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩ : GoodDigest ≃ HTPos × Choice).symm.sum_comp fun g : GoodDigest => if g.pos ∈ S then g.pos.slot * M else 0).symm
  rw [e1, e2, sum_fst (fun p => p ∈ S) fun p => p.slot * M, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  unfold wgt; ring

/-- Digest of a uniform accepted answer. -/
theorem dist_of_cards [SampleableType A] (hM : 0 < M) (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) (hw : 0 < wgt S) (g : GoodDigest) :
    Pr[= g | unifFiber (fun a => (f a).isSome) true >>= fun a => pure ((f a).getD default)] =
      if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0 := by
  have hC : 0 < Fintype.card Choice := Fintype.card_pos
  have hpos : 0 < cnt fun a => (f a).isSome = true := by rw [card_isSome h1 h2]; positivity
  obtain ⟨⟨a0, ha0⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  have e : (unifFiber (fun a => (f a).isSome) true >>= fun a => pure ((f a).getD default)) =
      (fun a => (f a).getD default) <$> unifFiber (fun a => (f a).isSome) true := by rw [map_eq_bind_pure_comp]; rfl
  rw [e, probOutput_map, prob_unifFiber _ ⟨a0, ha0⟩, card_isSome h1 h2, cnt_congr (q := fun a => f a = some g) fun a => ?_]
  · by_cases hg : g.pos ∈ S
    · rw [if_pos hg, h1 g hg, Nat.cast_mul, Nat.cast_mul (wgt S * _)]
      exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top _)
    · have : IsEmpty {a // f a = some g} := ⟨fun a => hg (h2 a.1 g a.2)⟩
      rw [if_neg hg, cnt, Nat.card_of_isEmpty, Nat.cast_zero, ENNReal.zero_div]
  · rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ => by rw [hx, Option.getD_some] at h; rw [hx, h], fun h => ⟨⟨g, h⟩, by rw [h]; rfl⟩⟩

theorem acc_of_cards [SampleableType A] (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) :
    Pr[= true | (fun a => (f a).isSome) <$> ($ᵗ A : ProbComp A)] = ((wgt S * Fintype.card Choice * M : Nat) : ℝ≥0∞) / (Nat.card A : ℝ≥0∞) := by
  rw [probOutput_map, Gen.prob_uniform]
  exact congrArg (fun n : Nat => (n : ℝ≥0∞) / (Nat.card A : ℝ≥0∞)) (card_isSome h1 h2)

end

section
variable {car : Nat → Nat} {W : CWords} {S : Finset HTPos} (hc : ∀ lf, car lf < HMSG_T) (hS : ∀ p, p ∈ S ↔ AliveAt W p)
include hc

/-- Answers for one digest: the weight of its position times `HMSG_MULT`. -/
theorem card_decKey {g : GoodDigest} (hg : AliveAt W g.pos) : (cnt fun a => decKey car W a = some g) = g.pos.slot * HMSG_MULT :=
  (cnt_congr fun a => by rw [decKey_iff, decodeHMsgTarget_iff]; exact and_iff_left hg).trans ((cnt_eq _).trans (card_decodeHMsg g (hc g.pos.lf3.val)))

include hS

/-- **The digest game of the real signer is the abstract one.** `S` is the set of usable positions, `car` the carry of the key. -/
theorem isKey_decKey : IsKey S (decPrm (decKey car W)) :=
  have h1 := fun (g : GoodDigest) (hg : g.pos ∈ S) => card_decKey hc ((hS _).1 hg)
  have h2 := fun (a : BitVec 256) (g : GoodDigest) (h : decKey car W a = some g) => (hS _).2 (decKey_iff.1 h).2
  { line := fun _ _ => rfl
    r0 := probOutput_r0Dist
    acc := (acc_of_cards h1 h2).trans (by rw [show Nat.card (BitVec 256) = 2 ^ 256 by simp, Nat.cast_pow]; rfl)
    dist := dist_of_cards (by decide +kernel) h1 h2 }

end

/-! ### The line of attempts -/

/-- First trial from `i` on, of `n`, that has a digest. -/
def firstV (D : Nat → Option GoodDigest) : Nat → Nat → Option (Nat × GoodDigest)
  | 0, _ => none
  | n + 1, i => match D i with
    | some g => some (i, g)
    | none => firstV D n (i + 1)

/-- **The signer and the abstract line stop at the same trial**, if the table holds the decoded answers. -/
theorem walk_first {P : Prm Salt GoodDigest} (m : Message) (r0 : Salt) (V : DigTab) : ∀ (n i : Nat) (κ : Salt × Message → Option (Option GoodDigest)),
    (∀ p, κ p ≠ none → V p = none) →
      ((ewalk P m r0 V n i κ).1.bind fun x => (V (x, m)).map fun g => (x, g)) = (firstV (fun i => V (P.line r0 i, m)) n i).map fun y => (P.line r0 y.1, y.2)
  | 0, _, _, _ => rfl
  | n + 1, i, κ, hκ => by
    simp only [ewalk, firstV]
    cases hv : V (P.line r0 i, m) with
    | some g =>
      have hc : κ (P.line r0 i, m) = none := by by_contra h; rw [hκ _ h] at hv; cases hv
      simp only [hc, hv, Option.bind_some, Option.map_some]
    | none =>
      cases hc : κ (P.line r0 i, m) with
      | some a => exact walk_first m r0 V n (i + 1) κ hκ
      | none =>
        refine walk_first m r0 V n (i + 1) _ fun p hp => ?_
        by_cases e : p = (P.line r0 i, m)
        · subst e; exact hv
        · rw [Function.update_of_ne e] at hp; exact hκ p hp

end Proj

end ShrincsGolfCandidate.S2795.Security
