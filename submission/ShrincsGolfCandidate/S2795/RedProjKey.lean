import ShrincsGolfCandidate.S2795.RedProjGen
import ShrincsGolfCandidate.S2795.RedDetFact
import ShrincsGolfCandidate.S2795.DigestProof
set_option debug.skipKernelTC true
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
noncomputable def decKey (car : Nat → Nat) (W : CWords) (a : BitVec 256) : Option GoodDigest :=
  (decodeHMsgTarget car a).filter fun g => decide (AliveAt W g.pos)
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
theorem card_isSome (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) : (cnt fun a => (f a).isSome = true) = wgt S * Fintype.card Choice * M := by
  let _ : Fintype GoodDigest := Fintype.ofEquiv _ Half.gdE.symm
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
    (Half.gdE.symm.sum_comp fun g : GoodDigest => if g.pos ∈ S then g.pos.slot * M else 0).symm
  rw [e1, e2, sum_fst (fun p => p ∈ S) fun p => p.slot * M, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  unfold wgt; ring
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
end
section
variable {car : Nat → Nat} {W : CWords} {S : Finset HTPos} (hc : ∀ lf, car lf < HMSG_T) (hS : ∀ p, p ∈ S ↔ AliveAt W p)
include hc
include hS
end
def firstV (D : Nat → Option GoodDigest) : Nat → Nat → Option (Nat × GoodDigest)
  | 0, _ => none
  | n + 1, i => match D i with
    | some g => some (i, g)
    | none => firstV D n (i + 1)
end Proj
end ShrincsGolfCandidate.S2795.Security
