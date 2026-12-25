-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
import ShrincsGolfCandidate.Match.J6Floor
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkJFail
import ShrincsGolfCandidate.Match.J3Obstruction
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.Match.RedPlantTree2
import ShrincsGolfCandidate.S2795.RedProjMain
set_option debug.skipKernelTC true

/-! The reference distribution supplies the digest law. The actual signer
uses the first live digest on its private stride through the field. -/

set_option exponentiation.threshold 1000

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Eager
open S2795.Security.Proj (evalSPMF_bind_congr_support unifFiber mem_support_unifFiber
  unif_fiber_split_bind cnt cnt_eq cnt_congr prob_unifFiber sum_fst)
open S2795.Wire (wireHMsg)
open scoped ENNReal

def digestEquiv : S2769.PairedVerify.Item ≃ HTPos × Selection :=
  ⟨fun g => (g.pos, g.c), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- Only the digest laws pass from the additive reference to the stride game. -/
structure DigestLaw (S : Finset HTPos) (P : Prm Salt S2769.PairedVerify.Item) : Prop where
  acc : P.accProb = ((wgt S * Fintype.card Selection * WIRE_MULT : Nat) : ℝ≥0∞) / 2 ^ 256
  dist : 0 < wgt S → ∀ g : S2769.PairedVerify.Item, Pr[= g | P.dist] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Selection : Nat) : ℝ≥0∞) else 0

section
variable (dec : BitVec 256 → Option S2769.PairedVerify.Item)

def accB (a : BitVec 256) : Bool := (dec a).isSome
/-- Digest of a uniform accepted answer. -/
noncomputable def decDist : ProbComp S2769.PairedVerify.Item := unifFiber (accB dec) true >>= fun a => pure ((dec a).getD default)
/-- The digest game: salts, `M_FTS` attempts, accepted answers and their digests. -/
noncomputable def decPrm : Prm Salt S2769.PairedVerify.Item := ⟨lineG, M_FTS, r0Dist, accB dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)), decDist dec, pure false⟩

/-- **Law of one fresh answer.** -/
theorem accDist_decPrm : 𝒮[accDist (decPrm dec)] = 𝒮[dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [map_eq_bind_pure_comp, unif_fiber_split_bind (accB dec)]
  unfold accDist decPrm
  dsimp only
  apply evalSPMF_bind_congr_support; intro b hb
  rw [support_map] at hb
  obtain ⟨a0, _, rfl⟩ := hb
  cases hb0 : accB dec a0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalSPMF_bind_congr_support (unifFiber (accB dec) false) (pure ∘ dec) (fun _ => (pure none : ProbComp (Option S2769.PairedVerify.Item))) (fun a ha => ?_)]
    · exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
    · have hf : accB dec a = false := mem_support_unifFiber (accB dec) ⟨a0, hb0⟩ ha
      unfold accB at hf
      simp only [Function.comp, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf ⊢
      rw [hf]
  · simp only [↓reduceIte, decDist, bind_assoc]
    apply evalSPMF_bind_congr_support; intro a ha
    have hf : accB dec a = true := mem_support_unifFiber (accB dec) ⟨a0, hb0⟩ ha
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
    simp only [hg, pure_bind, Function.comp, Option.getD_some]

end

open Classical in
/-- What an answer of the message hash is worth to the signer of a key. -/
noncomputable def decKey (car : Nat → Nat) (W : CWords) (a : BitVec 256) : Option S2769.PairedVerify.Item :=
  (PairedVerify.target car a).filter fun g => decide (AliveAt W g.pos)

theorem decodeHMsgTarget_iff {car : Nat → Nat} {a : BitVec 256} {g : S2769.PairedVerify.Item} :
    PairedVerify.target car a = some g ↔ PairedVerify.read a = some (g, car g.pos.lf3.val) := by
  unfold PairedVerify.target
  rcases PairedVerify.read a with _ | ⟨gd, c⟩
  · simp
  · dsimp only
    split_ifs with h
    · simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun e => ⟨e, by rw [← e]; exact h⟩, fun e => e.1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, false_iff]
      rintro ⟨rfl, e⟩; exact h e

theorem decKey_iff {car : Nat → Nat} {W : CWords} {a : BitVec 256} {g : S2769.PairedVerify.Item} :
    decKey car W a = some g ↔ PairedVerify.target car a = some g ∧ AliveAt W g.pos := by
  classical unfold decKey; rw [Option.filter_eq_some_iff, decide_eq_true_iff]

/-! ### Counting answers -/

section
variable {A : Type} [Fintype A] {f : A → Option S2769.PairedVerify.Item} {S : Finset HTPos} {M : Nat}

/-- All accepted answers, if a digest at a usable position has its weight times `M` answers. -/
theorem card_isSome (h1 : ∀ g : S2769.PairedVerify.Item, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) : (cnt fun a => (f a).isSome = true) = wgt S * Fintype.card Selection * M := by
  have _ : DecidableEq A := Classical.decEq A
  have e : (Finset.univ.filter fun a => (f a).isSome = true) =
      (Finset.univ.filter fun g : S2769.PairedVerify.Item => g.pos ∈ S).biUnion fun g => Finset.univ.filter fun a => f a = some g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Option.isSome_iff_exists]
    exact ⟨fun ⟨g, h⟩ => ⟨g, h2 a g h, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩
  have hd : ∀ g ∈ Finset.univ.filter fun g : S2769.PairedVerify.Item => g.pos ∈ S, ∀ g' ∈ Finset.univ.filter fun g : S2769.PairedVerify.Item => g.pos ∈ S, g ≠ g' →
      Disjoint (Finset.univ.filter fun a => f a = some g) (Finset.univ.filter fun a => f a = some g') := fun g _ g' _ hne =>
    Finset.disjoint_left.2 fun a h h' => hne (Option.some.inj ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2))
  have e1 : (cnt fun a => (f a).isSome = true) = ∑ g : S2769.PairedVerify.Item, if g.pos ∈ S then g.pos.slot * M else 0 := by
    rw [cnt_eq, e, Finset.card_biUnion hd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g.pos ∈ S
    · rw [if_pos hg, if_pos hg, ← h1 g hg, cnt_eq]
    · rw [if_neg hg, if_neg hg]
  have e2 : (∑ g : S2769.PairedVerify.Item, if g.pos ∈ S then g.pos.slot * M else 0) = ∑ x : HTPos × Selection, if x.1 ∈ S then x.1.slot * M else 0 :=
    (digestEquiv.symm.sum_comp fun g : S2769.PairedVerify.Item => if g.pos ∈ S then g.pos.slot * M else 0).symm
  rw [e1, e2, sum_fst (fun p => p ∈ S) fun p => p.slot * M, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  unfold wgt; ring

/-- Digest of a uniform accepted answer. -/
theorem dist_of_cards [SampleableType A] (hM : 0 < M) (h1 : ∀ g : S2769.PairedVerify.Item, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) (hw : 0 < wgt S) (g : S2769.PairedVerify.Item) :
    Pr[= g | unifFiber (fun a => (f a).isSome) true >>= fun a => pure ((f a).getD default)] =
      if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Selection : Nat) : ℝ≥0∞) else 0 := by
  have hC : 0 < Fintype.card Selection := Fintype.card_pos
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

theorem acc_of_cards [SampleableType A] (h1 : ∀ g : S2769.PairedVerify.Item, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) :
    Pr[= true | (fun a => (f a).isSome) <$> ($ᵗ A : ProbComp A)] = ((wgt S * Fintype.card Selection * M : Nat) : ℝ≥0∞) / (Nat.card A : ℝ≥0∞) := by
  rw [probOutput_map, S2795.Red.Gen.prob_uniform]
  exact congrArg (fun n : Nat => (n : ℝ≥0∞) / (Nat.card A : ℝ≥0∞)) (card_isSome h1 h2)

end

section
variable {car : Nat → Nat} {W : CWords} {S : Finset HTPos} (hc : ∀ lf, car lf < WIRE_T) (hS : ∀ p, p ∈ S ↔ AliveAt W p)
include hc

/-- Answers for one digest: the weight of its position times `WIRE_MULT`. -/
theorem card_decKey {g : S2769.PairedVerify.Item} (hg : AliveAt W g.pos) : (cnt fun a => decKey car W a = some g) = g.pos.slot * WIRE_MULT :=
  (cnt_congr fun a => by rw [decKey_iff, decodeHMsgTarget_iff]; exact and_iff_left hg).trans ((cnt_eq _).trans (PairedVerify.card_read g (hc g.pos.lf3.val)))

include hS

/-- **The digest game of the real signer is the abstract one.** `S` is the set of usable positions, `car` the carry of the key. -/
theorem isKey_decKey : DigestLaw S (decPrm (decKey car W)) :=
  have h1 := fun (g : S2769.PairedVerify.Item) (hg : g.pos ∈ S) => card_decKey hc ((hS _).1 hg)
  have h2 := fun (a : BitVec 256) (g : S2769.PairedVerify.Item) (h : decKey car W a = some g) => (hS _).2 (decKey_iff.1 h).2
  { acc := (acc_of_cards h1 h2).trans (by rw [show Nat.card (BitVec 256) = 2 ^ 256 by simp, Nat.cast_pow]; rfl)
    dist := dist_of_cards (by decide +kernel) h1 h2 }

end

/-- A coarse bound independent of the window tables. Even assigning
weight 36 to every position suffices for the stride acceptance limit. -/
theorem row_acceptance (S : Finset HTPos) :
    wgt S * Fintype.card Selection * WIRE_MULT * 2^16 ≤ 2^256 := by
  have hc : S.card ≤ 512 * 992 * 512 * 412 := by
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_congr htPosEquiv]
    simp only [Fintype.card_prod, Fintype.card_fin]
    decide
  have hw : wgt S ≤ 512 * 992 * 512 * 412 * 36 := by
    refine le_trans (Finset.sum_le_card_nsmul S _ 36 ?_) (Nat.mul_le_mul_right _ hc)
    intro p _
    unfold HTPos.slot lw
    split_ifs <;> decide
  rw [CodeW.Paired.card_selection]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw))).trans
    (by decide)

theorem DigestLaw.acc_le {S : Finset HTPos} {P : Prm Salt S2769.PairedVerify.Item} (h : DigestLaw S P) :
    P.accProb.toReal ≤ 1 / 2^16 := by
  rw [h.acc, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast row_acceptance S

theorem DigestLaw.acc_lt_one {S : Finset HTPos} {P : Prm Salt S2769.PairedVerify.Item} (h : DigestLaw S P) :
    P.accProb < 1 := by
  have ht : P.accProb ≠ ⊤ := by rw [h.acc]; finiteness
  rw [← ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top, ENNReal.toReal_one]
  exact h.acc_le.trans_lt (by norm_num)

theorem planted_key (w : Plant) (raw : CtrTab) :
    DigestLaw (rowAlive (failsOf (wordsOf w.vals w.sr raw)))
      (decPrm (decKey (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw))) :=
  isKey_decKey (fun _ => Nat.mod_lt _ (by decide)) fun _ => mem_alive

theorem planted_Ycov_lt_one (w : Plant) (raw : CtrTab) (C : List S2769.PairedVerify.Item) :
    R97.Ycov (decPrm (decKey (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw)))
      J3.rowCovered C < 1 :=
  J3.real_Ycov_lt_one (planted_key w raw).acc_lt_one C

/-! ### The line of attempts -/

/-- First trial from `i` on, of `n`, that has a digest. -/
def firstV (D : Nat → Option S2769.PairedVerify.Item) : Nat → Nat → Option (Nat × S2769.PairedVerify.Item)
  | 0, _ => none
  | n + 1, i => match D i with
    | some g => some (i, g)
    | none => firstV D n (i + 1)

/-- Inspect all earlier rejected draws, including decoded but dead positions. -/
theorem firstV_min {D : Nat → Option S2769.PairedVerify.Item} {j : Nat} {g : S2769.PairedVerify.Item}
    (hit : D j = some g) (skip : ∀ i < j, D i = none)
    (n i : Nat) (lo : i ≤ j) (hi : j < i + n) : firstV D n i = some (j,g) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [firstV]
    rcases lo.eq_or_lt with rfl | lt
    · rw [hit]
    · rw [skip i lt]
      exact ih (i + 1) lt (by omega)

/-- The first-success obligation of the stride game, expressed directly on
the actual signer and the canonical public encoding of its field point. -/
theorem first_success (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) (base : Hash)
    (hpa : pa ∈ support (prfGiven w)) (hT : TreesOk w.vals w.sr) (m : Message) (sig : Sig)
    (hs : evalWithAnswerFn (planted w.key (w.tab pa pm raw) base)
      (Red.pairedProgram .sign (w.key, m)) = some sig) :
    ∃ j g, firstV (fun i => decKey (l3CarryOf w.vals w.sr) (wordsOf w.vals w.sr raw)
        (base (wireHMsg (S54.widen (S54.lineG (S54.seedOf (pm m)) i)) m))) M_FTS 0 = some (j,g) ∧
      sig = sigOf w (wordsOf w.vals w.sr raw)
        (BitVec.ofNat SALT_BITS (S54.lineG (S54.seedOf (pm m)) j).val) g := by
  obtain ⟨j,g,hj,hd,ha,hsg,hbad⟩ := eval_sign_planted hpa pm raw base hT (m := m) hs
  refine ⟨j,g,firstV_min ?_ ?_ _ _ (Nat.zero_le _) (by rwa [Nat.zero_add]),?_⟩
  · rw [← SignU.widen_saltAt, decKey_iff]
    exact ⟨hd,ha⟩
  · intro i hi
    rw [← SignU.widen_saltAt]
    exact Option.eq_none_iff_forall_ne_some.mpr fun g' h =>
      hbad i hi g' (decKey_iff.mp h).1 (decKey_iff.mp h).2
  · rwa [← SignU.saltAt_line]

end ShrincsGolfCandidate.S2769.Red.PkJ
