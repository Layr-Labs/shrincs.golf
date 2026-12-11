import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.UnsentBill1
import ShrincsGolfCandidate.Match.UnsentLeak3
import ShrincsGolfCandidate.Match.RedPkESite

/-!
# A hidden search, given that it succeeds or fails (`UnsentBill2.lean`)
`Seen.al` fixes for each search below a leaf (layers 0 to 3) whether it succeeds (`Fix`). Otherwise an unpublished search is uniform, so this costs one factor `1 / Pr[Fix]`
(`cond_le`): at most 2 if the search succeeds, at most `2 ^ 60` if it fails, and 1 for a search that `al` does not fix.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkF

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Red (Gen.Free Gen.unif Gen.prob_unif Gen.prob_uniform Gen.card_ne_zero')
open scoped ENNReal

abbrev Strm : Type := TimeN → BitVec 256

/-- What `al` says about the stream of `t`. -/
def Fix (w0 : Plant) (t : STree) (f : Strm) : Prop := t.up.isSome → (pairA f t).isSome = (pairA (w0.sr t) t).isSome

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

open Classical in
noncomputable def putS (t : STree) (w : Plant) (f : Strm) : Plant := { w with sr := Function.update w.sr t f }

theorem fix_seen {t : STree} {w : Plant} (h : Seen sd sw w0 w) : Fix w0 t (w.sr t) := fun hu => by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hu
  obtain rfl := up_some hf
  exact h.al f

/-- The class without `Fix` at `t`. -/
def Wide (sd : List GoodDigest) (sw : Words) (w0 : Plant) (t : STree) (w : Plant) : Prop := ∃ f, Seen sd sw w0 (putS t w f)

theorem put_put (t : STree) (w : Plant) (f g : Strm) : putS t (putS t w f) g = putS t w g := by unfold putS; simp only [Function.update_idem]
theorem put_self (t : STree) (w : Plant) : putS t w (w.sr t) = w := by unfold putS; simp only [Function.update_eq_self]

theorem wide_free (t : STree) : Gen.Free (Wide sd sw w0 t) (fun w => w.sr t) (putS t) :=
  ⟨fun _ _ => by unfold putS; exact Function.update_self .., fun w f g => put_put t w f g, put_self t, fun w u ⟨f, h⟩ => ⟨f, by rw [put_put]; exact h⟩⟩

theorem seen_iff {t : STree} (ht : ¬ Pub sd sw t) (w : Plant) : Seen sd sw w0 w ↔ Wide sd sw w0 t w ∧ Fix w0 t (w.sr t) := by
  refine ⟨fun h => ⟨⟨w.sr t, by rw [put_self]; exact h⟩, fix_seen h⟩, fun ⟨⟨f, h⟩, hb⟩ => ?_⟩
  have e : ∀ x, x ≠ t → (putS t w f).sr x = w.sr x := fun x hx => Function.update_of_ne hx _ _
  refine ⟨h.gs, h.fe, h.av, fun x hx => (e x fun a => ht (a ▸ hx)).symm.trans (h.sr x hx), h.rt, fun g => ?_⟩
  by_cases hg : g.sub = t
  · rw [hg]; exact hb (by rw [← hg, sub_up g]; rfl)
  · rw [← e _ hg]; exact h.al g

/-- **One hidden search, given everything shown.** -/
theorem cond_le {t : STree} (ht : ¬ Pub sd sw t) (E : Strm → Prop) : Pr[fun w => E (w.sr t) | rem sd sw w0] ≤ Pr[E | $ᵗ Strm] / Pr[Fix w0 t | $ᵗ Strm] := by
  have hw : ∃ w, Wide sd sw w0 t w := ⟨w0, w0.sr t, by rw [put_self]; exact Seen.refl w0⟩
  have : Nonempty {w // Wide sd sw w0 t w} := ⟨⟨_, hw.choose_spec⟩⟩
  have a1 := (wide_free (sd := sd) (sw := sw) (w0 := w0) t).prob hw (Fix w0 t)
  have a2 := (wide_free (sd := sd) (sw := sw) (w0 := w0) t).prob hw fun f => Fix w0 t f ∧ E f
  have c1 : Nat.card {w // Seen sd sw w0 w} = Nat.card {w // Wide sd sw w0 t w ∧ Fix w0 t (w.sr t)} := Nat.card_congr (Equiv.subtypeEquivRight (seen_iff ht))
  have c2 : Nat.card {w // Seen sd sw w0 w ∧ E (w.sr t)} = Nat.card {w // Wide sd sw w0 t w ∧ Fix w0 t (w.sr t) ∧ E (w.sr t)} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w => by rw [seen_iff ht, and_assoc])
  rw [Gen.prob_unif] at a1 a2
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right (probEvent_mono (p := fun f => Fix w0 t f ∧ E f) fun f _ h => h.2) _)
  rw [← a1, ← a2]
  unfold rem
  rw [Gen.prob_unif, c1, c2]
  simp only [div_eq_mul_inv]
  have n0 := Gen.card_ne_zero' {w // Wide sd sw w0 t w}
  have nt : (Nat.card {w // Wide sd sw w0 t w} : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (.inr (ENNReal.inv_ne_top.2 n0)) (.inr (ENNReal.inv_ne_zero.2 nt)), inv_inv, mul_mul_mul_comm, ENNReal.inv_mul_cancel n0 nt, mul_one]

open Classical in
/-- Cost of knowing whether the search in `t` succeeds. -/
noncomputable def fac (w0 : Plant) (t : STree) : ℝ≥0∞ := if t.up = none then 1 else if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60

theorem fac_le (w0 : Plant) (t : STree) : fac w0 t ≤ if (pairA (w0.sr t) t).isSome then 2 else 2 ^ 60 := by
  unfold fac
  split_ifs <;> first | exact le_rfl | exact one_le_two | exact one_le_pow₀ one_le_two
theorem one_le_fac (w0 : Plant) (t : STree) : 1 ≤ fac w0 t := by
  unfold fac
  split_ifs <;> first | exact le_rfl | exact one_le_two | exact one_le_pow₀ one_le_two

/-- **Hypothesis: layer 0 of `Leak.alive` and `Leak.dead`** (lane B adds them to `UnsentLeak3.lean`). The search below a leaf of layer 0, in its few-time top,
succeeds at least half the time and fails with chance at least `2 ^ -60`. `Leak0.alive0` and `Leak0.dead0` (`Unsent0Law.lean`, with `2 ^ -28`) state this for
`pair0`, which is `pairU` by `top0_eq`. -/
def Law0 : Prop := ∀ w : WotsLeaf, w.l.val = 0 →
  1 / 2 ≤ Pr[fun f : Strm => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ Strm] ∧ 1 / 2 ^ 60 ≤ Pr[fun f : Strm => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ Strm]

theorem div_fix (hL : Law0) (w0 : Plant) (t : STree) (x : ℝ≥0∞) : x / Pr[Fix w0 t | $ᵗ Strm] ≤ fac w0 t * x := by
  have key : ∀ a : ℝ≥0∞, 1 / a ≤ Pr[Fix w0 t | $ᵗ Strm] → x / Pr[Fix w0 t | $ᵗ Strm] ≤ a * x := fun a h => by
    rw [div_eq_mul_inv, mul_comm a]
    refine mul_le_mul_right ?_ _
    rw [← inv_inv a, ENNReal.inv_le_inv, ← one_div]; exact h
  unfold fac
  by_cases hu : t.up = none
  · rw [if_pos hu]
    refine key 1 (le_of_eq ?_)
    rw [div_one, eq_comm, probEvent_eq_one_iff]
    exact ⟨by simp, fun f _ h => by rw [hu] at h; cases h⟩
  · rw [if_neg hu]
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hu
    have hA : 1 / 2 ≤ Pr[fun f : Strm => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ Strm] := by
      by_cases h0 : w.l.val = 0
      · exact (hL w h0).1
      · exact Leak.alive w h0
    have hD : 1 / 2 ^ 60 ≤ Pr[fun f : Strm => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ Strm] := by
      by_cases h0 : w.l.val = 0
      · exact (hL w h0).2
      · exact Leak.dead w h0
    split_ifs with ha
    · refine key _ (hA.trans (probEvent_mono fun f _ h _ => ?_))
      rw [ha, pairA_some hw]; exact h
    · refine key _ (hD.trans (probEvent_mono fun f _ h _ => ?_))
      rw [Bool.eq_false_iff.2 ha, pairA_some hw, h]; rfl

/-- Two answers of a uniform stream are independent. -/
theorem answers_unif {i j : TimeN} (hij : i ≠ j) {A B : BitVec 256 → Prop} {a b : ℝ≥0∞} (hA : Pr[A | $ᵗ BitVec 256] ≤ a) (hB : Pr[B | $ᵗ BitVec 256] ≤ b) :
    Pr[fun f : Strm => A (f i) ∧ B (f j) | $ᵗ Strm] ≤ a * b := by
  have F : Gen.Free (Ω := Strm) (fun _ => True) (fun f => (f i, f j)) fun f u => Function.update (Function.update f i u.1) j u.2 := by
    refine ⟨fun f u => ?_, fun f u u' => ?_, fun f => ?_, fun _ _ _ => trivial⟩
    · rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
    · rw [Function.update_comm hij, Function.update_idem, Function.update_comm hij.symm, Function.update_idem]
    · rw [Function.update_eq_self, Function.update_eq_self]
  refine le_trans (le_of_eq ?_) (F.pair_le ⟨fun _ => 0, trivial⟩ hA hB)
  rw [Gen.prob_uniform, Gen.prob_unif, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Strm => trivial)]
  simp only [true_and]

end ShrincsGolfCandidate.S2769.Red.PkF
