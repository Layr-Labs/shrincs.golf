-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantOver3
import ShrincsGolfCandidate.Match.UnsentSignTree
set_option debug.skipKernelTC true

/-! The table plan realizes each physical search under one hash. -/

namespace ShrincsGolfCandidate.S2769.Red.PlantU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkACD
open ShrincsGolfCandidate.S2795.Wire (wirePrfMsg wireHMsg queryTag queryTag_wireHMsg)

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_key {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : planted sk t base q = keyEnc t k (t k) := (plan sk).plant_some h base

/-- Call number `i` of the search in `x`, by the two kinds of trees. -/
theorem planted_srch {x : STree} {i : Nat} {q : Query} (hq : (callsOf t.vals (t.sr x) x)[i]? = some q) :
    (x.up = none → planted sk t base q = stream (t.sr x) i) ∧ ∀ w, x.up = some w → planted sk t base q = encOffer (parentCarry t.vals t.sr w) w q (stream (t.sr x) i) := by
  have hi : i < TIMES := (List.getElem?_eq_some_iff.1 hq).1.trans_le (Memo.callsOf_len t.vals (t.sr x) x)
  have hk : keyLoc sk t (.srch x ⟨i, hi⟩) = some q := hq
  have hs : stream (t.sr x) i = t (.srch x ⟨i, hi⟩) := stream_val _ hi
  rw [hs, planted_key sk t base hk]
  refine ⟨fun hu => ?_, fun w hu => ?_⟩ <;> simp only [keyEnc, hu, hq, Equiv.refl_apply]

theorem site (s : Site) (hv : s.virtual = false) (hs : s.inSearch = false) :
    planted sk t base (canonicalQuery t.vals s) = t.vals.av s := by
  have he : keyLoc sk t (.site s) = some (canonicalQuery t.vals s) := by
    simp only [keyLoc, hv, hs]; rfl
  exact planted_key sk t base he

theorem sites (s : Site) (hs : s.inSearch = false) :
    siteAns (planted sk t base) t.vals s = t.vals.av s := by
  cases hv : s.virtual with
  | false => rw [siteAns_of_single _ _ _ hv]; exact site sk t base _ hv hs
  | true => simp only [siteAns, hv, if_true]

theorem fixed {q : Query} {a : BitVec 256} (e : fixedLeaf t.vals q = some a) :
    planted sk t base q = a := by
  unfold fixedLeaf at e
  split at e
  · rename_i l tr lf n xs hf
    split at e
    · rename_i hx
      cases e
      subst xs
      rw [← (S2795.Red.decodeBy_spec hf).2]
      exact site sk t base (.htLeaf l tr lf n) rfl rfl
    · cases e
  · cases e

theorem search (x : STree) (hx : x.up = none) :
    evalWithAnswerFn (planted sk t base) (srchM (ctxOf t.vals x) x) =
    pairA t.vals (t.sr x) x := by
  have e := Memo.callsOf_replay (v := t.vals) (f := t.sr x) (t := x) (planted sk t base)
    (fun _ _ _ => fixed sk t base) (fun _ _ h => (planted_srch sk t base h).1 hx)
  rw [treeProg, hx] at e
  exact e.1

theorem unsent (w : WotsLeaf) :
    evalWithAnswerFn (planted sk t base) (realU (skipOK w.l.val) t.vals w (parentCarry t.vals t.sr w)) =
    pairA t.vals (t.sr w.sub) w.sub := by
  rw [Unsent4.evalU _ _ t.sr]
  have e := Memo.callsOf_replay (v := t.vals) (f := t.sr w.sub) (t := w.sub)
    (Unsent4.unshift (planted sk t base) (parentCarry t.vals t.sr w) w)
    (fun q _ a he => by
      rw [Unsent4.unshift, Unsent4.enc_eq (fixed_tag he)]
      exact fixed sk t base he)
    (fun i q hq => by
      rw [Unsent4.unshift, (planted_srch sk t base hq).2 w (sub_up w), Equiv.symm_apply_apply])
  rw [treeProg, sub_up] at e
  exact e.1

theorem prf (c : PrfCall) : planted sk t base (prfQuery (skSeedOf sk) c) = t (.prf c) :=
  planted_key sk t base (k := .prf c) rfl

theorem msg (m : Message) : planted sk t base (wirePrfMsg (skPrfOf sk) m) = t (.msg m) :=
  planted_key sk t base (k := .msg m) rfl

theorem hMsg (r : RVal) (m : Message) : planted sk t base (wireHMsg r m) = base (wireHMsg r m) := by
  refine (plan sk).plant_none (fun k hk => ?_) base
  have ht := queryTag_keyLoc hk
  rw [queryTag_wireHMsg] at ht
  rcases ht with ht | ⟨-, ht⟩
  · cases k <;> (dsimp only [keyTag] at ht; exact absurd ht (by decide))
  · exact absurd ht (by decide)

end

/-- The signer input from the static computation of chains and owners. -/
structure Inputs (sk : SecretKey) (t : HTab) (base : Hash) : Prop where
  ends : ∀ (l : Fin 4) (tr : TreeN l.val) (active : Option Nat),
    (evalWithAnswerFn (planted sk t base) (PairedVerify.NewRow.htLeavesM (skSeedOf sk) l.val tr.val active)).1 =
      leafVals t.vals l tr
  owners : ∀ gd : PairedVerify.Item,
    (evalWithAnswerFn (planted sk t base) (PairedVerify.signRounds (skSeedOf sk) gd ROUNDS [])).1 =
      ownerTops t.vals (posFin gd.pos)

variable {sk : SecretKey} {t : HTab} {base : Hash}

theorem Inputs.top (I : Inputs sk t base) :
    (evalWithAnswerFn (planted sk t base) (htTreeM (skSeedOf sk) 3 0)).top =
      SignU.selected t.vals t.sr topTree := by
  rw [htTreeM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  have he : (evalWithAnswerFn (planted sk t base) (htLeavesM (skSeedOf sk) 3 0 none)).1 =
      leafVals t.vals 3 ⟨0, by decide⟩ := I.ends 3 ⟨0, by decide⟩ none
  rw [he]
  exact search sk t base topTree up_top

theorem Inputs.replay (I : Inputs sk t base) :
    SignU.Replay (planted sk t base) (skSeedOf sk) t.vals t.sr :=
  ⟨fun p l hl => I.ends ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree _,
    I.owners, unsent sk t base⟩

end ShrincsGolfCandidate.S2769.Red.PlantU
