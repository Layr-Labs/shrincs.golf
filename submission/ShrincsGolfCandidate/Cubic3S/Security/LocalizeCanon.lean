import ShrincsGolfCandidate.Lib.BudgetsInfra
import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Security.Circuit
import ShrincsGolfCandidate.Cubic3S.Security.CoverGT
import ShrincsGolfCandidate.Cubic3S.Security.Disclosed

/-!
# Cubic3S Track S1: Canonical Signature Pieces (`LocalizeCanon.lean`)

Canonical signature constructors (`canonicalParsedSig`, `canonicalSig`), `honestWotsSearch`,
`TrialRejected`, and small index lemmas shared by `LocalizeHonest` and `LocalizeBackward`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Localize

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Cubic3S.Security.Circuit
open ShrincsGolfCandidate.Cubic3S.Security.Disclosed
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Lib.FiniteTable (hQuery)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 0. Small Closed-Form Helpers (no `fin_cases` inside terms) -/

theorem loc_htHeight_sub_two_lt (l : Fin D_LAYERS) : htHeight l.val - 2 < htHeight l.val := by
  fin_cases l <;> decide

theorem loc_htTopPair_eq (l : Fin D_LAYERS) : 2 ^ (htHeight l.val - 1 - (htHeight l.val - 2)) = 2 := by
  fin_cases l <;> decide

theorem loc_htTopPair_lt (l : Fin D_LAYERS) {b : Nat} (hb : b < 2) :
    b < 2 ^ (htHeight l.val - 1 - (htHeight l.val - 2)) := by
  rw [loc_htTopPair_eq]; exact hb

theorem loc_htTopChild_eq (l : Fin D_LAYERS) : 2 ^ (htHeight l.val - (htHeight l.val - 1)) = 2 := by
  fin_cases l <;> decide

theorem loc_htTopChild_lt (l : Fin D_LAYERS) {b : Nat} (hb : b < 2) :
    b < 2 ^ (htHeight l.val - (htHeight l.val - 1)) := by
  rw [loc_htTopChild_eq]; exact hb

theorem loc_getElem?_finRange {n i : Nat} (h : i < n) : (List.finRange n)[i]? = some ⟨i, h⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using h)]
  exact congrArg some (Fin.ext (by simp))

/-! ### 1. Canonical Signature Pieces & `ParsedSig` Reassembly -/

def canonFtsS1 (v : CircuitVals) (gd : HMsgOut) : Node :=
  labelNode v (ftsTermLeafLabel gd.pos (ftsTermOwner gd) (ftsTermLeaf gd)
    (CAPS_TERM_2 - ftsTermCw gd 2) (Nat.sub_le _ _))

def canonFtsTermEdges (v : CircuitVals) (gd : HMsgOut) : List Node :=
  let x := (ftsTermLeaf gd).val
  [ labelNode v (ftsTermEdgeLabel gd.pos (ftsTermOwner gd) ⟨1, by decide⟩
      ⟨siblingIdx x, siblingIdx_lt_pow (by decide) (ftsTermLeaf gd).isLt⟩
      (CAPS_TERM_1 - ftsTermCw gd 1) (Nat.sub_le _ _)),
    labelNode v (ftsTermEdgeLabel gd.pos (ftsTermOwner gd) ⟨0, by decide⟩
      ⟨siblingIdx (x / 2), siblingIdx_lt_pow (by decide) (by have := (ftsTermLeaf gd).isLt; change _ < 2; omega)⟩
      (CAPS_TERM_0 - ftsTermCw gd 0) (Nat.sub_le _ _)) ]

def canonFtsMidRow (v : CircuitVals) (gd : HMsgOut) (s : Fin R_MID) : List Node :=
  let lf := (ftsMidLeaf gd s).val
  [ labelNode v (ftsMidEdgeLabel gd.pos s (ftsMidOwner gd s) ⟨2, by decide⟩
      ⟨siblingIdx lf, siblingIdx_lt_pow (by decide) (ftsMidLeaf gd s).isLt⟩
      (PHYS_MID_2 - ftsMidCw gd s 2) (Nat.sub_le _ _)),
    labelNode v (ftsMidEdgeLabel gd.pos s (ftsMidOwner gd s) ⟨1, by decide⟩
      ⟨siblingIdx (lf / 2), siblingIdx_lt_pow (by decide) (by have := (ftsMidLeaf gd s).isLt; change _ < 4; omega)⟩
      (PHYS_MID_1 - ftsMidCw gd s 1) (Nat.sub_le _ _)),
    labelNode v (ftsMidEdgeLabel gd.pos s (ftsMidOwner gd s) ⟨0, by decide⟩
      ⟨siblingIdx (lf / 4), siblingIdx_lt_pow (by decide) (by have := (ftsMidLeaf gd s).isLt; change _ < 2; omega)⟩
      (PHYS_MID_0 - ftsMidCw gd s 0) (Nat.sub_le _ _)) ]

def canonFtsChains (v : CircuitVals) (gd : HMsgOut) : List Node :=
  canonFtsTermEdges v gd ++
    ((List.finRange R_MID).map fun step =>
      canonFtsMidRow v gd ⟨15 - step.val, by have := step.isLt; unfold R_MID at *; omega⟩).flatten

def canonFtsUpperAuth (v : CircuitVals) (gd : HMsgOut) : List Node :=
  let u0 := (ftsUIdx gd).val
  [ labelNode v (.inr (ftsUpperSite gd.pos 0 (siblingIdx u0) (by decide)
      (by have h := (ftsUIdx gd).isLt; unfold O_TOP at h
          exact siblingIdx_lt_pow (k := 3) (by decide) (by simpa using h)))),
    labelNode v (.inr (ftsUpperSite gd.pos 1 (siblingIdx (u0 / 2)) (by decide)
      (by have := (ftsUIdx gd).isLt; unfold O_TOP at this
          simpa [U_TOP] using siblingIdx_lt_pow (by decide) (show u0 / 2 < 2 ^ 2 by omega)))),
    labelNode v (.inr (ftsUpperSite gd.pos 2 (siblingIdx (u0 / 4)) (by decide)
      (by have := (ftsUIdx gd).isLt; unfold O_TOP at this
          simpa [U_TOP] using siblingIdx_lt_pow (by decide) (show u0 / 4 < 2 ^ 1 by omega)))) ]

def canonHtSavedChains (v : CircuitVals) (w : WotsLeaf) (d : WotsDigits w.l.val) : List Node :=
  (List.finRange (htL w.l.val)).map fun ci =>
    labelNode v (htChainLabel w.l w.tree w.leaf ci (htMaxStep w.l.val ci.val - (d ci).val) (Nat.sub_le _ _))

def canonHtS1s (v : CircuitVals) (pos : Fin HT_INST) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) : List Node :=
  (List.finRange D_LAYERS).map fun l =>
    let w := wotsLeafOfPos l pos
    (canonHtSavedChains v w (cws l)).getD (Scheme.wotsStep1Idx l.val (cws l)) 0

def canonHtOths (v : CircuitVals) (pos : Fin HT_INST) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) : List Node :=
  ((List.finRange D_LAYERS).map fun l =>
    let w := wotsLeafOfPos l pos
    removeAt (Scheme.wotsStep1Idx l.val (cws l)) (canonHtSavedChains v w (cws l))).flatten

def canonHtAuthPiece (v : CircuitVals) (w : WotsLeaf) : List Node :=
  (List.finRange (htHeight w.l.val)).map fun k =>
    labelNode v (.inr (htTreeSite w.l w.tree k.val (siblingIdx (w.leaf.val / 2 ^ k.val))
      (le_of_lt k.isLt) (by
        apply siblingIdx_lt_pow (by have := k.isLt; omega)
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show k.val + (htHeight w.l.val - k.val) = htHeight w.l.val by have := k.isLt; omega]
        exact w.leaf.isLt)))

def canonHtAuths (v : CircuitVals) (pos : Fin HT_INST) : List Node :=
  ((List.finRange D_LAYERS).map fun l => canonHtAuthPiece v (wotsLeafOfPos l pos)).flatten

def canonicalParsedSig (v : CircuitVals) (r : RVal) (gd : HMsgOut)
    (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) : ParsedSig :=
  mkParsedSig r (canonFtsS1 v gd) (canonFtsChains v gd) (canonFtsUpperAuth v gd)
    (canonHtS1s v gd.pos cws) (canonHtOths v gd.pos cws) (canonHtAuths v gd.pos)
    (List.ofFn ctrs)

def canonicalSig (v : CircuitVals) (r : RVal) (gd : HMsgOut)
    (ctrs : Fin D_LAYERS → Nat) (cws : (l : Fin D_LAYERS) → WotsDigits l.val) : Bytes S_BYTES :=
  encodeSig (canonicalParsedSig v r gd ctrs cws)

/-- Honest `H_wots` counter search for WOTS leaf `w` on its planted merged child pair. -/
def honestWotsSearch (h : Hash) (v : CircuitVals) (w : WotsLeaf) :
    Option (Nat × WotsDigits w.l.val) :=
  let (lt, rt) := honestMsgChild v w
  evalWithAnswerFn h
    (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c lt rt)
      (decodeHWots w.l.val) (htMaxCtr w.l.val) 0)

/-- Trial `k` at `(r0, msg)` is rejected iff `H_msg` fails or some HT layer fails `honestWotsSearch`. -/
def TrialRejected (h : Hash) (v : CircuitVals) (r0 : RVal) (msg : Message) (k : Nat) : Prop :=
  match decodeHMsg (h (wireHMsg (rAt r0 k) msg)) with
  | none => True
  | some gd => ∃ l : Fin D_LAYERS, honestWotsSearch h v (wotsLeafOfPos l gd.pos) = none

theorem length_canonFtsTermEdges (v : CircuitVals) (gd : HMsgOut) :
    (canonFtsTermEdges v gd).length = 2 := rfl

theorem length_canonFtsMidRow (v : CircuitVals) (gd : HMsgOut) (s : Fin R_MID) :
    (canonFtsMidRow v gd s).length = 3 := rfl

theorem length_canonFtsChains (v : CircuitVals) (gd : HMsgOut) :
    (canonFtsChains v gd).length = 50 := by
  unfold canonFtsChains
  rw [List.length_append, length_canonFtsTermEdges, List.length_flatten, List.map_map]
  have h3 : (List.length ∘ fun step : Fin R_MID =>
      canonFtsMidRow v gd ⟨15 - step.val, by have := step.isLt; unfold R_MID at *; omega⟩) = fun _ => 3 :=
    funext fun _ => rfl
  rw [h3]; simp [R_MID]

theorem length_canonHtSavedChains (v : CircuitVals) (w : WotsLeaf) (d : WotsDigits w.l.val) :
    (canonHtSavedChains v w d).length = htL w.l.val := by
  simp [canonHtSavedChains]

theorem length_canonHtAuthPiece (v : CircuitVals) (w : WotsLeaf) :
    (canonHtAuthPiece v w).length = htHeight w.l.val := by
  simp [canonHtAuthPiece]

theorem ftsMidStep_eq (gd : HMsgOut) (s : Fin R_MID) :
    ftsMidStep gd.path53.toNat s.val = ((ftsMidLeaf gd s).val, (ftsMidOwner gd s).val) := by
  have hs := s.isLt
  have hp := gd.path53.isLt
  change gd.path53.toNat < 2 ^ 53 at hp
  unfold ftsMidStep ftsMidLeaf ftsMidOwner
  have h1 : 2 + 3 * (15 - s.val) = 47 - 3 * s.val := by unfold R_MID at hs; omega
  have h2 : gd.path53.toNat / 2 ^ (47 - 3 * s.val) / 8 = gd.path53.toNat / 2 ^ (50 - 3 * s.val) := by
    rw [Nat.div_div_eq_div_mul, show (8 : Nat) = 2 ^ 3 by decide, ← pow_add,
      show 47 - 3 * s.val + 3 = 50 - 3 * s.val by unfold R_MID at hs; omega]
  rw [h1]; dsimp only; rw [h2]
  congr 1
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    simp only [ftsRowWidth, W_FULL, Nat.mul_zero, Nat.sub_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | 1 =>
    simp only [ftsRowWidth, W_FULL]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | sv' + 2 => rfl

theorem childOwner_eq_mod_full {s who lf : Nat} (hs : s < R_MID) (hwho : who < ftsRowWidth s) (hlf : lf < 8) :
    (who * 8 + lf) % W_FULL = childOwner s who lf := by
  unfold childOwner
  match s with
  | 0 =>
    simp only [ftsRowWidth, W_FULL] at hwho ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | 1 =>
    simp only [ftsRowWidth, W_FULL] at hwho ⊢
    all_goals rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  | _ + 2 => rfl

theorem ht_remPos_div (l pos : Nat) : (pos / 2 ^ htBitOffset l) / 2 ^ htHeight l = htTree l pos := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl

theorem ht_remPos_next (l : Nat) (hl : l < 3) (pos : Nat) :
    htTree l pos = pos / 2 ^ htBitOffset (l + 1) := by
  rw [htTree, htBitOffset_succ l hl]

theorem honestMsgChild_wotsLeafOfPos_zero (v : CircuitVals) (pos : Fin HT_INST) :
    honestMsgChild v (wotsLeafOfPos ⟨0, by decide⟩ pos) = forestChildren v pos := by
  unfold honestMsgChild wotsLeafOfPos
  simp only [↓reduceDIte]
  have hpos : htTree 0 pos.val * 512 + htLeaf 0 pos.val = pos.val := by
    unfold htTree htLeaf htBitOffset htHeight
    simp only [pow_zero, Nat.div_one, Nat.zero_add]
    rw [Nat.mul_comm]; exact Nat.div_add_mod pos.val 512
  simp only [hpos, pos.isLt, ↓reduceDIte, Fin.eta]

theorem honestMsgChild_wotsLeafOfPos_succ (v : CircuitVals) (pos : Fin HT_INST) (l : Nat) (hl : l < 3) :
    let lF : Fin D_LAYERS := ⟨l, by unfold D_LAYERS; omega⟩
    let lS : Fin D_LAYERS := ⟨l + 1, by unfold D_LAYERS; omega⟩
    let w := wotsLeafOfPos lF pos
    let hTop : Fin (htHeight lF.val) := ⟨htHeight lF.val - 2, loc_htHeight_sub_two_lt lF⟩
    honestMsgChild v (wotsLeafOfPos lS pos) =
      (labelNode v (.inr (.htH lF w.tree hTop ⟨0, loc_htTopPair_lt lF (by decide)⟩)),
       labelNode v (.inr (.htH lF w.tree hTop ⟨1, loc_htTopPair_lt lF (by decide)⟩))) := by
  intro lF lS w hTop
  unfold honestMsgChild
  simp only [lS, show ¬ l + 1 = 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
  have htr : htTree (l + 1) pos.val * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos.val = htTree l pos.val := by
    rw [ht_remPos_next l hl]
    unfold htTree htLeaf
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have htrF : (⟨htTree (l + 1) pos.val * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos.val, by
      have := htTree_lt l (by unfold D_LAYERS; omega) (lt_trans pos.isLt htInst_lt_pow_total)
      rwa [htr]⟩ : Fin (2 ^ htTreeBits lF.val)) = w.tree := Fin.ext htr
  simp only [wotsLeafOfPos, htrF]
  rfl

end ShrincsGolfCandidate.Cubic3S.Security.Localize
