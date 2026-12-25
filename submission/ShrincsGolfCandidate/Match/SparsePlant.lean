-- Modified 2026-12-18 by Kasimir for paired digest acceptance and the revised leaf row.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantOver4
set_option debug.skipKernelTC true

/-! The active traces and the sparse top resume the same planted chains.
Neither the lookup path nor the trace storage changes the bytes opened. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (map_finRange)

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
  (pm : MsgTab) (raw : CtrTab) (base : Hash)
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base
local notation "seed" => skSeedOf w.key

include hpa

theorem opened (f : WotsLeaf) (ds : List Nat) :
    PairedVerify.NewRow.opened oracle seed f.l.val f.tree.val ds f.leaf.val =
      (List.finRange (htL f.l.val)).map fun c =>
        labelNode w.vals (chainLabel f.l f.tree f.leaf c (PairedVerify.NewRow.width f.l.val c.val - 1 - ds.getD c.val 0) (Nat.sub_le _ _)) := by
  rw [PairedVerify.NewRow.opened, ← map_finRange]
  refine List.map_congr_left fun c _ => ?_
  rw [PairedVerify.NewRow.width_eq f.l.isLt, PkACD.chain_val w.key tab base f.l f.tree f.leaf c _ (Nat.sub_le _ _), Plant.tab_vals hpa]

theorem layer_open (p : HTPos) {l : Nat} (hl : l < 3) (win : Selected) (ds : List Nat)
    (hp : selected w.vals w.sr (here p ⟨l, by omega⟩) = some win.pair) :
    PairedVerify.NewRow.openLayer p l win (PairedVerify.NewRow.activeAt oracle seed l (htTree l p.nat) (p.leafAt l)) ds =
      layerOut w (wotsLeafAt ⟨l, by omega⟩ p) (0,ds) := by
  have he := opened hpa pm raw base (wotsLeafAt ⟨l, by omega⟩ p) ds
  unfold selected here at hp
  rw [PairedVerify.NewRow.openLayer, layerOut]
  dsimp only
  erw [hp, Option.getD_some, PairedVerify.NewRow.active_open, ← he, if_neg (show (wotsLeafAt ⟨l, by omega⟩ p).l.val ≠ 3 from hl.ne)]
  rfl

theorem top_open (p : HTPos) {q : VT × VT} (ds : List Nat)
    (hp : selected w.vals w.sr topTree = some q) :
    evalWithAnswerFn oracle (signTopM seed ⟨q, Corr.cache3 oracle seed⟩ p ds) =
      layerOut w (wotsLeafAt 3 p) (0,ds) := by
  have he := opened hpa pm raw base (wotsLeafAt 3 p) ds
  have ht : (wotsLeafAt 3 p).tree.val = 0 := by
    have h : (wotsLeafAt 3 p).tree.val < 1 := (wotsLeafAt 3 p).tree.isLt
    omega
  have hp' : selected w.vals w.sr (here p 3) = some q :=
    (congrArg (selected w.vals w.sr) (top_tree p)).trans hp
  unfold selected here at hp'
  rw [ht] at he
  rw [Corr.eval_signTopM _ _ _ _ (Red.leafAt_lt p (by decide)), layerOut]
  dsimp only
  erw [hp', Option.getD_some, ← he, if_pos (show (wotsLeafAt 3 p).l.val = 3 from rfl)]
  rfl

end ShrincsGolfCandidate.S2769.Red.SignU
