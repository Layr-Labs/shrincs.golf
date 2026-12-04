import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay
import ShrincsGolfCandidate.BigRung.Sec.Extract.FrameInj
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalRouting
import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvTargets
import ShrincsGolfCandidate.BigRung.Sec.LabelsProofsNodes
import ShrincsGolfCandidate.BigRung.Sec.LayerMatch

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf OracleComp OracleSpec Spec Sites BlindRates AssemblyGame AssemblyTerminal
open Extract Extract.SpecBridge LabelsProofs

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

private theorem root_message (hash : Hash) (sk : SecretKey) (i : Fin LAYERS) (key : BitVec 40)
    (hk : key.toNat < 2 ^ keyBits i) :
    low .w128 (labelTable hash sk (rootSite i key)) = (FS hash sk).msgH i.val key.toNat := by
  rcases i with ⟨_ | n, hn⟩
  · exact froot_eq hash sk key
  · let below : Fin LAYERS := ⟨n, by omega⟩
    have bounds : ∀ j : Fin LAYERS, ∀ h : j.val + 1 < LAYERS,
        keyBits ⟨j.val + 1, h⟩ + (layer j).height ≤ 40 := by decide
    have fits : SubtreeFits 40 (layer below).height key.toNat := by
      apply (Nat.mul_le_mul_right (2 ^ (layer below).height) hk).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (bounds below hn)
    have heights : ∀ j : Fin LAYERS, (shapeOf frozen).h j.val = (layer j).height := by decide
    change _ = (FS hash sk).onodeH below.val ((shapeOf frozen).h below.val) key.toNat
    rw [heights]
    exact onodeAt_eq hash sk below (Fin.last _) key fits

theorem noLayerMatch (a : Adversary sizes) (Q : ℕ) (t : List TapeDigest.Row) (g : Table sites.Site)
    (w : CutOut × St7) (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)))
    (sk : SecretKey) (residual : Hash) (hc : AssemblyReplay.Explains g sk w residual) (rows : ProbeRows w)
    (origin : LayerDigest.LOrigin nL w.2.1.2) (hflag : w.2.1.2.hit = false) :
    ∀ q ∈ w.1.2.filterMap probeOf, ¬ QEvent (FS (BlindSitesSound.overlay sites g residual) sk).LayerMatch q := by
  let hash := BlindSitesSound.overlay sites g residual
  obtain ⟨hsearch, hprobe⟩ := AssemblyInv.targetsInv a Q t g w hw
  have root (i : Fin LAYERS) (key : BitVec 40) (hr : key.toNat < 2 ^ keyBits i) :
      low .w128 (g (rootSite i key)) = (FS hash sk).msgH i.val key.toNat := by
    exact (congrArg (fun table : Table sites.Site => low .w128 (table (rootSite i key))) hc.table).trans
      (root_message hash sk i key hr)
  intro q hq hevent
  have hclass : classOf q = some .odig := by
    obtain ⟨call, hr, rfl, he⟩ := hevent
    rw [classOf_frame hr]
    cases call <;> first | rfl | exact False.elim he
  apply LayerMatch.no_qevent_layerMatch hash sk origin hflag hc.ltable (rows.odig q hq hclass) _ _ hevent
  · intro i key val hdone
    obtain ⟨hr, hv⟩ := hsearch i key val hdone
    exact hv.trans (root i key hr)
  · intro i key ctr msg hr y ko hf
    obtain ⟨hi, hframe, hkey, _⟩ := frame_odig hr
    let layerIdx : Fin LAYERS := ⟨i, hi⟩
    let keyBV := BitVec.ofNat 40 key
    have hn : keyBV.toNat = key := toNat_ofNat_of_lt (lt_trans hkey (by decide))
    have keys : ∀ j : Fin LAYERS,
        (shapeOf frozen).off (shapeOf frozen).d - (shapeOf frozen).off j.val = keyBits j := by decide
    have hb : keyBV.toNat < 2 ^ keyBits layerIdx := by
      rw [hn, ← keys]
      exact hr.1.2
    rw [hframe] at hf
    have hk := hprobe _ _ _ hf _ (parseOdig_encode ..) hb
    refine ⟨hi, ?_⟩
    change ko = some (layerIdx, keyBV, low .w128 (g (rootSite layerIdx keyBV))) at hk
    rw [root layerIdx keyBV hb, hn] at hk
    exact hk

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.noLayerMatch
