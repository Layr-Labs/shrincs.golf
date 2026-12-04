import ShrincsGolfCandidate.BigRung.M.Sig.Sign

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv
open Spec (SigFlat SigParts FOREST_TREES FOREST_HEIGHT CHILD_VALUES LAYERS layer)

private theorem range_ofFn {α : Type} {n : ℕ} (f : ℕ → α) (g : Fin n → α) (point : ∀ i : Fin n, f i = g i) :
    (List.range n).map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro j hj _; simp only [List.length_map, List.length_range] at hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]; exact point ⟨j, hj⟩

theorem Fields.verifyTreePart {s : MachineState} {flat : SigFlat} (h : Fields s flat) (t : Fin FOREST_TREES) :
    ((List.range CHILD_VALUES).map (fun u => valueAt s (treeSlot t u) (treeBit t u)),
     (List.range FOREST_HEIGHT).map (fun e => read128 s (BitVec.ofNat 64 (treePathSlot t e)))) =
      (Spec.partsOf flat).fparts.getD t ([], []) := by
  simp only [Spec.partsOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some]
  exact Prod.ext (range_ofFn _ _ (h.forestValue t)) (range_ofFn _ _ (h.treePath t))

theorem Fields.verifyLayerPart {s : MachineState} {flat : SigFlat} (h : Fields s flat) (i : Fin LAYERS) :
    ((List.range (layer i).chains).map (fun c => valueAt s (layerSlot i c) (layerBit i c)),
     (List.range (layer i).height).map (fun e => read128 s (BitVec.ofNat 64 (layerPathSlot i e)))) =
      (Spec.partsOf flat).lparts.getD i ([], []) := by
  simp only [Spec.partsOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some]
  exact Prod.ext (range_ofFn _ _ (h.layerValue i)) (range_ofFn _ _ (h.layerPath i))

def Recorded (s : MachineState) (slot pos : ℕ) (v : BitVec 129) : Prop :=
  read128 s (slotAddr slot) = v.extractLsb' 0 128 ∧ tailBit s pos = v.getLsbD 128

structure RecordedParts (s : MachineState) (p : SigParts) : Prop where
  rand : read128 s (slotAddr 0) = p.R
  digest : tailField s 0 25 = p.dctr
  counter : ∀ i : Fin LAYERS, tailField s (Spec.layerCounterBit i) 23 = p.ctrs.getD i 0
  tree : ∀ (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES), Recorded s (Spec.forestValueSlot t u) (Spec.forestExtraBit t u)
    ((p.fparts.getD t ([], [])).1.getD u 0)
  treePath : ∀ (t : Fin FOREST_TREES) (e : Fin FOREST_HEIGHT), read128 s (slotAddr (Spec.forestPathSlot t e)) =
    (p.fparts.getD t ([], [])).2.getD e 0
  layerValue : ∀ (i : Fin LAYERS) (c : Fin (layer i).chains), Recorded s (Spec.layerOffset i / 16 + c) (Image.layerExtraBit i + c)
    ((p.lparts.getD i ([], [])).1.getD c 0)
  layerPath : ∀ (i : Fin LAYERS) (e : Fin (layer i).height), read128 s (slotAddr (Spec.layerOffset i / 16 + (layer i).chains + e)) =
    (p.lparts.getD i ([], [])).2.getD e 0

private theorem addrTree (t u : ℕ) : slotAddr (Spec.forestValueSlot t u) = BitVec.ofNat 64 (treeSlot t u) := by
  change BitVec.ofNat 64 (2048 + 16 * (1 + 18 * t + u)) = BitVec.ofNat 64 (2064 + 288 * t + 16 * u); congr 1; omega

private theorem addrTreePath (t e : ℕ) : slotAddr (Spec.forestPathSlot t e) = BitVec.ofNat 64 (treePathSlot t e) := by
  change BitVec.ofNat 64 (2048 + 16 * (1 + 18 * t + 11 + e)) = BitVec.ofNat 64 (2240 + 288 * t + 16 * e); congr 1; omega

private theorem addrLayerBase (i : Fin LAYERS) : 2048 + 16 * (Spec.layerOffset i / 16) = (Image.layerEntry i).slot := by
  revert i; decide

private theorem addrLayer (i : Fin LAYERS) (c : ℕ) : slotAddr (Spec.layerOffset i / 16 + c) = BitVec.ofNat 64 (layerSlot i c) := by
  unfold slotAddr layerSlot; rw [← addrLayerBase]; change BitVec.ofNat 64 (2048 + _) = _; congr 1; omega

private theorem addrLayerPath (i : Fin LAYERS) (e : ℕ) : slotAddr (Spec.layerOffset i / 16 + (layer i).chains + e) =
    BitVec.ofNat 64 (layerPathSlot i e) := by
  unfold slotAddr layerPathSlot; rw [← addrLayerBase]; change BitVec.ofNat 64 (2048 + _) = _; congr 1; omega

theorem RecordedParts.fields {s : MachineState} {flat : SigFlat} (h : RecordedParts s (Spec.partsOf flat)) : Fields s flat := by
  obtain ⟨hr, hd, hc, ht, htp, hl, hlp⟩ := h
  simp only [Spec.partsOf, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt, dif_pos, Option.getD_some,
    Recorded, addrTree, addrTreePath, addrLayer, addrLayerPath] at hc ht htp hl hlp
  exact ⟨hr, hd, hc, fun t u => (ht t u).1, fun t u => (ht t u).2, htp,
    fun i c => (hl i c).1, fun i c => (hl i c).2, hlp⟩

theorem signOutput_of_recorded (s : MachineState) (p : SigParts) (shape : Spec.SigWellFormed Spec.frozen p)
    (written : RecordedParts s p) (pad254 : tailBit s 254 = false) (pad255 : tailBit s 255 = false) :
    readOutput Image.submission.sizes Image.submission.layout .sign s = Spec.encodeSig Spec.frozen p := by
  obtain ⟨flat, encoded, _, parts⟩ := Spec.encodeSig_bridge p shape
  rw [← parts] at written
  rw [encoded]; exact signOutput_pack s flat written.fields pad254 pad255

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.Fields.verifyTreePart
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.Fields.verifyLayerPart
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.signOutput_of_recorded
