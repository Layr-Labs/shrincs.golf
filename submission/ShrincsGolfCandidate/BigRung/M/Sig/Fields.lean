import ShrincsGolfCandidate.BigRung.M.Sig.Parsed
import ShrincsGolfCandidate.BigRung.M.Lib.LOADV

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv
open Spec (SigFlat FOREST_TREES CHILD_VALUES FOREST_HEIGHT LAYERS layer)

def treeSlot (t u : ℕ) : ℕ := 2064 + 288 * t + 16 * u
def treePathSlot (t e : ℕ) : ℕ := 2240 + 288 * t + 16 * e
def treeBit (t u : ℕ) : ℕ := 117 + 11 * t + u

def layerSlot (i : Fin LAYERS) (c : ℕ) : ℕ := (Image.layerEntry i).slot + 16 * c
def layerPathSlot (i : Fin LAYERS) (e : ℕ) : ℕ := (Image.layerEntry i).slot + 16 * (layer i).chains + 16 * e
def layerBit (i : Fin LAYERS) (c : ℕ) : ℕ := (Image.layerEntry i).extraBit + c

theorem layerLayout (i : Fin LAYERS) : (Image.layerEntry i).slot = 3216 + 528 * i.val ∧
    (Image.layerEntry i).extraBit = 161 + 23 * i.val ∧ (Image.layerEntry i).counterBit = 25 + 23 * i.val := by
  revert i; decide

def valueAt (s : MachineState) (addr pos : ℕ) : BitVec 129 :=
  BitVec.ofBool (tailBit s pos) ++ read128 s (BitVec.ofNat 64 addr)

def fieldAt (s : MachineState) (pos width : ℕ) : ℕ :=
  let addr := TAIL.dw (pos / 64)
  Lib.field (s.getMem addr) (s.getMem (addr + 8)) (pos % 64) width

theorem fieldAt_eq_tailField (s : MachineState) (pos width : ℕ) : fieldAt s pos width = tailField s pos width := by
  have addr (j : ℕ) : TAIL.dw j + 8 = TAIL.dw (j + 1) := by
    unfold Region.dw; rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1
  change Lib.field _ (s.getMem (TAIL.dw (pos / 64) + 8)) _ _ = _
  rw [addr]; rfl

structure Fields (s : MachineState) (flat : SigFlat) : Prop where
  rand : read128 s 2048 = Spec.randomizer flat
  digest : tailField s 0 25 = Spec.digestCounter flat
  counter : ∀ i : Fin LAYERS, tailField s (Image.layerEntry i).counterBit 23 = Spec.layerCounter flat i
  treeLo : ∀ (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES),
    read128 s (BitVec.ofNat 64 (treeSlot t u)) = Spec.lo (Spec.forestValue flat t u)
  treeX : ∀ (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES), tailBit s (treeBit t u) = Spec.xbit (Spec.forestValue flat t u)
  treePath : ∀ (t : Fin FOREST_TREES) (e : Fin FOREST_HEIGHT),
    read128 s (BitVec.ofNat 64 (treePathSlot t e)) = Spec.forestPath flat t e
  layerLo : ∀ (i : Fin LAYERS) (c : Fin (layer i).chains),
    read128 s (BitVec.ofNat 64 (layerSlot i c)) = Spec.lo (Spec.layerValue flat i c)
  layerX : ∀ (i : Fin LAYERS) (c : Fin (layer i).chains), tailBit s (layerBit i c) = Spec.xbit (Spec.layerValue flat i c)
  layerPath : ∀ (i : Fin LAYERS) (e : Fin (layer i).height),
    read128 s (BitVec.ofNat 64 (layerPathSlot i e)) = Spec.layerPath flat i e

private theorem tableLayout : ∀ i : Fin LAYERS,
    (Image.layerEntry i).slot = SIG.base + 16 * Spec.layerBase i ∧
    (Image.layerEntry i).extraBit = Spec.layerExtraBit i 0 ∧
    (Image.layerEntry i).counterBit = Spec.layerCounterOffset i ∧ (layer i).counterBits = 23 ∧
    Spec.layerCounterOffset i + 23 ≤ Spec.TAIL_BITS ∧
    (Image.layerEntry i).extraBit + (layer i).chains ≤ Spec.TAIL_BITS := by decide

theorem SigWords.fields {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig)
    {flat : SigFlat} (hu : Spec.unpack sig = some flat) : Fields s flat := by
  refine ⟨h.parsedSlot hu Spec.randSlot (by decide), h.parsedField hu 0 25 (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, hc, hw, hp, _⟩ := tableLayout i
    rw [hc, Spec.layerCounter, hw]
    exact h.parsedField hu _ 23 (by omega) hp
  · intro t u
    have ht : t.val < 4 := t.isLt
    have hu' : u.val < 11 := u.isLt
    have addr : BitVec.ofNat 64 (treeSlot t u) = slotAddr (Spec.forestValueSlot t u) := by
      change BitVec.ofNat 64 (2064 + 288 * t.val + 16 * u.val) = BitVec.ofNat 64 (2048 + 16 * (1 + 18 * t.val + u.val))
      congr 1; omega
    rw [addr, Spec.forestValue, Spec.lo_mk129]
    exact h.parsedSlot hu _ (by change 1 + 18 * t.val + u.val < 205; omega)
  · intro t u
    rw [Spec.forestValue, Spec.xbit_mk129]
    have ht : t.val < 4 := t.isLt
    have hu' : u.val < 11 := u.isLt
    exact h.parsedBit hu _ (by change 117 + 11 * t.val + u.val < 254; omega)
  · intro t e
    have ht : t.val < 4 := t.isLt
    have he : e.val < 7 := e.isLt
    have addr : BitVec.ofNat 64 (treePathSlot t e) = slotAddr (Spec.forestPathSlot t e) := by
      change BitVec.ofNat 64 (2240 + 288 * t.val + 16 * e.val) = BitVec.ofNat 64 (2048 + 16 * (1 + 18 * t.val + 11 + e.val))
      congr 1; omega
    rw [addr]; exact h.parsedSlot hu _ (by change 1 + 18 * t.val + 11 + e.val < 205; omega)
  · intro i c
    have addr : BitVec.ofNat 64 (layerSlot i c) = slotAddr (Spec.layerValueSlot i c) := by
      unfold layerSlot slotAddr Spec.layerValueSlot; rw [(tableLayout i).1]; congr 1; omega
    rw [addr, Spec.layerValue, Spec.lo_mk129]
    have fit := Spec.layer_fit i
    exact h.parsedSlot hu _ (by unfold Spec.layerValueSlot; rw [Spec.slots_eq]; have := c.isLt; omega)
  · intro i c
    rw [Spec.layerValue, Spec.xbit_mk129]
    have addr : layerBit i c = Spec.layerExtraBit i c := by
      simp only [layerBit, (tableLayout i).2.1, Spec.layerExtraBit, Nat.add_zero]
    rw [← addr]; apply h.parsedBit hu
    have fit := (tableLayout i).2.2.2.2.2
    unfold layerBit; have := c.isLt; omega
  · intro i e
    have addr : BitVec.ofNat 64 (layerPathSlot i e) = slotAddr (Spec.layerPathSlot i e) := by
      unfold layerPathSlot slotAddr Spec.layerPathSlot; rw [(tableLayout i).1]; congr 1; omega
    rw [addr]; have fit := Spec.layer_fit i
    exact h.parsedSlot hu _ (by unfold Spec.layerPathSlot; rw [Spec.slots_eq]; have := e.isLt; omega)

theorem verify_fields (msg : Message) (pk : PublicKey) (sig : SignatureBytes) {flat : SigFlat}
    (hu : Spec.unpack sig = some flat) : Fields (verifyInitial msg pk sig) flat :=
  (verify_sigWords msg pk sig).fields hu

theorem words_of_read128 {s : MachineState} {a : Word} {v : BitVec 128} (h : read128 s a = v) :
    s.getMem a = lo64 v ∧ s.getMem (a + 8) = hi64 v := by rw [← h, read128]; simp

theorem Fields.forestValue {s : MachineState} {flat : SigFlat} (h : Fields s flat)
    (t : Fin FOREST_TREES) (u : Fin CHILD_VALUES) : valueAt s (treeSlot t u) (treeBit t u) = Spec.forestValue flat t u := by
  unfold valueAt; rw [h.treeLo, h.treeX]; exact Spec.mk129_lo_xbit _

theorem Fields.layerValue {s : MachineState} {flat : SigFlat} (h : Fields s flat)
    (i : Fin LAYERS) (c : Fin (layer i).chains) : valueAt s (layerSlot i c) (layerBit i c) = Spec.layerValue flat i c := by
  unfold valueAt; rw [h.layerLo, h.layerX]; exact Spec.mk129_lo_xbit _

theorem Fields.digestGETBITS {s : MachineState} {flat : SigFlat} (h : Fields s flat) :
    Lib.field (s.getMem 5328) (s.getMem 5336) 0 25 = Spec.digestCounter flat := h.digest

theorem Fields.layerGETBITS {s : MachineState} {flat : SigFlat} (h : Fields s flat) (i : Fin LAYERS) :
    fieldAt s (Image.layerEntry i).counterBit 23 = Spec.layerCounter flat i := by
  rw [fieldAt_eq_tailField, h.counter]

theorem loadv_value {s t : MachineState} (post : Lib.LOADV.Post s t) (addr pos : ℕ)
    (ha : s.getReg .x14 = BitVec.ofNat 64 addr) (hb : Lib.LOADV.bit s = pos) :
    read129 t 0x90 = valueAt s addr pos := by rw [post.value, ha, hb]; rfl

def memoryParts (s : MachineState) : Spec.SigParts where
  R := read128 s 2048
  dctr := tailField s 0 25
  ctrs := List.ofFn fun i : Fin LAYERS => fieldAt s (Image.layerEntry i).counterBit 23
  fparts := List.ofFn fun t : Fin FOREST_TREES =>
    (List.ofFn fun u : Fin CHILD_VALUES => valueAt s (treeSlot t u) (treeBit t u),
     List.ofFn fun e : Fin FOREST_HEIGHT => read128 s (BitVec.ofNat 64 (treePathSlot t e)))
  lparts := List.ofFn fun i : Fin LAYERS =>
    (List.ofFn fun c : Fin (layer i).chains => valueAt s (layerSlot i c) (layerBit i c),
     List.ofFn fun e : Fin (layer i).height => read128 s (BitVec.ofNat 64 (layerPathSlot i e)))

theorem Fields.parts {s : MachineState} {flat : SigFlat} (h : Fields s flat) : memoryParts s = Spec.partsOf flat := by
  simp only [memoryParts, Spec.partsOf, h.rand, h.digest, h.layerGETBITS, h.forestValue, h.treePath,
    h.layerValue, h.layerPath]

theorem SigWords.decoded {s : MachineState} {sig : SignatureBytes} (h : SigWords s sig) :
    Spec.decodeSig Spec.frozen sig = if tailDw s 3 >>> 62 = 0 then some (memoryParts s) else none := by
  rw [Spec.decodeSig_bridge sig]; split <;> rename_i hp
  · obtain ⟨flat, hu⟩ := Option.isSome_iff_exists.mp (h.padding_ok.mp hp)
    rw [hu, Option.map_some, (h.fields hu).parts]
  · have hn := h.padding_reject.mp hp
    exact (Spec.decodeSig_bridge sig).symm.trans hn

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.verify_fields
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.loadv_value
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.SigWords.decoded
