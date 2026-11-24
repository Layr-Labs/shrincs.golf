import ShrincsGolfCandidate.ShrincsSignatureMemory
import ShrincsGolfCandidate.ShrincsWordAssembly
/-! Reconstruct the contract's 5776 output bytes from the signing state's semantic fields. -/
namespace ShrincsGolfCandidate.ShrincsSignOutputEncoding
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthRoot (inputNode)
open ShrincsSignatureMemory (forsTree xmss)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

private theorem node_offset (s : MachineState) (base i j : Nat) (h : base+16*i = 224+16*j) :
    inputNode s base i = inputNode s 224 j := by unfold inputNode; rw [h]

theorem nodes_equal (s t : MachineState)
    (hr : inputNode s 224 0 = inputNode t 224 0)
    (hf : ∀ j : Fin 10, forsTree s j = forsTree t j)
    (hx : ∀ l : Fin 5, xmss s l = xmss t l) (k : Fin 361) :
    inputNode s 224 k.val = inputNode t 224 k.val := by
  have hi := k.isLt
  have move (base i : Nat) (hb : base+16*i = 224+16*k.val)
      (he : ShrincsBytes.unpack (inputNode s base i) = ShrincsBytes.unpack (inputNode t base i)) :
      inputNode s 224 k.val = inputNode t 224 k.val := by
    rw [node_offset s _ _ _ hb, node_offset t _ _ _ hb] at he
    exact (ShrincsBytes.equiv 16).symm.injective he
  by_cases hzero : k.val = 0
  · simpa only [hzero] using hr
  by_cases hfend : k.val < 141
  · let j : Fin 10 := ⟨(k.val-1)/14,by omega⟩
    let i := (k.val-1)%14
    have hj : k.val = 1+14*j.val+i := by dsimp [j,i]; omega
    by_cases he : i = 0
    · apply move (240+224*j.val) 0 (by omega)
      exact congrArg (·.sk) (hf j)
    · let n : Fin 13 := ⟨i-1,by dsimp [i] at *; omega⟩
      apply move (256+224*j.val) n.val (by dsimp [n]; omega)
      have h := congrArg (fun z : SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core =>
        z.auth[n.val]'n.isLt) (hf j)
      simpa only [forsTree, Vector.getElem_ofFn] using h
  · let l : Fin 5 := ⟨(k.val-141)/44,by omega⟩
    let i := (k.val-141)%44
    have hl : k.val = 141+44*l.val+i := by dsimp [l,i]; omega
    by_cases he : i < 35
    · let n : Fin 35 := ⟨i,he⟩
      apply move (2480+704*l.val) n.val (by dsimp [n]; omega)
      have h := congrArg (fun z : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core =>
        z.wots[n.val]'n.isLt) (hx l)
      simpa only [xmss, Vector.getElem_ofFn] using h
    · let n : Fin 9 := ⟨i-35,by dsimp [i] at *; omega⟩
      apply move (3040+704*l.val) n.val (by dsimp [n]; omega)
      have h := congrArg (fun z : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core =>
        z.auth[n.val]'n.isLt) (hx l)
      simpa only [xmss, Vector.getElem_ofFn] using h

theorem read_nodes (s : MachineState) (bits : Bytes 5776)
    (hn : ∀ i : Fin 361, inputNode s 224 i.val = bits.extractLsb' (128*i.val) 128) :
    readBuffer s 224 5776 = bits := by
  have words (j : Fin 722) : s.getMem (BitVec.ofNat 64 (224+8*j.val)) = bits.extractLsb' (64*j.val) 64 := by
    let i : Fin 361 := ⟨j.val/2,by have := j.isLt; omega⟩
    have h := hn i
    unfold inputNode at h
    by_cases even : j.val%2 = 0
    · have half := congrArg (fun w : BitVec 128 => w.extractLsb' 0 64) h
      rw [BitVec.extractLsb'_append_eq_right, ShrincsDigestPosition.extract_extract bits (by decide),
        Nat.add_zero] at half
      rwa [show 224+16*i.val = 224+8*j.val by dsimp [i]; omega,
        show 128*i.val = 64*j.val by dsimp [i]; omega] at half
    · have half := congrArg (fun w : BitVec 128 => w.extractLsb' 64 64) h
      rw [BitVec.extractLsb'_append_eq_left, ShrincsDigestPosition.extract_extract bits (by decide)] at half
      rwa [show 224+16*i.val+8 = 224+8*j.val by dsimp [i]; omega,
        show 128*i.val+64 = 64*j.val by dsimp [i]; omega] at half
  change readBuffer s (224#64).toNat (8*722) = bits
  rw [ShrincsRv.readBuffer_eq_words s 224#64 722 (by decide) (by decide)]
  have hwords := ShrincsWordAssembly.readWords_ofFn s 224 722
  rw [hwords, funext words]
  exact ShrincsWordAssembly.word_slices (n := 722) bits

theorem output (s : MachineState) (signature : ShrincsSha2.Signature)
    (hr : ShrincsBytes.unpack (inputNode s 224 0) = signature.randomness)
    (hf : ∀ j : Fin 10, forsTree s j = signature.fors[j.val]'j.isLt)
    (hx : ∀ l : Fin 5, xmss s l = signature.hypertree[l.val]'l.isLt) :
    readBuffer s 224 5776 = ShrincsCompact.signatureWire signature := by
  let bits := ShrincsCompact.signatureWire signature
  let t := ShrincsLoadedInputs.loaded 0 0 bits
  have hd : ShrincsSignatureSlices.decode bits = signature := ShrincsCompact.signatureWire.symm_apply_apply _
  apply read_nodes
  intro i
  refine (nodes_equal s t ?_ ?_ ?_ i).trans (ShrincsSignatureMemory.node 0 0 bits i)
  · apply (ShrincsBytes.equiv 16).symm.injective
    have h := ShrincsSignatureMemory.node 0 0 bits 0
    change inputNode t 224 0 = bits.extractLsb' 0 128 at h
    change ShrincsBytes.unpack (inputNode s 224 0) = ShrincsBytes.unpack (inputNode t 224 0)
    rw [h, ShrincsSignatureSlices.randomness, hd, hr]
  · intro j
    have h := ShrincsSignatureMemory.fors_loaded 0 0 bits j
    rw [hd] at h
    exact (hf j).trans h.symm
  · intro l
    have h := ShrincsSignatureMemory.xmss_loaded 0 0 bits l
    rw [hd] at h
    exact (hx l).trans h.symm

end ShrincsGolfCandidate.ShrincsSignOutputEncoding
#print axioms ShrincsGolfCandidate.ShrincsSignOutputEncoding.output
