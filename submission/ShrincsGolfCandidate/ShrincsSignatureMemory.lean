import ShrincsGolfCandidate.ShrincsSignatureSlices
import ShrincsGolfCandidate.ShrincsLoadedInputs
import ShrincsGolfCandidate.ShrincsForsAuthRoot

/-! Exact signature words and nodes in the verifier's initial memory. -/
namespace ShrincsGolfCandidate.ShrincsSignatureMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsLoadedInputs (loaded)
open ShrincsForsAuthRoot (inputNode)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

theorem word (message : Message) (pk : PublicKey) (signature : Bytes 5776) (i : Fin 722) :
    (loaded message pk signature).getMem (BitVec.ofNat 64 (224+8*i.val)) =
      signature.extractLsb' (64*i.val) 64 := by
  rw [ShrincsLoadedInputs.loaded_memory]
  exact ShrincsLoading.written_value signature i.val _ 224 (by have := i.isLt; omega) (by decide)

theorem node (message : Message) (pk : PublicKey) (signature : Bytes 5776) (i : Fin 361) :
    inputNode (loaded message pk signature) 224 i.val =
      signature.extractLsb' (128*i.val) 128 := by
  have h0 := word message pk signature ⟨2*i.val, by have := i.isLt; omega⟩
  have h1 := word message pk signature ⟨2*i.val+1, by have := i.isLt; omega⟩
  simp only [Fin.val_mk] at h0 h1
  have ho0 : 224+8*(2*i.val) = 224+16*i.val := by omega
  have ho1 : 224+8*(2*i.val+1) = 224+16*i.val+8 := by omega
  rw [ho0] at h0
  rw [ho1] at h1
  unfold inputNode
  rw [h0, h1, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  rw [show 64*(2*i.val) = 128*i.val by omega]

theorem node_at (message : Message) (pk : PublicKey) (signature : Bytes 5776)
    (base index : Nat) (i : Fin 361) (hoff : base+16*index = 224+16*i.val) :
    inputNode (loaded message pk signature) base index =
      signature.extractLsb' (128*i.val) 128 := by
  have he : inputNode (loaded message pk signature) base index =
      inputNode (loaded message pk signature) 224 i.val := by
    unfold inputNode
    rw [hoff]
  exact he.trans (node message pk signature i)

def xmss (s : MachineState) (layer : Fin 5) :
    SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core :=
  ⟨Vector.ofFn (fun i : Fin 35 => ShrincsBytes.unpack (inputNode s (2480+704*layer.val) i.val)),
   Vector.ofFn (fun i : Fin 9 => ShrincsBytes.unpack (inputNode s (3040+704*layer.val) i.val))⟩

private theorem xmss_ext
    (a b : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core)
    (hw : a.wots = b.wots) (ha : a.auth = b.auth) : a = b := by
  cases a
  cases b
  cases hw
  cases ha
  rfl

theorem xmss_loaded (message : Message) (pk : PublicKey) (bits : Bytes 5776) (layer : Fin 5) :
    xmss (loaded message pk bits) layer =
      (ShrincsSignatureSlices.decode bits).hypertree[layer.val] := by
  apply xmss_ext
  · apply Vector.ext
    intro j hj
    change j < 35 at hj
    simp only [xmss, Vector.getElem_ofFn]
    conv_lhs => rw [node_at message pk bits _ _
      ⟨141+44*layer.val+j, by have := layer.isLt; omega⟩
      (by simp only [Fin.val_mk]; omega)]
    have ho : 128*(141+44*layer.val+j) = 8*(2256+704*layer.val+16*j) := by omega
    simp only [Fin.val_mk, ho]
    exact ShrincsSignatureSlices.wots bits layer ⟨j, hj⟩
  · apply Vector.ext
    intro j hj
    change j < 9 at hj
    simp only [xmss, Vector.getElem_ofFn]
    conv_lhs => rw [node_at message pk bits _ _
      ⟨176+44*layer.val+j, by have := layer.isLt; omega⟩
      (by simp only [Fin.val_mk]; omega)]
    have ho : 128*(176+44*layer.val+j) = 8*(2816+704*layer.val+16*j) := by omega
    simp only [Fin.val_mk, ho]
    exact ShrincsSignatureSlices.xmss_auth bits layer ⟨j, hj⟩

def forsTree (s : MachineState) (tree : Fin 10) :
    SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core :=
  ⟨ShrincsBytes.unpack (inputNode s (240+224*tree.val) 0),
   Vector.ofFn (fun i : Fin 13 => ShrincsBytes.unpack (inputNode s (256+224*tree.val) i.val))⟩

private theorem fors_ext
    (a b : SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core)
    (hs : a.sk = b.sk) (ha : a.auth = b.auth) : a = b := by
  cases a
  cases b
  cases hs
  cases ha
  rfl

theorem fors_loaded (message : Message) (pk : PublicKey) (bits : Bytes 5776) (tree : Fin 10) :
    forsTree (loaded message pk bits) tree = (ShrincsSignatureSlices.decode bits).fors[tree.val] := by
  apply fors_ext
  · simp only [forsTree]
    conv_lhs => rw [node_at message pk bits _ _ ⟨1+14*tree.val, by have := tree.isLt; omega⟩
      (by simp only [Fin.val_mk]; omega)]
    have ho : 128*(1+14*tree.val) = 8*(16+224*tree.val) := by omega
    simp only [Fin.val_mk, ho]
    exact ShrincsSignatureSlices.fors_secret bits tree
  · apply Vector.ext
    intro j hj
    change j < 13 at hj
    simp only [forsTree, Vector.getElem_ofFn]
    conv_lhs => rw [node_at message pk bits _ _
      ⟨2+14*tree.val+j, by have := tree.isLt; omega⟩
      (by simp only [Fin.val_mk]; omega)]
    have ho : 128*(2+14*tree.val+j) = 8*(32+224*tree.val+16*j) := by omega
    simp only [Fin.val_mk, ho]
    exact ShrincsSignatureSlices.fors_auth bits tree ⟨j, hj⟩

end ShrincsGolfCandidate.ShrincsSignatureMemory
#print axioms ShrincsGolfCandidate.ShrincsSignatureMemory.node
#print axioms ShrincsGolfCandidate.ShrincsSignatureMemory.xmss_loaded
#print axioms ShrincsGolfCandidate.ShrincsSignatureMemory.fors_loaded
