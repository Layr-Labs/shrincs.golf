import ShrincsGolfCandidate.ShrincsCompact
import ShrincsGolfCandidate.ShrincsDigestPosition

/-! Every semantic signature field is the corresponding fixed-width slice
of the submitted bit vector. The statements hold for every input bit pattern. -/
namespace ShrincsGolfCandidate.ShrincsSignatureSlices
open ShrincsGolf
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem unpack_extract {n width : Nat} (value : Bytes n) (offset : Nat)
    (hfit : offset+width ≤ n) :
    (ShrincsBytes.unpack (n := width) (value.extractLsb' (8*offset) (8*width))).toList =
      ((ShrincsBytes.unpack value).toList.drop offset).take width := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]
    omega
  · intro i hi hi'
    simp only [Vector.length_toList] at hi
    simp only [List.getElem_take, List.getElem_drop, Vector.getElem_toList,
      ShrincsBytes.unpack, Vector.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    rw [ShrincsDigestPosition.extract_extract value (by omega : 8*i+8 ≤ 8*width)]
    congr 1
    omega

abbrev decode := ShrincsCompact.signatureWire.symm

theorem encoded (bits : ShrincsCompact.Signature) :
    SLHDSA.encodeSignature ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits) =
      (ShrincsBytes.unpack bits).toList := by
  change ((SLHDSA.signatureCodec ShrincsSha2.validated ShrincsSha2.atomicCodec).equiv
    ((SLHDSA.signatureCodec ShrincsSha2.validated ShrincsSha2.atomicCodec).equiv.symm
      (ShrincsBytes.unpack bits))).toList = _
  rw [Equiv.apply_symm_apply]

theorem node_of_slice (bits : ShrincsCompact.Signature) (offset : Nat)
    (node : ShrincsSha2.Node) (hfit : offset+16 ≤ 5776)
    (hs : ((ShrincsBytes.unpack bits).toList.drop offset).take 16 = node.toList) :
    ShrincsBytes.unpack (bits.extractLsb' (8*offset) 128) = node := by
  apply Vector.toList_inj.mp
  rw [unpack_extract bits offset hfit, hs]

theorem randomness (bits : ShrincsCompact.Signature) :
    ShrincsBytes.unpack (bits.extractLsb' 0 128) = (decode bits).randomness := by
  apply node_of_slice bits 0 _ (by decide)
  have h := SLHDSA.encodeSignature_randomness_slice
    ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits)
  rw [encoded] at h
  exact h

theorem fors_secret (bits : ShrincsCompact.Signature) (tree : Fin 10) :
    ShrincsBytes.unpack (bits.extractLsb' (8*(16+224*tree.val)) 128) =
      (decode bits).fors[tree.val].sk := by
  apply node_of_slice bits _ _ (by have := tree.isLt; omega)
  have h := SLHDSA.encodeSignature_forsSecret_slice
    ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits) tree
  rw [encoded] at h
  change ((ShrincsBytes.unpack bits).toList.drop (16+tree.val*224)).take 16 = _ at h
  have ho : 16+tree.val*224 = 16+224*tree.val := by omega
  rw [ho] at h
  exact h

theorem fors_auth (bits : ShrincsCompact.Signature) (tree : Fin 10) (node : Fin 13) :
    ShrincsBytes.unpack (bits.extractLsb' (8*(32+224*tree.val+16*node.val)) 128) =
      (decode bits).fors[tree.val].auth[node.val] := by
  apply node_of_slice bits _ _ (by have := tree.isLt; have := node.isLt; omega)
  have h := SLHDSA.encodeSignature_forsAuth_slice
    ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits) tree node
  rw [encoded] at h
  change ((ShrincsBytes.unpack bits).toList.drop (16+tree.val*224+(1+node.val)*16)).take 16 = _ at h
  have ho : 16+tree.val*224+(1+node.val)*16 = 32+224*tree.val+16*node.val := by omega
  rw [ho] at h
  exact h

theorem wots (bits : ShrincsCompact.Signature) (layer : Fin 5) (chain : Fin 35) :
    ShrincsBytes.unpack (bits.extractLsb' (8*(2256+704*layer.val+16*chain.val)) 128) =
      (decode bits).hypertree[layer.val].wots[chain.val] := by
  apply node_of_slice bits _ _ (by have := layer.isLt; have := chain.isLt; omega)
  have h := SLHDSA.encodeSignature_wots_slice
    ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits) layer chain
  rw [encoded] at h
  change ((ShrincsBytes.unpack bits).toList.drop (2256+layer.val*704+chain.val*16)).take 16 = _ at h
  have ho : 2256+layer.val*704+chain.val*16 = 2256+704*layer.val+16*chain.val := by omega
  rw [ho] at h
  exact h

theorem xmss_auth (bits : ShrincsCompact.Signature) (layer : Fin 5) (node : Fin 9) :
    ShrincsBytes.unpack (bits.extractLsb' (8*(2816+704*layer.val+16*node.val)) 128) =
      (decode bits).hypertree[layer.val].auth[node.val] := by
  apply node_of_slice bits _ _ (by have := layer.isLt; have := node.isLt; omega)
  have h := SLHDSA.encodeSignature_xmssAuth_slice
    ShrincsSha2.validated ShrincsSha2.atomicCodec (decode bits) layer node
  rw [encoded] at h
  change ((ShrincsBytes.unpack bits).toList.drop (2256+layer.val*704+(35+node.val)*16)).take 16 = _ at h
  have ho : 2256+layer.val*704+(35+node.val)*16 = 2816+704*layer.val+16*node.val := by omega
  rw [ho] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignatureSlices
#print axioms ShrincsGolfCandidate.ShrincsSignatureSlices.randomness
#print axioms ShrincsGolfCandidate.ShrincsSignatureSlices.fors_secret
#print axioms ShrincsGolfCandidate.ShrincsSignatureSlices.fors_auth
#print axioms ShrincsGolfCandidate.ShrincsSignatureSlices.wots
#print axioms ShrincsGolfCandidate.ShrincsSignatureSlices.xmss_auth
