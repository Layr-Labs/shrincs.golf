import ShrincsGolfCandidate.ShrincsKeygenCompressFrame
import ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints

/-! The compression payload is the ordered list of the thirty-five stored WOTS nodes. -/
namespace ShrincsGolfCandidate.ShrincsKeygenCompressPayload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenCompressFrame (payload)
open ShrincsKeygenWotsEndpoints (node)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem unpack_append {n m : Nat} (a : Bytes n) (b : Bytes m) :
    ShrincsBytes.unpack ((b ++ a).cast (by omega : 8*m+8*n = 8*(n+m))) =
      ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
  have h := congrArg ShrincsBytes.unpack
    (ShrincsInputEncoding.pack_append (ShrincsBytes.unpack a) (ShrincsBytes.unpack b))
  simp only [ShrincsBytes.pack_unpack, ShrincsBytes.unpack_pack] at h
  exact h.symm

theorem payload_nodes (s : MachineState) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node s i)).flatMap Vector.toList =
      (ShrincsBytes.unpack (payload s)).toList := by
  have split2 (a : Bytes 8) (b : Bytes 8) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split3 (a : Bytes 8) (b : Bytes 16) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split4 (a : Bytes 8) (b : Bytes 24) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split5 (a : Bytes 8) (b : Bytes 32) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split6 (a : Bytes 8) (b : Bytes 40) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split7 (a : Bytes 8) (b : Bytes 48) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split8 (a : Bytes 8) (b : Bytes 56) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split9 (a : Bytes 8) (b : Bytes 64) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split10 (a : Bytes 8) (b : Bytes 72) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split11 (a : Bytes 8) (b : Bytes 80) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split12 (a : Bytes 8) (b : Bytes 88) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split13 (a : Bytes 8) (b : Bytes 96) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split14 (a : Bytes 8) (b : Bytes 104) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split15 (a : Bytes 8) (b : Bytes 112) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split16 (a : Bytes 8) (b : Bytes 120) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split17 (a : Bytes 8) (b : Bytes 128) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split18 (a : Bytes 8) (b : Bytes 136) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split19 (a : Bytes 8) (b : Bytes 144) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split20 (a : Bytes 8) (b : Bytes 152) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split21 (a : Bytes 8) (b : Bytes 160) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split22 (a : Bytes 8) (b : Bytes 168) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split23 (a : Bytes 8) (b : Bytes 176) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split24 (a : Bytes 8) (b : Bytes 184) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split25 (a : Bytes 8) (b : Bytes 192) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split26 (a : Bytes 8) (b : Bytes 200) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split27 (a : Bytes 8) (b : Bytes 208) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split28 (a : Bytes 8) (b : Bytes 216) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split29 (a : Bytes 8) (b : Bytes 224) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split30 (a : Bytes 8) (b : Bytes 232) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split31 (a : Bytes 8) (b : Bytes 240) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split32 (a : Bytes 8) (b : Bytes 248) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split33 (a : Bytes 8) (b : Bytes 256) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split34 (a : Bytes 8) (b : Bytes 264) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split35 (a : Bytes 8) (b : Bytes 272) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split36 (a : Bytes 8) (b : Bytes 280) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split37 (a : Bytes 8) (b : Bytes 288) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split38 (a : Bytes 8) (b : Bytes 296) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split39 (a : Bytes 8) (b : Bytes 304) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split40 (a : Bytes 8) (b : Bytes 312) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split41 (a : Bytes 8) (b : Bytes 320) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split42 (a : Bytes 8) (b : Bytes 328) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split43 (a : Bytes 8) (b : Bytes 336) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split44 (a : Bytes 8) (b : Bytes 344) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split45 (a : Bytes 8) (b : Bytes 352) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split46 (a : Bytes 8) (b : Bytes 360) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split47 (a : Bytes 8) (b : Bytes 368) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split48 (a : Bytes 8) (b : Bytes 376) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split49 (a : Bytes 8) (b : Bytes 384) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split50 (a : Bytes 8) (b : Bytes 392) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split51 (a : Bytes 8) (b : Bytes 400) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split52 (a : Bytes 8) (b : Bytes 408) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split53 (a : Bytes 8) (b : Bytes 416) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split54 (a : Bytes 8) (b : Bytes 424) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split55 (a : Bytes 8) (b : Bytes 432) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split56 (a : Bytes 8) (b : Bytes 440) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split57 (a : Bytes 8) (b : Bytes 448) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split58 (a : Bytes 8) (b : Bytes 456) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split59 (a : Bytes 8) (b : Bytes 464) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split60 (a : Bytes 8) (b : Bytes 472) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split61 (a : Bytes 8) (b : Bytes 480) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split62 (a : Bytes 8) (b : Bytes 488) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split63 (a : Bytes 8) (b : Bytes 496) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split64 (a : Bytes 8) (b : Bytes 504) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split65 (a : Bytes 8) (b : Bytes 512) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split66 (a : Bytes 8) (b : Bytes 520) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split67 (a : Bytes 8) (b : Bytes 528) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split68 (a : Bytes 8) (b : Bytes 536) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split69 (a : Bytes 8) (b : Bytes 544) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  have split70 (a : Bytes 8) (b : Bytes 552) :
      ShrincsBytes.unpack (b ++ a) = ShrincsBytes.unpack a ++ ShrincsBytes.unpack b := by
    simpa only [BitVec.cast_eq] using unpack_append a b
  unfold payload
  rw [split70, split69, split68, split67, split66, split65, split64, split63, split62, split61, split60, split59, split58, split57, split56, split55, split54, split53, split52, split51, split50, split49, split48, split47, split46, split45, split44, split43, split42, split41, split40, split39, split38, split37, split36, split35, split34, split33, split32, split31, split30, split29, split28, split27, split26, split25, split24, split23, split22, split21, split20, split19, split18, split17, split16, split15, split14, split13, split12, split11, split10, split9, split8, split7, split6, split5, split4, split3, split2]
  simp only [Vector.toList_append, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, node]
  simp only [split2, Vector.toList_append, List.append_assoc]
  norm_num

private theorem ofFn_get {α : Type} {n : Nat} (v : Vector α n) :
    List.ofFn (fun i : Fin n => v.get i) = v.toList := by
  have h : Vector.ofFn (fun i : Fin n => v.get i) = v := Vector.ofFn_getElem
  exact Vector.toList_ofFn.symm.trans (congrArg Vector.toList h)

theorem reference_nodes (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) :
    (List.ofFn fun i : Fin 35 => ShrincsBytes.unpack (node (ShrincsKeygenLeafExecution.chains hash s) i)) =
      (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash)
        (ShrincsKeygenWotsEndpoints.seed s) ShrincsMachine.publicSeed
        (ShrincsKeygenEncoding.address 0 leaf 0 0)).toList :=
  (congrArg List.ofFn (funext (ShrincsKeygenWotsEndpoints.reference_endpoints hash s leaf hl))).trans
    (ofFn_get _)

theorem reference_payload (hash : Hash) (s : MachineState) (leaf : BitVec 9)
    (hl : s.getReg .x11 = leaf.setWidth 64) :
    (SLHDSA.wotsPkGenTops (ShrincsWotsSecurity.rawPrimitives hash)
      (ShrincsKeygenWotsEndpoints.seed s) ShrincsMachine.publicSeed
      (ShrincsKeygenEncoding.address 0 leaf 0 0)).toList.flatMap Vector.toList =
        (ShrincsBytes.unpack (payload (ShrincsKeygenLeafExecution.chains hash s))).toList :=
  (congrArg (fun ns : List ShrincsSha2.Node => ns.flatMap Vector.toList)
    (reference_nodes hash s leaf hl)).symm.trans (payload_nodes _)

end ShrincsGolfCandidate.ShrincsKeygenCompressPayload
#print axioms ShrincsGolfCandidate.ShrincsKeygenCompressPayload.payload_nodes

#print axioms ShrincsGolfCandidate.ShrincsKeygenCompressPayload.reference_payload
