import ShrincsGolfCandidate.Bgs4.Machine.WidthTailFinish
import ShrincsGolfCandidate.Bgs4.Machine.WidthRouteFlags
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.SignProof
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignLegacy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Images Wire Scheme Codebook TablesAndCtrs SigMem SignProof
open private getMem_eq_of_getByte_eq from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
abbrev image := WidthImages.signImage
def fields (r : BitVec 128) (ctr : Nat) (ns : List Node) (cs : List (BitVec 24)) : ParsedSig :=
  ⟨r,fun k => ns.getD k.val 0,BitVec.ofNat 26 ctr,fun l => cs.getD l.val 0⟩
private def jumpCode := [0x60d000ef#32]
private def okCode := [0x00100293#32,0x00000513#32,0x00c0106f#32]
private def hopCode := [0x00000097#32,0x654080e7#32]
shrincs_block call := symRun {} jumpCode 0x13c4 2
shrincs_block ok := symRun {} okCode 0x13c8 4
shrincs_block hop := symRun {} hopCode 0x23dc 3
private theorem callAt : CodeAt image 0x13c4 jumpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem okAt : CodeAt image 0x13c8 okCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem hopAt : CodeAt image 0x23dc hopCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem packCode : CodeAt image SG_PC_pack_ctrs packCtrsCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem before (skSeed r : BitVec 128) (ctrFts : Nat) (allNodes : List Node) (ctrsHt : List (BitVec 24))
    (fs : List Bool) (s13 : MachineState) (hpc13 : s13.pc=0x13c4#64) (hctrFts_lt : ctrFts<M_FTS)
    (hsig13 : SigPrefixInv skSeed r TOTAL_NODES allNodes s13) (fl : WidthRoute.SignFlags fs s13)
    (hclen : ctrsHt.length=D_LAYERS) (hctrF : s13.getMem ADDR_CTRS=BitVec.ofNat 64 ctrFts)
    (hctrHt : ∀ j (hj : j<D_LAYERS),(ctrsHt[j]'(by omega)).toNat<htMaxCtr j ∧
      s13.getMem (ADDR_CTRS+BitVec.ofNat 64 (8*(j+1)))=BitVec.ofNat 64 (ctrsHt[j]'(by omega)).toNat)
    (flen : fs.length=184) :
    let p := fields r ctrFts allNodes ctrsHt
    ∃ t,Steps image s13 106 106 t ∧ t.pc=0x2a30#64 ∧ t.getReg .x1=0x23e4#64 ∧
      readBuffer t LAYOUT_SIG S_BYTES=encodeSig p ∧ Encodable p ∧ WidthRoute.SignFlags fs t ∧
      WidthTail.CountersAt t p.ctrFts.toNat (p.ctrsHt ⟨0,by decide⟩).toNat (p.ctrsHt ⟨1,by decide⟩).toNat
        (p.ctrsHt ⟨2,by decide⟩).toNat (p.ctrsHt ⟨3,by decide⟩).toNat := by
  let s13a := call.res.toState s13
  have stCall : Steps image s13 1 1 s13a := symRun_sound call callAt s13 hpc13 trivial
  have hpc13a : s13a.pc=SG_PC_pack_ctrs := rfl
  have hs13a_ra : s13a.getReg .x1=0x13c8#64 := rfl
  have hs13a_mem (a : Word) : s13a.getMem a=s13.getMem a := rfl
  have hc0 := hctrHt 0 (by unfold D_LAYERS; decide)
  have hc1 := hctrHt 1 (by unfold D_LAYERS; decide)
  have hc2 := hctrHt 2 (by unfold D_LAYERS; decide)
  have hc3 := hctrHt 3 (by unfold D_LAYERS; decide)
  obtain ⟨s14, hstPc, hs14_pc, hregsPc, hbytesPc, houtPc⟩ :=
    packCtrs_spec packCode ctrFts
      (ctrsHt[0]'(by unfold D_LAYERS at hclen; omega)).toNat
      (ctrsHt[1]'(by unfold D_LAYERS at hclen; omega)).toNat
      (ctrsHt[2]'(by unfold D_LAYERS at hclen; omega)).toNat
      (ctrsHt[3]'(by unfold D_LAYERS at hclen; omega)).toNat
      (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)
      (by simpa [htMaxCtr, htCtrBits] using hc0.1)
      (by simpa [htMaxCtr, htCtrBits] using hc1.1)
      (by simpa [htMaxCtr, htCtrBits] using hc2.1)
      (by simpa [htMaxCtr, htCtrBits] using hc3.1)
      s13a hpc13a
      (by rw [hs13a_mem]; exact hctrF)
      (by rw [hs13a_mem]; exact hc0.2)
      (by rw [hs13a_mem]; exact hc1.2)
      (by rw [hs13a_mem]; exact hc2.2)
      (by rw [hs13a_mem]; exact hc3.2)
  have hpc14 : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by rw [hs14_pc, hs13a_ra]; decide
  let so := ok.res.toState s14
  have stOk : Steps image s14 3 3 so := symRun_sound ok okAt s14 hpc14 trivial
  let s15 := hop.res.toState so
  have stHop : Steps image so 2 2 s15 := symRun_sound hop hopAt so (by rfl) trivial
  have hmem15 (a : Word) : s15.getMem a=s14.getMem a := rfl
  have hbyte15 (a : Word) : s15.getByte a=s14.getByte a := rfl
  let p := fields r ctrFts allNodes ctrsHt
  have hp_enc : Scheme.Encodable p := by
    intro j
    have hjlt : j.val < D_LAYERS := j.isLt
    have hget : p.ctrsHt j = ctrsHt[j.val]'(by omega) := by
      dsimp only [p,fields]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hget]; exact (hctrHt j.val hjlt).1
  have hkeep_lt_ctr : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_CTR →
      s15.getMem (BitVec.ofNat 64 addr) = s13.getMem (BitVec.ofNat 64 addr) := fun addr hal hle => by
    rw [hmem15]
    have hlt64 : addr + 8 < 2 ^ 64 := by unfold LAYOUT_SIG OFF_CTR at hle; omega
    have h14 := getMem_eq_of_getByte_eq (s := s13a) (t := s14) (a := BitVec.ofNat 64 addr)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (fun j hj => houtPc _ (Or.inl (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)))
    rw [h14, hs13a_mem]
  have hrb : readBuffer s15 LAYOUT_SIG S_BYTES = encodeSig p := by
    apply readBuffer_eq_encodeSig_packed s15 p hp_enc
    · exact (hkeep_lt_ctr LAYOUT_SIG (by decide) (by decide)).trans hsig13.hr0
    · exact (hkeep_lt_ctr (LAYOUT_SIG + 8) (by decide) (by decide)).trans hsig13.hr1
    · intro k
      have hklt : k.val < allNodes.length := by rw [hsig13.hlen]; exact k.isLt
      have hget : p.nodes k = allNodes[k.val]'hklt := by
        dsimp only [p,fields]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
      rw [hget]
      have hnd := hsig13.hnodes k.val hklt
      refine ⟨(hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val)
                (by unfold LAYOUT_SIG OFF_NODES; omega)
                (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.1,
              (hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)
                (by unfold LAYOUT_SIG OFF_NODES; omega)
                (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.2.1,
              ?_⟩
      rw [hbyte15, houtPc _ (Or.inl (by
            have hk := k.isLt; unfold TOTAL_NODES at hk
            rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI; omega)]
            unfold LAYOUT_SIG OFF_HI OFF_CTR; omega))]
      unfold MachineState.getByte; rw [hs13a_mem]; exact hnd.2.2
    · intro j hj
      rw [hbyte15, hbytesPc j hj]
      have hgetD : ∀ (i : Nat) (hi : i < D_LAYERS),
          (p.ctrsHt ⟨i, hi⟩).toNat = (ctrsHt[i]'(by omega)).toNat := fun i hi => by
        dsimp only [p,fields]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hfts_toNat : p.ctrFts.toNat = ctrFts := by
        dsimp only [p,fields]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)]
      rw [hfts_toNat, hgetD 0 (by decide), hgetD 1 (by decide), hgetD 2 (by decide), hgetD 3 (by decide)]
      rfl
  have outsideWord (a : Nat) (ha : a%8=0) (lo : 3078≤a) (hi : a+8<2^64) :
      s15.getMem (BitVec.ofNat 64 a)=s13.getMem (BitVec.ofNat 64 a) := by
    rw [hmem15,←hs13a_mem]
    apply getMem_eq_of_getByte_eq (s:=s13a) (t:=s14)
    · rw [bv_ofNat_toNat_of_lt (by omega)];exact ha
    · rw [bv_ofNat_toNat_of_lt (by omega)];omega
    · intro j hj
      apply houtPc _ (Or.inr ?_)
      rw [bv_ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      change 3078≤a+j;omega
  refine ⟨s15,((stCall.trans hstPc).trans stOk).trans stHop,rfl,rfl,hrb,hp_enc,?_,?_⟩
  · intro j hj
    rw [hbyte15,houtPc _ (Or.inr ?_)]
    · exact fl j hj
    · have v : j<184 := hj.trans_eq flen
      unfold WidthSignEmit.addr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      change 3078≤131101+j;omega
  · have cv (i : Fin D_LAYERS) : p.ctrsHt i=ctrsHt[i.val]'(by have := i.isLt;omega) := by
      simp [p,fields,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by have := i.isLt;omega : i.val<ctrsHt.length)]
    constructor
    · have same : p.ctrFts.toNat=ctrFts := Nat.mod_eq_of_lt hctrFts_lt
      exact ((outsideWord 4944 (by decide) (by decide) (by decide)).trans hctrF).trans (congrArg WidthTail.limb same.symm)
    all_goals rw [cv];first
      | exact (outsideWord 4952 (by decide) (by decide) (by decide)).trans hc0.2
      | exact (outsideWord 4960 (by decide) (by decide) (by decide)).trans hc1.2
      | exact (outsideWord 4968 (by decide) (by decide) (by decide)).trans hc2.2
      | exact (outsideWord 4976 (by decide) (by decide) (by decide)).trans hc3.2
#print axioms before
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignLegacy
