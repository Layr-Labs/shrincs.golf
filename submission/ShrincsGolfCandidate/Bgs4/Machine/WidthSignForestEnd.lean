import ShrincsGolfCandidate.Bgs4.Machine.WidthMerkleLevel
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestContract
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestPrefix
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open private SigPrefixInv.of_lowMemEq uPairMem aligned_preserves_getByte sgBlkUInit sgIndepUInit sgPresUInit sgMemNilUInit sgBlkHtInit sgIndepHtInit sgPresHtInit sgMemNilHtInit htParams_of_aligned ctrTable_of_aligned from ShrincsGolfCandidate.Bgs4.Machine.SignProof
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
variable [g : WidthLift.Gate WidthHooks.signMirror 0x1264#64]
include g
theorem finish (skSeed r : BitVec 128) (ctr : Nat) (gd : GoodDigest)
    (layer0Roots layerSigNodes : List Node) (s9 : MachineState)
    (hs9_pc : s9.pc=0x1000#64+BitVec.ofNat 64 (4*109))
    (hs9_18 : s9.getReg .x18=ADDR_RNEXT) (hs9_22 : s9.getReg .x22=BitVec.ofNat 64 gd.uIdx.val)
    (hlayLen : layer0Roots.length=BGS_T) (hlayBuf : RootBufAt ADDR_RNEXT layer0Roots s9)
    (hlaySig : SigPrefixInv skSeed r BGS_OTREE_SIG_BASE layerSigNodes s9)
    (flag9 : WidthRoute.SignFlags (WidthFlags.forest gd) s9)
    (hs9_pos : s9.getReg .x4=BitVec.ofNat 64 gd.pos.toNat) (hs9_sp : s9.getReg .x2=SP_INIT)
    (ht9 : HtParamsTableAt s9) (counter9 : CtrTableInv ctr 0 [] s9) :
    WidthLift.Run WidthImages.signImage s9 (do
      let (forestRoot,uAuth) ← bgsMerkleReduceM gd.pos.toNat BGS_U 0 gd.uIdx.val layer0Roots []
      pure (forestRoot,layerSigNodes++uAuth)) 10000
      (fun t x c => WidthSignForestContract.End skSeed r ctr gd t x ∧ c.cycles≤20000) := by
  have hsubUInit : CodeAt WidthImages.signImage (0x1000#64+BitVec.ofNat 64 (4*109)) sgBlkUInit :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubHtInit : CodeAt WidthImages.signImage (0x1000#64+BitVec.ofNat 64 (4*171)) sgBlkHtInit :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hstUInit : Steps WidthImages.signImage s9 3 3 _ :=
    symRun_reloc sgSymUInit sgIndepUInit hsubUInit s9 hs9_pc trivial
  set s10 := sgSymUInit.res.st.toState s9
    (sgSymUInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
  have hpc10 : s10.pc = SG_PC_sign_u_level := by
    simp only [s10, SymState.toState_pc, sgSymUInit.res, E.eval]; decide
  have hregsUInit : RegsPreserved [.x8, .x9, .x19] s9 s10 := SymState.regsPreserved sgPresUInit s9 _
  have hmemUInit : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemNilUInit s9 _
  have hULvl := WidthMerkleLevel.run skSeed r gd.pos.toNat gd.pos.isLt
    BGS_U 0 gd.uIdx.val layer0Roots [] layerSigNodes s10
    (by unfold BGS_U; decide) (by unfold BGS_U; decide)
    (by simpa [BGS_U, BGS_T] using hlayLen)
    (by simpa [BGS_U, BGS_O] using gd.uIdx.isLt)
    rfl (by simpa using hlaySig.hlen) hpc10
    (by rw [hregsUInit .x4 (by decide), hs9_pos])
    (by simp [s10, sgSymUInit.res, RegFile.get, E.eval])
    (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, BGS_U])
    (by rw [hregsUInit .x18 (by decide), hs9_18])
    (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, hs9_22])
    ⟨hlayBuf.1, fun i hi => by rw [hmemUInit, hmemUInit, hmemUInit]; exact hlayBuf.2 i hi⟩
    (by simpa using SigPrefixInv.of_lowMemEq hlaySig (fun a _ => hmemUInit a))
  have hRunULvl := WidthLift.Run.steps_then hstUInit hULvl
  refine (WidthLift.Run.bind hRunULvl (m₂:=4) (P₂:=fun _ _ _ t x d => WidthSignForestContract.End skSeed r ctr gd t x ∧ d.cycles=4) (fun s11 uRes c4 post _ => ?_)).conseq (by decide) ?_
  · obtain ⟨_,⟨hs11_pc,hs11_f0,hs11_f1,hs11_f2,huSig,_,_,hregsU,hmaU,_,_⟩,_,_⟩ := post
    rcases uRes with ⟨forestRoot,uAuth⟩
    dsimp only
    have hs11_x18 : s11.getReg .x18 = ADDR_RNEXT := by
      rw [hregsU .x18 (by decide), hregsUInit .x18 (by decide), hs9_18]
    have hoblHtInit : sgSymHtInit.res.obligs s11 := by
      simp only [Result.obligs, sgSymHtInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hs11_x18, BitVec.add_zero]
      decide
    have hstHtInit : Steps WidthImages.signImage s11 4 4 _ :=
      symRun_reloc sgSymHtInit sgIndepHtInit hsubHtInit s11 hs11_pc hoblHtInit
    set s12 := sgSymHtInit.res.st.toState s11
      (sgSymHtInit.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 171) - 0x1000#64))
    have hpc12 : s12.pc = SG_PC_sign_ht_loop := by
      simp only [s12, SymState.toState_pc, sgSymHtInit.res, E.eval]; decide
    have hregsHtInit : RegsPreserved [.x3, .x23, .x24, .x25] s11 s12 :=
      SymState.regsPreserved sgPresHtInit s11 _
    have hmemHtInit : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilHtInit s11 _
    have keep (a : Word) (ha : a.toNat%8=0) (lim : a.toNat+8<2^64)
        (out : ∀ q∈((0x50,0xc00)::uPairMem),a.toNat<q.1 ∨ q.2≤a.toNat) : s12.getMem a=s9.getMem a :=
      (hmemHtInit a).trans ((hmaU a ha lim out).trans (hmemUInit a))
    have ht12 : HtParamsTableAt s12 := htParams_of_aligned ht9 keep (by
      intro q hq;simp only [uPairMem,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> decide)
    have counter12 : CtrTableInv ctr 0 [] s12 := ctrTable_of_aligned (by decide) counter9 keep (by
      intro q hq;simp only [uPairMem,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> decide)
    have flag12 : WidthRoute.SignFlags (WidthFlags.forest gd) s12 := by
      intro j hj
      have cap := WidthFlags.forest_len gd
      have addr : (WidthSignEmit.addr j).toNat=0x2001d+j := by
        simp only [WidthSignEmit.addr,BitVec.toNat_ofNat];omega
      have fs : MemAlignedEqOutside ((0x50,0xc00)::uPairMem) s9 s12 := keep
      rw [aligned_preserves_getByte fs (by intro q hq;simp only [uPairMem,List.mem_cons,List.not_mem_nil,or_false] at hq;rcases hq with rfl|rfl|rfl|rfl <;> decide) _ (by rw [addr];omega) (by intro q hq;simp only [uPairMem,List.mem_cons,List.not_mem_nil,or_false] at hq;rw [addr];rcases hq with rfl|rfl|rfl|rfl <;> right <;> dsimp <;> omega)]
      exact flag9 j hj
    refine (WidthLift.Run.of_steps_val (forestRoot,layerSigNodes++uAuth) hstHtInit).conseq le_rfl ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    refine ⟨⟨hpc12,by rw [hregsHtInit .x2 (by decide),hregsU .x2 (by decide),hregsUInit .x2 (by decide),hs9_sp],
      by simp [s12,sgSymHtInit.res,RegFile.get,E.eval],
      by rw [hregsHtInit .x4 (by decide),hregsU .x4 (by decide),hregsUInit .x4 (by decide),hs9_pos],
      by simp [s12,sgSymHtInit.res,RegFile.get,E.eval,hs11_x18,hs11_f0],
      by simp [s12,sgSymHtInit.res,RegFile.get,E.eval,BinOp.eval,hs11_x18,hs11_f1],
      by simp [s12,sgSymHtInit.res,RegFile.get,E.eval,BinOp.eval,hs11_x18,hs11_f2],ht12,?_,counter12,flag12⟩,rfl⟩
    simpa [htSigBase,FTS_NODES] using SigPrefixInv.of_lowMemEq huSig (fun a _ => hmemHtInit a)
  · rintro t x c ⟨_,_,_,_,⟨d,⟨_,_,_,_,_,_,_,_,_,_,hd⟩,_,rfl⟩,_,⟨hx,hc⟩,_,rfl⟩ _
    exact ⟨hx,by simp only [WidthLift.plain,ExecCost.add] at *;change d.cycles≤300*6+175*64 at hd;omega⟩
#print axioms finish
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEnd
