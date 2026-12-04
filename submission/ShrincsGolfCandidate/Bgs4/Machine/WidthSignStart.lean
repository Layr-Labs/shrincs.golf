import ShrincsGolfCandidate.Bgs4.Machine.WidthSignMDig
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestEntry

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof CodebookHelpers
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
private theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → Word}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) : mkQuery b hb w₁ = mkQuery b hb w₂ := by
  unfold mkQuery packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState WidthImages.submission .sign (sk, msg) =
      ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
        (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 SP_INIT := by
  unfold initialState WidthImages.submission inputBuffers
  change (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase WidthImages.signImage)) WidthImages.signImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase WidthImages.signImage)) = _
  have hdb : Riscv.dataBase WidthImages.signImage = MEMORY_BYTES := by decide
  have hdata : WidthImages.signImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]; rfl

private theorem initialState_sign_pc (sk : SecretKey) (msg : Message) :
    (initialState WidthImages.submission .sign (sk, msg)).pc = 0x1000#64 := by
  rw [initialState_sign_eq]
  have hpc : ∀ (s : MachineState) (base : Word) (bs : List (BitVec 8)), (s.writeBytesAsWords base bs).pc = s.pc := by
    intro s base bs
    induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
    | h bs ih =>
      cases bs with
      | nil => unfold MachineState.writeBytesAsWords; rfl
      | cons b bs' =>
        rw [MachineState.writeBytesAsWords]
        exact ih _ (by change (List.drop 7 bs').length < (b :: bs').length; simp) _ _
  change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).pc = _
  rw [hpc, hpc]; rfl

private theorem initialState_sign_sp (sk : SecretKey) (msg : Message) :
    (initialState WidthImages.submission .sign (sk, msg)).getReg .x2 = SP_INIT := by
  rw [initialState_sign_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_sign_sk (sk : SecretKey) (msg : Message) (k : Nat) (hk : k < 4) :
    (initialState WidthImages.submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (8 * k)) =
      sk.extractLsb' (64 * k) 64 := by
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · have h0 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 LAYOUT_SK + BitVec.ofNat 64 (8 * k) := by
      simp [LAYOUT_SK]
    rw [h0]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SK) sk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ sk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

private theorem initialState_sign_skPrf (sk : SecretKey) (msg : Message) :
    (initialState WidthImages.submission .sign (sk, msg)).getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧
    (initialState WidthImages.submission .sign (sk, msg)).getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
  · have h := initialState_sign_sk sk msg 1 (by decide)
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]

private theorem initialState_sign_skSeed (sk : SecretKey) (msg : Message) :
    (initialState WidthImages.submission .sign (sk, msg)).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    (initialState WidthImages.submission .sign (sk, msg)).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 2 (by decide)
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
  · have h := initialState_sign_sk sk msg 3 (by decide)
    rw [show BitVec.ofNat 64 (8 * 3) = 24#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 192 + i = 128 + (64 + i) by omega]

private theorem initialState_sign_msg (sk : SecretKey) (msg : Message) :
    ∀ j < 4, (initialState WidthImages.submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * j)) =
      msg.extractLsb' (64 * j) 64 := by
  intro j hj
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  have haddr : BitVec.ofNat 64 (LAYOUT_MSG + 8 * j) = BitVec.ofNat 64 LAYOUT_MSG + BitVec.ofNat 64 (8 * j) :=
    (bv_ofNat_add LAYOUT_MSG (8 * j)).symm
  rw [haddr]
  refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ j (by omega)
  intro i hi
  exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi

private theorem initialState_sign_zero (sk : SecretKey) (msg : Message) :
    ∀ a : Word, 80 ≤ a.toNat → (initialState WidthImages.submission .sign (sk, msg)).getMem a = 0#64 := by
  intro a ha
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rfl
    · intro k hk heq
      simp only [bytes, List.length_map, List.length_range] at hk
      rw [bv_ofNat_add] at heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SK]; omega)] at h1
      simp [LAYOUT_SK] at h1; omega
  · intro k hk heq
    simp only [bytes, List.length_map, List.length_range] at hk
    rw [bv_ofNat_add] at heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

private def sgBlkPrfPre          : List (BitVec 32) := (signTopCode.drop 2).take 21
private theorem sgIndepPrfPre          : allPcIndep sgBlkPrfPre = true := rfl
private theorem sgPresPrfPre          : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymPrfPre.res.st.regs = true := rfl
private def sgBlkPrfPost         : List (BitVec 32) := (signTopCode.drop 24).take 11
private theorem sgIndepPrfPost         : allPcIndep sgBlkPrfPost = true := rfl
private theorem sgPresPrfPost         : regFilePreserved [.x7, .x8, .x9, .x18, .x28, .x29] sgSymPrfPost.res.st.regs = true := rfl

structure Ready (sk : SecretKey) (msg : Message) (raw : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc=SG_PC_sign_hmsg_loop
  ctr : t.getReg .x8=0#64
  cap : t.getReg .x9=BitVec.ofNat 64 M_FTS
  buf : t.getReg .x18=ADDR_HBUF
  sp : t.getReg .x2=SP_INIT
  tail : HbufHMsgTail (raw.extractLsb' 0 128) msg t
  stored : SigPrefixInv (skSeedOf sk) (raw.extractLsb' 0 128) 0 [] t
  ccap : CCapTableAt t
  ht : HtParamsTableAt t
  dp : BgsDpTableAt t

theorem initial (sk : SecretKey) (msg : Message) :
   ∃ n c s, n≤6702 ∧ c≤6702 ∧
     Steps WidthImages.signImage (initialState WidthImages.submission .sign (sk,msg)) n c s ∧
     s.pc=0x105c#64 ∧ s.getReg .x5=0#64 ∧ hashArgumentsValid s=true ∧
     hashInput s=wirePrfMsg (skPrfOf sk) msg ∧
     ∀ raw : BitVec 256,∃ t,Steps WidthImages.signImage (writeHash s raw) 11 11 t ∧ Ready sk msg raw t := by
  have hsubPrfPre : CodeAt WidthImages.signImage (0x1000#64+BitVec.ofNat 64 (4*2)) sgBlkPrfPre :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubPrfPost : CodeAt WidthImages.signImage (0x1000#64+BitVec.ofNat 64 (4*24)) sgBlkPrfPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  set s0 := initialState WidthImages.submission .sign (sk, msg)
  set skPrf := skPrfOf sk
  set skSeed := skSeedOf sk
  have hs0_pc : s0.pc = 0x1000#64 := initialState_sign_pc sk msg
  have hs0_sp : s0.getReg .x2 = SP_INIT := initialState_sign_sp sk msg
  have hs0_skPrf := initialState_sign_skPrf sk msg
  have hs0_skSeed := initialState_sign_skSeed sk msg
  have hs0_msg := initialState_sign_msg sk msg
  have hs0_zero := initialState_sign_zero sk msg
  -- 1. [0] jal init_tables + initTables_spec
  have hfJalIt : fetch WidthImages.signImage s0 = some (.base (.JAL .x1 0x3d4#21)) := by
    exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x1000#64 [0x3d4000ef#32]) 0 _ rfl s0 (by simpa using hs0_pc)).trans rfl
  have hstJalIt := Steps.of_jal_ra hfJalIt
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x3d4#21)
  have hpc0a : s0a.pc = SG_PC_init_tables := by
    change s0.pc + signExtend21 0x3d4#21 = _; rw [hs0_pc]; decide
  have hs0a_ra : s0a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0_pc]
  have hs0a_mem : ∀ a, s0a.getMem a = s0.getMem a := fun a => by
    dsimp only [s0a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s1, hstIt, hs1_pc, hccap1, hht1, hregsIt, hmemIt⟩ :=
    initTables_spec (image:=WidthImages.signImage) (base:=SG_PC_init_tables) (CodeAt.of_take (by decide) (by decide) (by decide) (by decide)) s0a hpc0a
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hs0a_ra]; decide
  -- 2. [1] jal bgs_build_dp + hBuildDp
  have hfJalDp : fetch WidthImages.signImage s1 = some (.base (.JAL .x1 0x69c#21)) := by
    exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage 0x1004#64 [0x69c000ef#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
  have hstJalDp := Steps.of_jal_ra hfJalDp
  set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x69c#21)
  have hpc1a : s1a.pc = SG_PC_bgs_build_dp := by
    change s1.pc + signExtend21 0x69c#21 = _; rw [hpc1]; decide
  have hs1a_ra : s1a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hs1a_mem : ∀ a, s1a.getMem a = s1.getMem a := fun a => by
    dsimp only [s1a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hstDp, hs2_pc, hdp2, hregsDp, hmemDp⟩ :=
    bgsBuildDp_spec (image:=WidthImages.signImage) (base:=SG_PC_bgs_build_dp) (CodeAt.of_take (by decide) (by decide) (by decide) (by decide)) s1a hpc1a (fun j hj => by unfold MachineState.getByte; rw [hs1a_mem]; exact hccap1 j hj)
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1a_ra]; decide
  have hs2_sp : s2.getReg .x2 = SP_INIT := by
    rw [hregsDp .x2 (by decide)]
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregsIt .x2 (by decide)]
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0_sp]
  have hmem_s0_s2 : MemEqOutside [(0x1320, 0x1328), (0x1400, 0x1500), (0x2c00, 0x2e00)] s0 s2 := fun a ha => by
    rw [hmemDp a (fun r' hr' => by simp only [bgsBuildDpMem,List.mem_singleton] at hr'; subst hr'; exact ha (0x1400, 0x1500) (by simp)),
        hs1a_mem a,
        hmemIt a (fun r' hr' => by
          simp [initTablesMem] at hr'; rcases hr' with rfl | rfl
          · exact ha (0x1320, 0x1328) (by simp)
          · exact ha (0x2c00, 0x2e00) (by simp)),
        hs0a_mem a]
  have hlow_s0_s2 : LowMemEq s0 s2 :=
    fun a ha => hmem_s0_s2 a (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> left <;> omega)
  -- 3. [2..22] sgBlkPrfPre + [23] ecall (wirePrfMsg skPrf msg)
  have hstPrfPre : Steps WidthImages.signImage s2 21 21 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s2 hpc2 trivial
  set s3 := sgSymPrfPre.res.st.toState s2
    (sgSymPrfPre.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 2)) 0x54#64
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
    SymState.regsPreserved sgPresPrfPre s2 _
  have hmem3_out : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [sgSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h1; revert h1; decide)
  have hs3_x5 : s3.getReg .x5 = 0#64 := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x6 : s3.getReg .x6 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval23 : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_x10 hs3_x11 hs3_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq23 : hashInput s3 = wirePrfMsg skPrf msg := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_x10 hs3_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG]
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 0#64 (by decide)]; exact hs0_skPrf.1
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 8#64 (by decide)]; exact hs0_skPrf.2
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 48#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 56#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 64#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 72#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hStepInit : Steps WidthImages.signImage s0 (1 + 179 + 1 + kDp + 21) (1 + 179 + 1 + cDp + 21) s3 :=
    Steps.of_eq ((((hstJalIt.trans hstIt).trans hstJalDp).trans hstDp).trans hstPrfPre) (by omega) (by omega)
  refine ⟨_,_,_,by omega,by omega,hStepInit,hpc3,hs3_x5,hval23,hq23,?_⟩
  intro rAns
  set r := rAns.extractLsb' 0 128
  have hpcH : (writeHash s3 rAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 24) := by
    rw [writeHash_pc, hpc3, BitVec.add_assoc]; rfl
  have hwOut := writeHash_getMem_words s3 rAns
  rw [hs3_x12] at hwOut
  have hr_lo0 : rAns.extractLsb' 0 64 = r.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
  have hr_lo1 : rAns.extractLsb' 64 64 = r.extractLsb' 64 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
  -- 4. [24..34] sgBlkPrfPost (11 steps)
  have hsH_x6 : (writeHash s3 rAns).getReg .x6 = ADDR_HBUF := by rw [writeHash_getReg, hs3_x6]
  have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
    simp only [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hsH_x6]
    decide
  have hstPrfPost : Steps WidthImages.signImage (writeHash s3 rAns) 11 11 _ :=
    symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
  set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
    (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
  have hpc4 : s4.pc = SG_PC_sign_hmsg_loop := by
    simp only [s4, SymState.toState_pc, sgSymPrfPost.res, E.eval]; decide
  have hregs4 : RegsPreserved [.x7, .x8, .x9, .x18, .x28, .x29] (writeHash s3 rAns) s4 :=
    SymState.regsPreserved sgPresPrfPost _ _
  have hmem4_out : MemEqOutside [(0x0050, 0x0060), (0x1008, 0x1018)] (writeHash s3 rAns) s4 := by
    apply SymState.memEqOutside _ _
    intro kv hkv a ha
    have h1 := ha (0x0050, 0x0060) (by simp)
    have h2 := ha (0x1008, 0x1018) (by simp)
    simp only [sgSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsH_x6]; intro heq; rw [heq] at h1 h2; revert h1 h2; decide)
  have hmem_s2_s4 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220)] s2 s4 := fun a ha => by
    have h0 := ha (0x0050, 0x0060) (by simp)
    have h1 := ha (0x1000, 0x1040) (by simp)
    have h2 := ha (0x1200, 0x1220) (by simp)
    rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
        writeHash_getMem_ne s3 rAns a
          (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
          (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
        hmem3_out a (fun r' hr' => by simp at hr'; subst hr'; omega)]
  have htail4 : HbufHMsgTail r msg s4 := by
    have hkeep_hbuf : ∀ (a : Word), 0x1018 ≤ a.toNat → a.toNat < 0x1040 → s4.getMem a = s3.getMem a := fun a ha1 ha2 => by
      rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
          writeHash_getMem_ne s3 rAns a
            (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
        show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
        show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0]
    · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide,
        ↓reduceIte,
        show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1]
    · rw [hkeep_hbuf _ (by decide) (by decide)]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, hlow_s0_s2 48#64 (by decide)]
      simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
    · rw [hkeep_hbuf _ (by decide) (by decide)]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, hlow_s0_s2 56#64 (by decide)]
      simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
    · rw [hkeep_hbuf _ (by decide) (by decide)]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, hlow_s0_s2 64#64 (by decide)]
      simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
    · rw [hkeep_hbuf _ (by decide) (by decide)]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, hlow_s0_s2 72#64 (by decide)]
      simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
    · rw [hkeep_hbuf _ (by decide) (by decide)]
      simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hsig4 : SigPrefixInv skSeed r 0 [] s4 := by
    refine ⟨by decide,
      by rw [hmem_s2_s4 16#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
             hlow_s0_s2 16#64 (by decide)]; exact hs0_skSeed.1,
      by rw [hmem_s2_s4 24#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
             hlow_s0_s2 24#64 (by decide)]; exact hs0_skSeed.2,
      by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
           hsH_x6, LAYOUT_SIG, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
           show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
           show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0],
      by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
           hsH_x6, LAYOUT_SIG, ADDR_HBUF, show BitVec.ofNat 64 (80 + 8) = 88#64 by decide,
           show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
           show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
           show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1],
      fun idx _ hhi => by
        unfold MachineState.getByte
        have hdw : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).toNat =
            (LAYOUT_SIG + OFF_HI + idx / 8) / 8 * 8 := by
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega)]
          omega
        rw [hmem_s2_s4 _ (fun r' hr' => by
              simp at hr'; rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI
              rcases hr' with rfl | rfl | rfl <;> omega),
            hlow_s0_s2 _ (by rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega),
            hs0_zero _ (by rw [hdw]; unfold TOTAL_NODES at hhi; unfold LAYOUT_SIG OFF_HI; omega)]
        simp [extractByte],
      rfl, fun _ h => nomatch h⟩

  have ccap4 : CCapTableAt s4 := by
    intro j hj;unfold MachineState.getByte
    have addr : (alignToDword (ADDR_CCAP+BitVec.ofNat 64 j)).toNat=0x1320 := by
      simp only [alignToDword_toNat,ADDR_CCAP,BitVec.toNat_add,BitVec.toNat_ofNat];omega
    rw [hmem_s2_s4 _ (by intro q hq;simp at hq;rw [addr];rcases hq with rfl|rfl|rfl <;> decide),
      hmemDp _ (by intro q hq;simp only [bgsBuildDpMem,List.mem_singleton] at hq;subst q;rw [addr];decide),hs1a_mem]
    exact hccap1 j hj
  have ht4 : HtParamsTableAt s4 := by
    intro l hl
    have keep (a : Word) (alo : 0x2c00≤a.toNat) : s4.getMem a=s1.getMem a :=
      (hmem_s2_s4 _ (by intro q hq;simp at hq;rcases hq with rfl|rfl|rfl <;> right <;>dsimp <;>omega)).trans
        ((hmemDp _ (by intro q hq;simp only [bgsBuildDpMem,List.mem_singleton] at hq;subst q;right;dsimp;omega)).trans (hs1a_mem _))
    have eq0 : 0x2c00≤(ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)).toNat := by
      simp only [ADDR_HT_PARAMS,BitVec.toNat_ofNat,BitVec.toNat_add];omega
    have eqn (k : Nat) (hk : k≤72) : 0x2c00≤(ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k).toNat := by
      simp only [ADDR_HT_PARAMS,BitVec.toNat_ofNat,BitVec.toNat_add];omega
    dsimp only
    rw [keep _ eq0]
    rw [keep _ (eqn 8 (by decide))]
    rw [keep _ (eqn 16 (by decide))]
    rw [keep _ (eqn 24 (by decide))]
    rw [keep _ (eqn 32 (by decide))]
    rw [keep _ (eqn 40 (by decide))]
    rw [keep _ (eqn 48 (by decide))]
    rw [keep _ (eqn 56 (by decide))]
    rw [keep _ (eqn 64 (by decide))]
    rw [keep _ (eqn 72 (by decide))]
    exact hht1 l hl
  have dp4 : BgsDpTableAt s4 := by
    intro i hi j hj;unfold MachineState.getHalfword
    have small : 0x1400≤(alignToDword (ADDR_DP + BitVec.ofNat 64 (32*i+2*j))).toNat := by
      simp only [alignToDword_toNat,ADDR_DP,BitVec.toNat_add,BitVec.toNat_ofNat];unfold BGS_E at hj;omega
    rw [hmem_s2_s4 _ (by intro q hq;simp at hq;rcases hq with rfl|rfl|rfl <;> right <;> dsimp <;>omega)]
    exact hdp2 i hi j hj
  exact ⟨_,hstPrfPost,⟨hpc4,by simp [s4,sgSymPrfPost.res,RegFile.get,E.eval],
    by simp [s4,sgSymPrfPost.res,RegFile.get,E.eval,M_FTS,FTS_CTR_BITS],
    by simp [s4,sgSymPrfPost.res,RegFile.get,E.eval,ADDR_HBUF],
    (hregs4 .x2 (by decide)).trans ((writeHash_getReg _ _ _).trans ((hregs3 .x2 (by decide)).trans hs2_sp)),
    htail4,hsig4,ccap4,ht4,dp4⟩⟩

#print axioms initial
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignStart
