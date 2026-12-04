import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenBase
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000

private theorem jal_step_of_word {image : Image} {s : MachineState} {pc target retPc : Word}
    {w : BitVec 32} {off : BitVec 21}
    (hfetch : fetch image s = decodeInstruction w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : s.pc = pc)
    (hret : pc + 4#64 = retPc)
    (htgt : pc + signExtend21 off = target) :
    Steps image s 1 1 ((s.setReg .x1 retPc).setPC target) := by
  rw [hdec] at hfetch
  have hst := Steps.of_jal_ra hfetch
  rwa [hpc, hret, htgt] at hst

private theorem fetch_at_word {image : Image} {idx : Nat} {w : BitVec 32}
    (hget : image.code[idx]? = some w)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hfit : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    fetch image s = decodeInstruction w := by
  have hca : CodeAt image 0x1000#64 image.code := CodeAt.self image.code hfit
  have hpc' : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact CodeAt.fetch_at hca idx w hget s hpc'

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private def kgBlkPre          : List (BitVec 32) := (keygenCode.drop 0).take 7
private def kgBlkPost         : List (BitVec 32) := (keygenCode.drop 8).take 4

shrincs_block kgSymPre         := symRun {} kgBlkPre         0x1000#64 16
shrincs_block kgSymPost        := symRun {} kgBlkPost        0x1000#64 8

private theorem kgIndepPre         : allPcIndep kgBlkPre = true := rfl
private theorem kgIndepPost        : allPcIndep kgBlkPost = true := rfl

private theorem kgPresPre          : regFilePreserved [.x9, .x18, .x19, .x20, .x21, .x26, .x27] kgSymPre.res.st.regs = true := by decide

private theorem kgMemNilPre        : kgSymPre.res.st.mem = [] := rfl

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl


private theorem initialState_keygen_props (sk : SecretKey) :
    let s0 := initialState submission .keygen sk
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    s0.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    s0.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  have hdata : Riscv.dataBase keygenImage = MEMORY_BYTES := by decide
  have hbytes : ∀ i < 32,
      (initialState submission .keygen sk).getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold initialState inputBuffers
    simp only [submission, bgs4Layout, LAYOUT_SK, List.foldl_cons, List.foldl_nil,
      show keygenImage.data = [] from rfl, MachineState.writeBytesAsWords]
    rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl]
    change ((Riscv.initialMachine.writeBytesAsWords 0#64 (bytes sk)).setReg .x2 _).getByte _ = _
    unfold MachineState.getByte
    rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes Riscv.initialMachine 0#64 sk (by decide) (by decide) i hi
  have hsk0 : (initialState submission .keygen sk).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
    have h1 := getMem_of_getByte (initialState submission .keygen sk) 0#64 sk (by decide) (by decide) hbytes 2 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 16#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show i < 128 by omega]
  have hsk1 : (initialState submission .keygen sk).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
    have h1 := getMem_of_getByte (initialState submission .keygen sk) 0#64 sk (by decide) (by decide) hbytes 3 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 3) : Word) = 24#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
  refine ⟨?_, ?_, hsk0, hsk1⟩
  · unfold initialState inputBuffers
    simp only [submission, bgs4Layout, LAYOUT_SK, List.foldl_cons, List.foldl_nil,
      show keygenImage.data = [] from rfl]
    change ((Riscv.initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ _).pc = 0x1000#64
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  · unfold initialState
    simp only [submission, hdata]
    exact MachineState.getReg_setReg_eq (by decide)

private theorem readBuffer_pk_eq_nodeLo (s : MachineState) (root : Node)
    (h0 : s.getMem 32#64 = nodeLo0 root) (h1 : s.getMem 40#64 = nodeLo1 root) :
    readBuffer s LAYOUT_PK 16 = nodeLo root := by
  have hrb := readBuffer_eq_packWords s 32#64 2 (by decide) (by decide)
  rw [show (32#64 : Word).toNat = LAYOUT_PK from rfl] at hrb
  rw [hrb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast]
  by_cases h64 : i < 64
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 0) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD i) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add,
      h64, decide_true, Bool.true_and, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0] at hb
    rw [hb]; simp [nodeLo0, nodeLo, h64, hi]
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 1) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb',
      show i - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega, show (32#64 + BitVec.ofNat 64 (8 * 1) : Word) = 40#64 by decide, h1] at hb
    rw [hb]; simp [nodeLo1, nodeLo, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi]

theorem bounded (sk : SecretKey) :
    ExecSim
      (fun exec out blks _ =>
        exec.exit = .success ∧
        exec.cycles < 100000000 ∧
        exec.compressions = blks ∧
        out = some (readOutput bgs4Sizes bgs4Layout .keygen exec.state))
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  obtain ⟨hpc0, hsp0, hsk0, hsk1⟩ := initialState_keygen_props sk
  set s0 := initialState submission .keygen sk
  have hsubPre : CodeAt keygenImage 0x1000#64 kgBlkPre :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubPost : CodeAt keygenImage 0x1020#64 kgBlkPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hstPre := symRun_reloc kgSymPre kgIndepPre hsubPre s0 hpc0 trivial
  set s1 := kgSymPre.res.st.toState s0 (kgSymPre.res.pc.eval s0 + (0x1000#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x101c#64 := by simp [s1, kgSymPre.res, E.eval]
  have hregsPre : RegsPreserved [.x9, .x18, .x19, .x20, .x21, .x26, .x27] s0 s1 :=
    SymState.regsPreserved kgPresPre s0 _
  have hmemPre : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemNilPre s0 _
  have hstCall : Steps keygenImage s1 1 1 ((s1.setReg .x1 0x1020#64).setPC KG_PC_ht_build_tree) :=
    jal_step_of_word (w := 0x0d8000ef#32) (off := 0x000d8#21)
      (fetch_at_word (idx := 7) rfl s1 (by simpa using hpc1) (by decide))
      rfl hpc1 (by decide) (by decide)
  set s2 := (s1.setReg .x1 0x1020#64).setPC KG_PC_ht_build_tree
  have hregs_1_2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hhbt := htBuildTree_spec htBuildTreeLayout_keygen (skSeedOf sk) 3 0 (htHeight 3) 0 none none
    (by decide) (by decide) (by decide) (fun _ h => nomatch h) s2 rfl
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)]; unfold MEMORY_BYTES; omega)
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)]; unfold MEMORY_BYTES; omega)
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)])
    (by rw [hregs_1_2 .x9 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x18 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x19 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htHeight])
    (by rw [hregs_1_2 .x20 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, targetLeafWord])
    (by rw [hregs_1_2 .x21 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x26 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htL])
    (by rw [hregs_1_2 .x27 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htW])
    (by change s1.getMem 16#64 = _; rw [hmemPre, hsk0])
    (by change s1.getMem 24#64 = _; rw [hmemPre, hsk1])
    (fun _ h => nomatch h)
  have hpre_hbt := SimRun.steps_then (Steps.of_eq (hstPre.trans hstCall) rfl rfl : Steps keygenImage s0 8 8 s2) hhbt
  have hpost := SimRun.then_steps hpre_hbt
    (f := fun s3 => kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64)))
    (k := 4) (cyc := 4)
    (fun s3 _ _ ⟨_, ⟨hs3_pc, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
      have hs3_pc' : s3.pc = 0x1020#64 := by
        rw [hs3_pc]; change ((s1.setReg .x1 0x1020#64).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hoblPost : kgSymPost.res.obligs s3 := by
        simp [Result.obligs, kgSymPost.res, Oblig.all]
      exact Steps.of_eq (symRun_reloc kgSymPost kgIndepPost hsubPost s3 hs3_pc' hoblPost) rfl rfl)
  have hkg := hpost.map (fun r => some (nodeLo r.1))
  have hideal_eq : (fun r : Node × List Node × List Node => some (nodeLo r.1)) <$>
      treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0 = keygenIdeal sk := by
    unfold keygenIdeal
    rw [map_eq_bind_pure_comp]
    congr 1
  rw [hideal_eq] at hkg
  have hstep_lim : 8 + htBuildTreeMaxSteps (htHeight 3) + 4 + 1 ≤ CYCLE_LIMIT := by
    rw [show htHeight 3 = 8 from rfl]
    simp only [htBuildTreeMaxSteps, subtreeMaxSteps, CYCLE_LIMIT]; omega
  refine hkg.halt (fuel := CYCLE_LIMIT) hstep_lim ?_
  rintro t out c ⟨r, ⟨s3, c1, ⟨cHbt, ⟨_, hs3_14, hs3_15, _, _, _, _, _, hcyHbt⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
  have ht_pc : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).pc = 0x1030#64 := by
    simp [kgSymPost.res, E.eval]
  have hfHalt : fetch keygenImage (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))) =
      some (.base .ECALL) := by
    rw [fetch_at_word (idx := 12) rfl _ (by simpa using ht_pc) (by decide), decode_ecall]
  have ht_t0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getReg .x5 = 1#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_a0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getReg .x10 = 0#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_pk0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getMem 32#64 = nodeLo0 r.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hs3_14]
  have ht_pk1 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getMem 40#64 = nodeLo1 r.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hs3_15]
  refine ⟨hfHalt, ht_t0, ?_, ?_, rfl, ?_⟩
  · dsimp only
    rw [show (0 : Word) = 0#64 from rfl, ht_a0]
    rfl
  · simp only [ExecCost.add]
    have hlim : htBuildTreeMaxCycles (htHeight 3) + 13 < 100000000 := by
      rw [show htHeight 3 = 8 from rfl]
      simp only [htBuildTreeMaxCycles, subtreeMaxCycles, CYCLE_LIMIT]; omega
    omega
  · simp only [readOutput, bgs4Layout, readBuffer_pk_eq_nodeLo _ r.1 ht_pk0 ht_pk1]
    rfl


#print axioms bounded
end ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenBase
