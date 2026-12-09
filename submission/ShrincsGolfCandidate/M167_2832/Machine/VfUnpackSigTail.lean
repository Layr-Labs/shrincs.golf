import ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigLoops

/-!
# `CODE_VF_us_small_body[47..115]`: 125th chain digit + 9 Merkle groups (`VfUnpackSigTail.lean`)

After `us_chain_loop` (`CODE_VF_us_small_body[26..46]`), 7 limbs remain and `s2 = ADDR_SMALL_DIGS + 8 * 143`:
1. `[47..51]`: extract the 125th chain digit (`135`, `nl = 7`) into digit `143`.
2. `[52..105]`: 9 calls to `us2_unpack_homog` (`[107..115]`) covering the 37 Merkle digits `144..180`:
   `[(45,4,7), (68,4,7), (45,5,6), (68,4,5), (45,5,5), (68,4,4), (45,4,3), (68,4,2), (68,3,1)]`.
3. `[106]`: jump back to `CODE_unpack_sig[105]` (`0x1e70`, zero-remainder check).

`us_tail_spec` proves the whole stage in `765` steps / `1,269` cycles, leaving `LimbsInMem t 2 (v0 / smallRadList.prod)`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfDivmodLimbsProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

private def utChLastPre  : List (BitVec 32) := sliceCode CODE_VF_us_small_body 47 2
private def utChLastPost : List (BitVec 32) := sliceCode CODE_VF_us_small_body 50 2
private def utGrp0Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 52 5
private def utGrp1Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 58 5
private def utGrp2Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 64 5
private def utGrp3Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 70 5
private def utGrp4Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 76 5
private def utGrp5Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 82 5
private def utGrp6Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 88 5
private def utGrp7Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 94 5
private def utGrp8Pre    : List (BitVec 32) := sliceCode CODE_VF_us_small_body 100 5
private def utHomogSave  : List (BitVec 32) := sliceCode CODE_VF_us_small_body 107 1
private def utHomogLoop  : List (BitVec 32) := sliceCode CODE_VF_us_small_body 109 6

shrincs_block utSymChLastPre  := symRun {} utChLastPre  0x1000#64 4
shrincs_block utSymChLastPost := symRun {} utChLastPost 0x1000#64 4
shrincs_block utSymGrp0Pre    := symRun {} utGrp0Pre    0x1000#64 8
shrincs_block utSymGrp1Pre    := symRun {} utGrp1Pre    0x1000#64 8
shrincs_block utSymGrp2Pre    := symRun {} utGrp2Pre    0x1000#64 8
shrincs_block utSymGrp3Pre    := symRun {} utGrp3Pre    0x1000#64 8
shrincs_block utSymGrp4Pre    := symRun {} utGrp4Pre    0x1000#64 8
shrincs_block utSymGrp5Pre    := symRun {} utGrp5Pre    0x1000#64 8
shrincs_block utSymGrp6Pre    := symRun {} utGrp6Pre    0x1000#64 8
shrincs_block utSymGrp7Pre    := symRun {} utGrp7Pre    0x1000#64 8
shrincs_block utSymGrp8Pre    := symRun {} utGrp8Pre    0x1000#64 8
shrincs_block utSymHomogSave  := symRun {} utHomogSave  0x1000#64 3
shrincs_block utSymHomogLoop  := symRun {} utHomogLoop  0x1000#64 10

private theorem utIndepChLastPre  : allPcIndep utChLastPre  = true := rfl
private theorem utIndepChLastPost : allPcIndep utChLastPost = true := rfl
private theorem utIndepGrp0Pre    : allPcIndep utGrp0Pre    = true := rfl
private theorem utIndepGrp1Pre    : allPcIndep utGrp1Pre    = true := rfl
private theorem utIndepGrp2Pre    : allPcIndep utGrp2Pre    = true := rfl
private theorem utIndepGrp3Pre    : allPcIndep utGrp3Pre    = true := rfl
private theorem utIndepGrp4Pre    : allPcIndep utGrp4Pre    = true := rfl
private theorem utIndepGrp5Pre    : allPcIndep utGrp5Pre    = true := rfl
private theorem utIndepGrp6Pre    : allPcIndep utGrp6Pre    = true := rfl
private theorem utIndepGrp7Pre    : allPcIndep utGrp7Pre    = true := rfl
private theorem utIndepGrp8Pre    : allPcIndep utGrp8Pre    = true := rfl
private theorem utIndepHomogSave  : allPcIndep utHomogSave  = true := rfl
private theorem utIndepHomogLoop  : allPcIndep utHomogLoop  = true := rfl

private theorem utMemChLastPre : utSymChLastPre.res.st.mem = [] := rfl
private theorem utMemGrp0Pre   : utSymGrp0Pre.res.st.mem   = [] := rfl
private theorem utMemGrp1Pre   : utSymGrp1Pre.res.st.mem   = [] := rfl
private theorem utMemGrp2Pre   : utSymGrp2Pre.res.st.mem   = [] := rfl
private theorem utMemGrp3Pre   : utSymGrp3Pre.res.st.mem   = [] := rfl
private theorem utMemGrp4Pre   : utSymGrp4Pre.res.st.mem   = [] := rfl
private theorem utMemGrp5Pre   : utSymGrp5Pre.res.st.mem   = [] := rfl
private theorem utMemGrp6Pre   : utSymGrp6Pre.res.st.mem   = [] := rfl
private theorem utMemGrp7Pre   : utSymGrp7Pre.res.st.mem   = [] := rfl
private theorem utMemGrp8Pre   : utSymGrp8Pre.res.st.mem   = [] := rfl
private theorem utMemHomogSave : utSymHomogSave.res.st.mem = [] := rfl

private theorem sb_jal_49  : CODE_VF_us_small_body[49]?  = some 0xb79fe0ef#32 := by decide
private theorem sb_jal_57  : CODE_VF_us_small_body[57]?  = some 0x0c8000ef#32 := by decide
private theorem sb_jal_63  : CODE_VF_us_small_body[63]?  = some 0x0b0000ef#32 := by decide
private theorem sb_jal_69  : CODE_VF_us_small_body[69]?  = some 0x098000ef#32 := by decide
private theorem sb_jal_75  : CODE_VF_us_small_body[75]?  = some 0x080000ef#32 := by decide
private theorem sb_jal_81  : CODE_VF_us_small_body[81]?  = some 0x068000ef#32 := by decide
private theorem sb_jal_87  : CODE_VF_us_small_body[87]?  = some 0x050000ef#32 := by decide
private theorem sb_jal_93  : CODE_VF_us_small_body[93]?  = some 0x038000ef#32 := by decide
private theorem sb_jal_99  : CODE_VF_us_small_body[99]?  = some 0x020000ef#32 := by decide
private theorem sb_jal_105 : CODE_VF_us_small_body[105]? = some 0x008000ef#32 := by decide
private theorem sb_j_106   : CODE_VF_us_small_body[106]? = some 0xc79fe06f#32 := by decide
private theorem sb_jal_108 : CODE_VF_us_small_body[108]? = some 0xa8dfe0ef#32 := by decide
private theorem sb_ret_115 : CODE_VF_us_small_body[115]? = some 0x000a0067#32 := by decide

private theorem dec_sb_jal_49  : decodeInstruction 0xb79fe0ef#32 = some (.base (.JAL .x1 0x1feb78#21)) := rfl
private theorem dec_sb_jal_57  : decodeInstruction 0x0c8000ef#32 = some (.base (.JAL .x1 0x0000c8#21)) := rfl
private theorem dec_sb_jal_63  : decodeInstruction 0x0b0000ef#32 = some (.base (.JAL .x1 0x0000b0#21)) := rfl
private theorem dec_sb_jal_69  : decodeInstruction 0x098000ef#32 = some (.base (.JAL .x1 0x000098#21)) := rfl
private theorem dec_sb_jal_75  : decodeInstruction 0x080000ef#32 = some (.base (.JAL .x1 0x000080#21)) := rfl
private theorem dec_sb_jal_81  : decodeInstruction 0x068000ef#32 = some (.base (.JAL .x1 0x000068#21)) := rfl
private theorem dec_sb_jal_87  : decodeInstruction 0x050000ef#32 = some (.base (.JAL .x1 0x000050#21)) := rfl
private theorem dec_sb_jal_93  : decodeInstruction 0x038000ef#32 = some (.base (.JAL .x1 0x000038#21)) := rfl
private theorem dec_sb_jal_99  : decodeInstruction 0x020000ef#32 = some (.base (.JAL .x1 0x000020#21)) := rfl
private theorem dec_sb_jal_105 : decodeInstruction 0x008000ef#32 = some (.base (.JAL .x1 0x000008#21)) := rfl
private theorem dec_sb_j_106   : decodeInstruction 0xc79fe06f#32 = some (.base (.JAL .x0 0x1fec78#21)) := rfl
private theorem dec_sb_jal_108 : decodeInstruction 0xa8dfe0ef#32 = some (.base (.JAL .x1 0x1fea8c#21)) := rfl
private theorem dec_sb_ret_115 : decodeInstruction 0x000a0067#32 = some (.base (.JALR .x0 .x20 0#12)) := rfl

private theorem Steps.of_jalr_s4 {image : Image} {s : MachineState}
    (hf : fetch image s = some (.base (.JALR .x0 .x20 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg .x20 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 .x20 0#12)) =
      some (s.setPC (s.getReg .x20 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- Digit `i` of a mixed-radix decoding. -/
theorem decode_getD (L : List Nat) : ∀ (v i : Nat), i < L.length →
    (FracCodec.decode L v).getD i 0 = v / (L.take i).prod % L.getD i 0 := by
  induction L with
  | nil => intro v i hi; simp at hi
  | cons r L ih =>
    intro v i hi
    cases i with
    | zero => simp [FracCodec.decode_cons]
    | succ i =>
      rw [FracCodec.decode_cons, List.getD_cons_succ, List.getD_cons_succ, List.take_succ_cons, List.prod_cons,
        ← Nat.div_div_eq_div_mul]
      exact ih (v / r) i (by simpa using hi)

theorem take_succ_prod (L : List Nat) (i : Nat) (hi : i < L.length) :
    (L.take (i + 1)).prod = (L.take i).prod * L.getD i 0 := by
  rw [List.take_add_one, List.prod_append, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  simp

private theorem digAddr_toNat (i : Nat) (hi : i < 200) :
    (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1a00 + 8 * i := by
  rw [BitVec.toNat_add, show ADDR_SMALL_DIGS.toNat = 0x1a00 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem take143_prod : (smallRadList.take 143).prod = smallHeadList.prod * 143 ^ 8 * 135 ^ 124 := by
  have hl : (smallHeadList ++ List.replicate 8 143 ++ List.replicate 124 135).length = 143 := by
    simp only [List.length_append, List.length_replicate, smallHeadList_len]
  have hrep : List.replicate 125 135 = List.replicate 124 135 ++ [135] := by
    rw [show (125 : Nat) = 124 + 1 by decide, List.replicate_add]; rfl
  rw [smallRadList_eq_split, smallTailList, hrep, ← List.append_assoc, ← List.append_assoc, List.append_assoc _ [135],
    List.take_left' hl]
  simp only [List.prod_append, List.prod_replicate]

private theorem rad143_eq : smallRadList.getD 143 0 = 135 := by decide +kernel

private theorem mk_slice_check :
    (smallRadList.drop 144).take 4 = List.replicate 4 45 ∧
    (smallRadList.drop 148).take 4 = List.replicate 4 68 ∧
    (smallRadList.drop 152).take 5 = List.replicate 5 45 ∧
    (smallRadList.drop 157).take 4 = List.replicate 4 68 ∧
    (smallRadList.drop 161).take 5 = List.replicate 5 45 ∧
    (smallRadList.drop 166).take 4 = List.replicate 4 68 ∧
    (smallRadList.drop 170).take 4 = List.replicate 4 45 ∧
    (smallRadList.drop 174).take 4 = List.replicate 4 68 ∧
    (smallRadList.drop 178).take 3 = List.replicate 3 68 := by
  decide +kernel

private theorem take_add_prod_of_slice {off cnt rad : Nat}
    (_hlen : off + cnt ≤ smallRadList.length)
    (hslice : (smallRadList.drop off).take cnt = List.replicate cnt rad) :
    (smallRadList.take (off + cnt)).prod = (smallRadList.take off).prod * rad ^ cnt := by
  have hsplit : smallRadList.take (off + cnt) = smallRadList.take off ++ (smallRadList.drop off).take cnt := by
    rw [← List.take_append_drop off (smallRadList.take (off + cnt)), List.take_take, Nat.min_eq_left (by omega),
      List.drop_take, show off + cnt - off = cnt by omega]
  rw [hsplit, hslice, List.prod_append, List.prod_replicate]

private theorem smallRadList_getD_of_slice {off cnt rad j : Nat}
    (hj : j < cnt) (_hlen : off + cnt ≤ smallRadList.length)
    (hslice : (smallRadList.drop off).take cnt = List.replicate cnt rad) :
    smallRadList.getD (off + j) 0 = rad := by
  have h1 := congrArg (fun l => l.getD j 0) hslice
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
    List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some] at h1
  exact h1

/-- Inner digit-extraction loop `CODE_VF_us_small_body[109..114]` (`us2_uh_loop`). -/
private theorem us2_uh_loop {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (v0 off rad : Nat) (hrad0 : 0 < rad) (hrad32 : rad < 2 ^ 32) :
    ∀ (cnt k : Nat) (_hbd : off + k + cnt ≤ 181) (_hcnt : 1 ≤ cnt)
      (_hslice : (smallRadList.drop (off + k)).take cnt = List.replicate cnt rad)
      (s : MachineState),
      SmallDigsInMem s (FracCodec.decode smallRadList v0) (off + k) →
      s.pc = sbBase + BitVec.ofNat 64 (4 * 109) →
      s.getReg .x10 = BitVec.ofNat 64 ((v0 / (smallRadList.take (off + k)).prod) % rad ^ cnt) →
      s.getReg .x13 = BitVec.ofNat 64 rad →
      s.getReg .x14 = BitVec.ofNat 64 cnt →
      s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + k)) →
      rad ^ cnt < 2 ^ 64 →
      ∃ t : MachineState,
        Steps image s (6 * cnt) (12 * cnt) t ∧
        t.pc = sbBase + BitVec.ofNat 64 (4 * 115) ∧
        t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + k + cnt)) ∧
        SmallDigsInMem t (FracCodec.decode smallRadList v0) (off + k + cnt) ∧
        RegsPreserved [.x6, .x10, .x14, .x18] s t ∧
        MemEqOutside [(0x1a00 + 8 * (off + k), 0x1a00 + 8 * (off + k + cnt))] s t := by
  intro cnt
  induction cnt with
  | zero => intro _ _ hcnt; omega
  | succ c ih =>
    intro k hbd _ hslice s hdigs hpc hx10 hx13 hx14 hx18 hpow64
    have hlenR : off + k < smallRadList.length := by rw [smallRadList_length]; unfold SMALL_DIGITS; omega
    have hradK : smallRadList.getD (off + k) 0 = rad :=
      smallRadList_getD_of_slice (j := 0) (by omega) (by rw [smallRadList_length]; unfold SMALL_DIGITS; omega) hslice
    have haK := digAddr_toNat (off + k) (by omega)
    have hsubL : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 109)) utHomogLoop := by
      simpa [utHomogLoop, sliceCode] using CodeAt.sub hsb 109 6 (by decide)
    have hoblL : utSymHomogLoop.res.obligs s := by
      simp only [Result.obligs, utSymHomogLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx18, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haK]; unfold MEMORY_BYTES; omega) (by rw [haK]; omega)
    have hstL := symRun_reloc utSymHomogLoop utIndepHomogLoop hsubL s hpc hoblL
    set u := utSymHomogLoop.res.st.toState s _ with hu
    have hregL : RegsPreserved [.x6, .x10, .x14, .x18] s u := SymState.regsPreserved (by decide) s _
    have hmemL : MemEqOutside [(0x1a00 + 8 * (off + k), 0x1a00 + 8 * (off + k + 1))] s u := by
      intro a ha; have h0 := ha _ List.mem_cons_self
      rw [hu, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [utSymHomogLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx18, BitVec.add_zero] at h1
        rw [haK] at h1; omega)]
    set curV := v0 / (smallRadList.take (off + k)).prod with hcurV
    have hpow_pos : 0 < rad ^ (c + 1) := Nat.pow_pos hrad0
    have hq_lt64 : curV % rad ^ (c + 1) < 2 ^ 64 := lt_trans (Nat.mod_lt _ hpow_pos) hpow64
    have hpow_split : rad ^ (c + 1) = rad * rad ^ c := by rw [pow_succ']
    have hrem_eq : (curV % rad ^ (c + 1)) % rad = curV % rad := by
      rw [hpow_split, Nat.mod_mul_right_mod]
    have hdiv_eq : (curV % rad ^ (c + 1)) / rad = (curV / rad) % rad ^ c := by
      rw [hpow_split, Nat.mod_mul_right_div_self]
    have hnext18 : ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + k)) + 8#64 =
        ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + k + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      exact congrArg (ADDR_SMALL_DIGS + BitVec.ofNat 64 ·) (by omega)
    have hsub1 : BitVec.ofNat 64 (c + 1) + 18446744073709551615#64 = BitVec.ofNat 64 c := by
      rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
        bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        bv_ofNat_toNat_of_lt (by omega)]; simp
    have hu_digs : SmallDigsInMem u (FracCodec.decode smallRadList v0) (off + k + 1) := fun i hi => by
      by_cases hiold : i < off + k
      · have ha := digAddr_toNat i (by omega)
        rw [hmemL _ (by intro r hr; simp at hr; subst hr; omega)]
        exact hdigs i hiold
      · obtain rfl : i = off + k := by omega
        rw [decode_getD _ _ _ hlenR, hradK, ← hcurV]
        simp only [hu, SymState.toState_getMem, utSymHomogLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx10, hx13, hx18, BitVec.add_zero, ↓reduceIte,
          rv64_remu_ofNat _ _ hq_lt64 hrad0 (lt_trans hrad32 (by decide)), hrem_eq]
    cases c with
    | zero =>
      refine ⟨u, Steps.of_eq hstL (by rw [show utSymHomogLoop.res.steps = 6 from rfl])
          (by rw [show utSymHomogLoop.res.cycles = 12 from rfl]),
        by simp only [hu, SymState.toState_pc, utSymHomogLoop.res, E.eval, BinOp.eval, CmpOp.eval,
             hx14, hsub1, show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
           exact bv_reloc_off sbBase _ _ _ rfl,
        by simp only [hu, SymState.toState_getReg, utSymHomogLoop.res, RegFile.get, E.eval, BinOp.eval, hx18, hnext18],
        hu_digs, hregL, hmemL⟩
    | succ c' =>
      have hne0 : (BitVec.ofNat 64 (c' + 1) != 0#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h
        have h1 := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at h1; omega
      have hupc : u.pc = sbBase + BitVec.ofNat 64 (4 * 109) := by
        simp only [hu, SymState.toState_pc, utSymHomogLoop.res, E.eval, BinOp.eval, CmpOp.eval,
          hx14, hsub1, hne0, ↓reduceIte]
        exact bv_reloc_off sbBase _ _ _ rfl
      have hdiv_next : curV / rad = v0 / (smallRadList.take (off + (k + 1))).prod := by
        rw [hcurV, Nat.div_div_eq_div_mul, show off + (k + 1) = (off + k) + 1 by omega,
          take_succ_prod _ _ hlenR, hradK]
      have hslice_next : (smallRadList.drop (off + (k + 1))).take (c' + 1) = List.replicate (c' + 1) rad := by
        have htail := congrArg List.tail hslice
        rw [List.replicate_succ, List.tail_cons, List.drop_eq_getElem_cons hlenR, List.take_succ_cons,
          List.tail_cons] at htail
        simpa only [Nat.add_assoc] using htail
      have hpow_le : rad ^ (c' + 1) < 2 ^ 64 := lt_of_le_of_lt
        (Nat.le_mul_of_pos_left _ hrad0) (by rwa [← pow_succ'])
      obtain ⟨t, hstT, htpc, ht18, htDigs, hregT, hmemT⟩ :=
        ih (k + 1) (by omega) (by omega) hslice_next u
          (by simpa only [Nat.add_assoc] using hu_digs) hupc
          (by simp only [hu, SymState.toState_getReg, utSymHomogLoop.res, RegFile.get, E.eval, BinOp.eval,
                hx10, hx13, rv64_divu_ofNat _ _ hq_lt64 hrad0 (lt_trans hrad32 (by decide)), hdiv_eq, hdiv_next])
          (by rw [hregL .x13 (by decide), hx13])
          (by simp only [hu, SymState.toState_getReg, utSymHomogLoop.res, RegFile.get, E.eval, BinOp.eval, hx14, hsub1])
          (by simp only [hu, SymState.toState_getReg, utSymHomogLoop.res, RegFile.get, E.eval, BinOp.eval, hx18, hnext18,
                show off + k + 1 = off + (k + 1) by omega])
          hpow_le
      refine ⟨t, Steps.of_eq (hstL.trans hstT)
          (by rw [show utSymHomogLoop.res.steps = 6 from rfl]; omega)
          (by rw [show utSymHomogLoop.res.cycles = 12 from rfl]; omega),
        htpc, by simpa only [show off + (k + 1) + (c' + 1) = off + k + (c' + 1 + 1) by omega] using ht18,
        by simpa only [show off + (k + 1) + (c' + 1) = off + k + (c' + 1 + 1) by omega] using htDigs,
        hregL.trans hregT (fun _ h => h) (fun _ h => h),
        fun a ha => by
          have h0 := ha _ List.mem_cons_self
          rw [hmemT a (by intro r hr; simp at hr; subst hr; omega),
              hmemL a (by intro r hr; simp at hr; subst hr; omega)]⟩

/-- Complete specification of leaf helper `us2_unpack_homog` (`CODE_VF_us_small_body[107..115]`). -/
private theorem us2_unpack_homog_spec {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (hdml : CodeAt image (sbBase - 0x13c4#64) CODE_divmod_limbs32)
    (hsb4 : sbBase.toNat % 4 = 0)
    (v0 off rad cnt nl : Nat) (hbd : off + cnt ≤ 181)
    (hcnt1 : 1 ≤ cnt) (hnl1 : 1 ≤ nl) (hnl44 : nl ≤ 44)
    (hrad0 : 0 < rad) (hpow32 : rad ^ cnt < 2 ^ 32)
    (hslice : (smallRadList.drop off).take cnt = List.replicate cnt rad)
    (s : MachineState) (hpc : s.pc = sbBase + BitVec.ofNat 64 (4 * 107))
    (hlimbs : LimbsInMem s nl (v0 / (smallRadList.take off).prod))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) off)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (rad ^ cnt))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nl)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 rad)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 cnt)
    (hs2 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * off)) :
    ∃ t : MachineState,
      Steps image s (11 + 8 * nl + 6 * cnt) (11 + 14 * nl + 12 * cnt) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + cnt)) ∧
      LimbsInMem t nl (v0 / (smallRadList.take (off + cnt)).prod) ∧
      SmallDigsInMem t (FracCodec.decode smallRadList v0) (off + cnt) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x18, .x20, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1800 + 8 * nl), (0x1a00 + 8 * off, 0x1a00 + 8 * (off + cnt))] s t := by
  have hrad32 : rad < 2 ^ 32 := lt_of_le_of_lt (Nat.le_self_pow (by omega) rad) hpow32
  have hsubS : CodeAt image (sbBase + BitVec.ofNat 64 (4 * 107)) utHomogSave := by
    simpa [utHomogSave, sliceCode] using CodeAt.sub hsb 107 1 (by decide)
  have hstS := symRun_reloc utSymHomogSave utIndepHomogSave hsubS s hpc
    (by simp [Result.obligs, utSymHomogSave.res, Oblig.all])
  set u1 := utSymHomogSave.res.st.toState s _ with hu1
  have hregS : RegsPreserved [.x20] s u1 := SymState.regsPreserved (by decide) s _
  have hmemS : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil utMemHomogSave s _
  have hu1pc : u1.pc = sbBase + BitVec.ofNat 64 (4 * 108) := by
    simp only [hu1, SymState.toState_pc, utSymHomogSave.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl
  have hu1_20 : u1.getReg .x20 = s.getReg .x1 := by
    simp only [hu1, SymState.toState_getReg, utSymHomogSave.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
  have hf_jal : fetch image u1 = some (.base (.JAL .x1 0x1fea8c#21)) := by
    rw [CodeAt.fetch_at hsb 108 _ sb_jal_108 u1 hu1pc, dec_sb_jal_108]
  have hjal := Steps.of_jal_ra hf_jal
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fea8c#21) with hu2
  have hu2pc : u2.pc = sbBase - 0x13c4#64 := by
    change u1.pc + signExtend21 0x1fea8c#21 = sbBase - 0x13c4#64
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 108) + signExtend21 0x1fea8c#21 = -0x13c4#64 by decide,
      ← sub_eq_add_neg]
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemS]
  have hreg2 : RegsPreserved [.x1, .x20] s u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
        hregS r (by intro h; apply hr; simp at h; subst h; decide)]
  obtain ⟨u3, hstD, hu3pc, hu3_10, hlimbs3, hregD, hmemD⟩ :=
    divmodLimbs32_spec hdml nl (v0 / (smallRadList.take off).prod) (rad ^ cnt) hnl1 hnl44
      (Nat.pow_pos hrad0) hpow32 u2 hu2pc
      ⟨hlimbs.1, fun i hi => by rw [hmem2]; exact hlimbs.2 i hi⟩
      (by rw [hreg2 .x10 (by decide), ha0])
      (by rw [hreg2 .x11 (by decide), ha1])
  have hu3pc' : u3.pc = sbBase + BitVec.ofNat 64 (4 * 109) := by
    rw [hu3pc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
    exact jal_ret_pc_eq hsb4 108 (by decide)
  have hreg3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x20, .x28, .x29] s u3 :=
    (hreg2.mono (by decide)).trans (hregD.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hdigs3 : SmallDigsInMem u3 (FracCodec.decode smallRadList v0) off := fun i hi => by
    have ha := digAddr_toNat i (by omega)
    rw [hmemD _ (by intro r hr; simp at hr; subst hr; omega), hmem2]; exact hdigs i hi
  obtain ⟨u4, hstL, hu4pc, hu4_18, hdigs4, hregL, hmemL⟩ :=
    us2_uh_loop hsb v0 off rad hrad0 hrad32 cnt 0 (by omega) hcnt1 (by simpa using hslice) u3
      (by simpa using hdigs3) hu3pc'
      (by simpa using hu3_10)
      (by rw [hreg3 .x13 (by decide), ha3])
      (by rw [hreg3 .x14 (by decide), ha4])
      (by rw [hreg3 .x18 (by decide), hs2]; simp)
      (lt_trans hpow32 (by decide))
  have hf_ret : fetch image u4 = some (.base (.JALR .x0 .x20 0#12)) := by
    rw [CodeAt.fetch_at hsb 115 _ sb_ret_115 u4 hu4pc, dec_sb_ret_115]
  have hret := Steps.of_jalr_s4 hf_ret
  set t := u4.setPC (u4.getReg .x20 &&& ~~~1#64) with ht
  have hu4_20 : u4.getReg .x20 = s.getReg .x1 := by
    rw [hregL .x20 (by decide), hregD .x20 (by decide), hu2, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_20]
  have hdiv_prod : v0 / (smallRadList.take off).prod / rad ^ cnt =
      v0 / (smallRadList.take (off + cnt)).prod := by
    rw [Nat.div_div_eq_div_mul,
      take_add_prod_of_slice (by rw [smallRadList_length]; unfold SMALL_DIGITS; omega) hslice]
  have hlimbs_t : LimbsInMem t nl (v0 / (smallRadList.take (off + cnt)).prod) := by
    rw [← hdiv_prod]
    exact ⟨hlimbs3.1, fun i hi => by
      have ha : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_SMALL_LIMBS.toNat = 0x1800 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [ht, MachineState.getMem_setPC, hmemL _ (by intro r hr; simp at hr; subst hr; omega)]
      exact hlimbs3.2 i hi⟩
  refine ⟨t, Steps.of_eq (hstS.trans (hjal.trans (hstD.trans (hstL.trans hret))))
      (by rw [show utSymHomogSave.res.steps = 1 from rfl]; omega)
      (by rw [show utSymHomogSave.res.cycles = 1 from rfl]; omega),
    by change u4.getReg .x20 &&& ~~~1#64 = _; rw [hu4_20],
    by rw [ht, MachineState.getReg_setPC]; simpa using hu4_18,
    hlimbs_t,
    fun i hi => by rw [ht, MachineState.getMem_setPC]; exact hdigs4 i (by omega),
    fun r hr => by
      rw [ht, MachineState.getReg_setPC,
          hregL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide),
          hreg3 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [ht, MachineState.getMem_setPC,
          hmemL a (by intro r hr; simp at hr; subst hr; omega),
          hmemD a (by intro r hr; simp at hr; subst hr; omega), hmem2]⟩

def usTailClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x13, .x14, .x18, .x20, .x28, .x29]

/-- One call site (`idx..idx+5`) invoking `us2_unpack_homog` (`[107..115]`). -/
private theorem us2_call_group {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (hdml : CodeAt image (sbBase - 0x13c4#64) CODE_divmod_limbs32)
    (hsb4 : sbBase.toNat % 4 = 0)
    (v0 idx off rad cnt nl : Nat) (hbd : off + cnt ≤ 181)
    (hcnt1 : 1 ≤ cnt) (hnl1 : 1 ≤ nl) (hnl44 : nl ≤ 44)
    (hrad0 : 0 < rad) (hpow32 : rad ^ cnt < 2 ^ 32)
    (hslice : (smallRadList.drop off).take cnt = List.replicate cnt rad)
    (jalWord : BitVec 32) (jalImm : BitVec 21)
    (hjalW : CODE_VF_us_small_body[idx + 5]? = some jalWord)
    (hdec : decodeInstruction jalWord = some (.base (.JAL .x1 jalImm)))
    (hjalTgt : BitVec.ofNat 64 (4 * (idx + 5)) + signExtend21 jalImm = BitVec.ofNat 64 (4 * 107))
    (hidx6 : 4 * (idx + 6) < 2 ^ 64)
    (s u1 : MachineState)
    (hstP : Steps image s 5 5 u1)
    (hu1pc : u1.pc = sbBase + BitVec.ofNat 64 (4 * (idx + 5)))
    (hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (rad ^ cnt))
    (hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 nl)
    (hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 rad)
    (hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 cnt)
    (hregP : RegsPreserved [.x10, .x11, .x13, .x14] s u1)
    (hmemP : ∀ a, u1.getMem a = s.getMem a)
    (hlimbs : LimbsInMem s nl (v0 / (smallRadList.take off).prod))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) off)
    (hs2 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * off)) :
    ∃ t : MachineState,
      Steps image s (17 + 8 * nl + 6 * cnt) (17 + 14 * nl + 12 * cnt) t ∧
      t.pc = sbBase + BitVec.ofNat 64 (4 * (idx + 6)) ∧
      t.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (off + cnt)) ∧
      LimbsInMem t nl (v0 / (smallRadList.take (off + cnt)).prod) ∧
      SmallDigsInMem t (FracCodec.decode smallRadList v0) (off + cnt) ∧
      RegsPreserved usTailClob s t ∧
      MemEqOutside [(0x1800, 0x1800 + 8 * nl), (0x1a00 + 8 * off, 0x1a00 + 8 * (off + cnt))] s t := by
  have hf : fetch image u1 = some (.base (.JAL .x1 jalImm)) := by
    rw [CodeAt.fetch_at hsb (idx + 5) _ hjalW u1 hu1pc, hdec]
  have hjal := Steps.of_jal_ra hf
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 jalImm) with hu2
  have hu2pc : u2.pc = sbBase + BitVec.ofNat 64 (4 * 107) := by
    change u1.pc + signExtend21 jalImm = _
    rw [hu1pc, BitVec.add_assoc, hjalTgt]
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP]
  have hreg2 : ∀ r, r ≠ .x1 → u2.getReg r = u1.getReg r := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  obtain ⟨t, hstH, htpc, ht18, htLim, htDig, hregH, hmemH⟩ :=
    us2_unpack_homog_spec hsb hdml hsb4 v0 off rad cnt nl hbd hcnt1 hnl1 hnl44 hrad0 hpow32 hslice
      u2 hu2pc ⟨hlimbs.1, fun i hi => by rw [hmem2]; exact hlimbs.2 i hi⟩
      (fun i hi => by rw [hmem2]; exact hdigs i hi)
      (by rw [hreg2 .x10 (by decide), hu1_10])
      (by rw [hreg2 .x11 (by decide), hu1_11])
      (by rw [hreg2 .x13 (by decide), hu1_13])
      (by rw [hreg2 .x14 (by decide), hu1_14])
      (by rw [hreg2 .x18 (by decide), hregP .x18 (by decide), hs2])
  refine ⟨t, Steps.of_eq (hstP.trans (hjal.trans hstH)) (by omega) (by omega),
    by rw [htpc, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc]
       exact jal_ret_pc_eq hsb4 (idx + 5) hidx6,
    ht18, htLim, htDig,
    fun r hr => by
      rw [hregH r (by intro h; apply hr; simp [usTailClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hreg2 r (by intro h; subst h; apply hr; decide),
          hregP r (by intro h; apply hr; simp [usTailClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide)],
    fun a ha => by rw [hmemH a ha, hmem2]⟩

/-- Complete specification of `CODE_VF_us_small_body[47..106]`: 125th chain digit + 9 Merkle groups + jump to `0x1e70`. -/
theorem us_tail_spec {image : Image} {sbBase : Word}
    (hsb : CodeAt image sbBase CODE_VF_us_small_body)
    (hdml : CodeAt image (sbBase - 0x13c4#64) CODE_divmod_limbs32)
    (hsb4 : sbBase.toNat % 4 = 0) (v0 : Nat) (hv0 : v0 < 2 ^ 1280) (s : MachineState)
    (hlimbs : LimbsInMem s 7 (v0 / (smallHeadList.prod * 143 ^ 8 * 135 ^ 124)))
    (hdigs : SmallDigsInMem s (FracCodec.decode smallRadList v0) 143)
    (hpc : s.pc = sbBase + BitVec.ofNat 64 (4 * 47))
    (hx18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 143)) :
    ∃ t : MachineState,
      Steps image s 765 1269 t ∧
      t.pc = sbBase - 0x11e0#64 ∧
      LimbsInMem t 2 (v0 / smallRadList.prod) ∧
      SmallDigsInMem t (FracCodec.decode smallRadList v0) 181 ∧
      RegsPreserved usTailClob s t ∧
      MemEqOutside [(0x1800, 0x1838), (0x1e78, 0x1fa8)] s t := by
  -- Step 0: `[47..51]` 125th chain digit (radix 135, nl = 7)
  have hstC0 := symRun_reloc utSymChLastPre utIndepChLastPre (CodeAt.sub hsb 47 2 (by decide)) s hpc
    (by simp [Result.obligs, utSymChLastPre.res, Oblig.all])
  set c1 := utSymChLastPre.res.st.toState s _ with hc1
  have hregC0 : RegsPreserved [.x10, .x11] s c1 := SymState.regsPreserved (by decide) s _
  have hmemC0 : ∀ a, c1.getMem a = s.getMem a := SymState.memEq_of_nil utMemChLastPre s _
  have hc1pc : c1.pc = sbBase + BitVec.ofNat 64 (4 * 49) := by
    simp only [hc1, SymState.toState_pc, utSymChLastPre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl
  have hf49 : fetch image c1 = some (.base (.JAL .x1 0x1feb78#21)) := by
    rw [CodeAt.fetch_at hsb 49 _ sb_jal_49 c1 hc1pc, dec_sb_jal_49]
  have hj49 := Steps.of_jal_ra hf49
  set c2 := (c1.setReg .x1 (c1.pc + 4#64)).setPC (c1.pc + signExtend21 0x1feb78#21) with hc2
  have hc2pc : c2.pc = sbBase - 0x13c4#64 := by
    change c1.pc + signExtend21 0x1feb78#21 = sbBase - 0x13c4#64
    rw [hc1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 49) + signExtend21 0x1feb78#21 = -0x13c4#64 by decide,
      ← sub_eq_add_neg]
  have hmemC2 : ∀ a, c2.getMem a = s.getMem a := fun a => by
    rw [hc2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemC0]
  have hlimbs_143 : LimbsInMem c2 7 (v0 / (smallRadList.take 143).prod) := by
    rw [take143_prod]; exact ⟨hlimbs.1, fun i hi => by rw [hmemC2]; exact hlimbs.2 i hi⟩
  obtain ⟨c3, hstCD, hc3pc, hc3_10, hlimbsC3, hregCD, hmemCD⟩ :=
    divmodLimbs32_spec hdml 7 (v0 / (smallRadList.take 143).prod) 135 (by decide) (by decide) (by decide) (by decide)
      c2 hc2pc hlimbs_143
      (by rw [hc2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hc1, utSymChLastPre.res, RegFile.get, E.eval])
      (by rw [hc2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [hc1, utSymChLastPre.res, RegFile.get, E.eval])
  have hc3pc' : c3.pc = sbBase + BitVec.ofNat 64 (4 * 50) := by
    rw [hc3pc, hc2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hc1pc]
    exact jal_ret_pc_eq hsb4 49 (by decide)
  have hregC3 : RegsPreserved usTailClob s c3 := fun r hr => by
    rw [hregCD r (by intro h; apply hr; simp [usTailClob, divmodLimbs32Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        hc2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; apply hr; decide),
        hregC0 r (by intro h; apply hr; simp [usTailClob] at h ⊢; rcases h with rfl | rfl <;> decide)]
  have hc3_18 : c3.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 143) := by
    rw [hregCD .x18 (by decide), hc2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregC0 .x18 (by decide), hx18]
  have ha143 := digAddr_toNat 143 (by decide)
  have hstC1 := symRun_reloc utSymChLastPost utIndepChLastPost (CodeAt.sub hsb 50 2 (by decide)) c3 hc3pc'
    (by simp only [Result.obligs, utSymChLastPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hc3_18, BitVec.add_zero, and_true]; decide)
  set u0 := utSymChLastPost.res.st.toState c3 _ with hu0
  have hregC1 : RegsPreserved [.x18] c3 u0 := SymState.regsPreserved (by decide) c3 _
  have hmemC1 : MemEqOutside [(0x1e78, 0x1e80)] c3 u0 := by
    intro a ha; have h0 := ha _ List.mem_cons_self
    rw [hu0, SymState.toState_getMem, memEval_eq_of_ne c3 _ a (by
      intro kv hkv; simp only [utSymChLastPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hc3_18, BitVec.add_zero] at h1
      rw [ha143] at h1; omega)]
  have hmem0 : MemEqOutside [(0x1800, 0x1838), (0x1e78, 0x1e80)] s u0 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmemC1 a (by intro r hr; simp at hr; subst hr; omega),
        hmemCD a (by intro r hr; simp at hr; subst hr; omega), hmemC2]
  have hu0pc : u0.pc = sbBase + BitVec.ofNat 64 (4 * 52) := by
    simp only [hu0, SymState.toState_pc, utSymChLastPost.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl
  have hu0_18 : u0.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 144) := by
    simp only [hu0, SymState.toState_getReg, utSymChLastPost.res, RegFile.get, E.eval, BinOp.eval, hc3_18]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
  have hlimbs0 : LimbsInMem u0 7 (v0 / (smallRadList.take 144).prod) := by
    have heq : v0 / (smallRadList.take 143).prod / 135 = v0 / (smallRadList.take 144).prod := by
      rw [Nat.div_div_eq_div_mul, show (144 : Nat) = 143 + 1 from rfl,
        take_succ_prod _ 143 (by rw [smallRadList_length]; decide), rad143_eq]
    rw [← heq]
    exact hlimbsC3.of_memEqOutside (by decide) hmemC1 (by intro r hr; simp at hr; subst hr; omega)
  have hdigs0 : SmallDigsInMem u0 (FracCodec.decode smallRadList v0) 144 := fun i hi => by
    by_cases h143 : i < 143
    · have ha := digAddr_toNat i (by omega)
      rw [hmem0 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]; exact hdigs i h143
    · obtain rfl : i = 143 := by omega
      rw [decode_getD _ _ 143 (by rw [smallRadList_length]; decide), rad143_eq]
      simp only [hu0, SymState.toState_getMem, utSymChLastPost.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hc3_18, hc3_10, BitVec.add_zero, ↓reduceIte]
  have hreg0 : RegsPreserved usTailClob s u0 :=
    hregC3.trans (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hst0 : Steps image s 69 111 u0 :=
    Steps.of_eq (hstC0.trans (hj49.trans (hstCD.trans hstC1)))
      (by rw [show utSymChLastPre.res.steps = 2 from rfl, show utSymChLastPost.res.steps = 2 from rfl])
      (by rw [show utSymChLastPre.res.cycles = 2 from rfl, show utSymChLastPost.res.cycles = 2 from rfl])
  -- Helper for shrinkage from `smallRadList.take n`
  have htake_pos : ∀ n, 0 < (smallRadList.take n).prod := fun n => by
    apply List.prod_pos; intro x hx
    have hmem := List.mem_of_mem_take hx
    have hall : ∀ y ∈ smallRadList, 0 < y := by decide +kernel
    exact hall x hmem
  -- Group 0 (`[52..57]`): 45^4, nl=7, off=144..148
  have hP0 := symRun_reloc utSymGrp0Pre utIndepGrp0Pre (CodeAt.sub hsb 52 5 (by decide)) u0 hu0pc
    (by simp [Result.obligs, utSymGrp0Pre.res, Oblig.all])
  obtain ⟨u1, hst1, hu1pc, hu1_18, hlimbs1, hdigs1, hreg1, hmem1⟩ :=
    us2_call_group hsb hdml hsb4 v0 52 144 45 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.1 _ _ sb_jal_57 dec_sb_jal_57 (by decide) (by decide)
      u0 _ (Steps.of_eq hP0 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp0Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp0Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp0Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp0Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp0Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u0 _) (SymState.memEq_of_nil utMemGrp0Pre u0 _)
      hlimbs0 hdigs0 hu0_18
  -- Group 1 (`[58..63]`): 68^4, nl=7, off=148..152
  have hP1 := symRun_reloc utSymGrp1Pre utIndepGrp1Pre (CodeAt.sub hsb 58 5 (by decide)) u1 hu1pc
    (by simp [Result.obligs, utSymGrp1Pre.res, Oblig.all])
  obtain ⟨u2, hst2, hu2pc, hu2_18, hlimbs2, hdigs2, hreg2, hmem2⟩ :=
    us2_call_group hsb hdml hsb4 v0 58 148 68 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.1 _ _ sb_jal_63 dec_sb_jal_63 (by decide) (by decide)
      u1 _ (Steps.of_eq hP1 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp1Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp1Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp1Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp1Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp1Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u1 _) (SymState.memEq_of_nil utMemGrp1Pre u1 _)
      hlimbs1 hdigs1 hu1_18
  -- Group 2 (`[64..69]`): 45^5, nl=6, off=152..157
  have hP2 := symRun_reloc utSymGrp2Pre utIndepGrp2Pre (CodeAt.sub hsb 64 5 (by decide)) u2 hu2pc
    (by simp [Result.obligs, utSymGrp2Pre.res, Oblig.all])
  obtain ⟨u3, hst3, hu3pc, hu3_18, hlimbs3, hdigs3, hreg3, hmem3⟩ :=
    us2_call_group hsb hdml hsb4 v0 64 152 45 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.1 _ _ sb_jal_69 dec_sb_jal_69 (by decide) (by decide)
      u2 _ (Steps.of_eq hP2 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp2Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp2Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp2Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp2Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp2Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u2 _) (SymState.memEq_of_nil utMemGrp2Pre u2 _)
      (hlimbs2.shrink (by decide) (div_lt_of_lt_mul_le hv0 (htake_pos 152) shrink_mk_152)) hdigs2 hu2_18
  -- Group 3 (`[70..75]`): 68^4, nl=5, off=157..161
  have hP3 := symRun_reloc utSymGrp3Pre utIndepGrp3Pre (CodeAt.sub hsb 70 5 (by decide)) u3 hu3pc
    (by simp [Result.obligs, utSymGrp3Pre.res, Oblig.all])
  obtain ⟨u4, hst4, hu4pc, hu4_18, hlimbs4, hdigs4, hreg4, hmem4⟩ :=
    us2_call_group hsb hdml hsb4 v0 70 157 68 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.1 _ _ sb_jal_75 dec_sb_jal_75 (by decide) (by decide)
      u3 _ (Steps.of_eq hP3 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp3Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp3Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp3Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp3Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp3Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u3 _) (SymState.memEq_of_nil utMemGrp3Pre u3 _)
      (hlimbs3.shrink (by decide) (div_lt_of_lt_mul_le hv0 (htake_pos 157) shrink_mk_157)) hdigs3 hu3_18
  -- Group 4 (`[76..81]`): 45^5, nl=5, off=161..166
  have hP4 := symRun_reloc utSymGrp4Pre utIndepGrp4Pre (CodeAt.sub hsb 76 5 (by decide)) u4 hu4pc
    (by simp [Result.obligs, utSymGrp4Pre.res, Oblig.all])
  obtain ⟨u5, hst5, hu5pc, hu5_18, hlimbs5, hdigs5, hreg5, hmem5⟩ :=
    us2_call_group hsb hdml hsb4 v0 76 161 45 5 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.2.1 _ _ sb_jal_81 dec_sb_jal_81 (by decide) (by decide)
      u4 _ (Steps.of_eq hP4 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp4Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp4Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp4Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp4Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp4Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u4 _) (SymState.memEq_of_nil utMemGrp4Pre u4 _)
      hlimbs4 hdigs4 hu4_18
  -- Group 5 (`[82..87]`): 68^4, nl=4, off=166..170
  have hP5 := symRun_reloc utSymGrp5Pre utIndepGrp5Pre (CodeAt.sub hsb 82 5 (by decide)) u5 hu5pc
    (by simp [Result.obligs, utSymGrp5Pre.res, Oblig.all])
  obtain ⟨u6, hst6, hu6pc, hu6_18, hlimbs6, hdigs6, hreg6, hmem6⟩ :=
    us2_call_group hsb hdml hsb4 v0 82 166 68 4 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.2.2.1 _ _ sb_jal_87 dec_sb_jal_87 (by decide) (by decide)
      u5 _ (Steps.of_eq hP5 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp5Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp5Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp5Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp5Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp5Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u5 _) (SymState.memEq_of_nil utMemGrp5Pre u5 _)
      (hlimbs5.shrink (by decide) (div_lt_of_lt_mul_le hv0 (htake_pos 166) shrink_mk_166)) hdigs5 hu5_18
  -- Group 6 (`[88..93]`): 45^4, nl=3, off=170..174
  have hP6 := symRun_reloc utSymGrp6Pre utIndepGrp6Pre (CodeAt.sub hsb 88 5 (by decide)) u6 hu6pc
    (by simp [Result.obligs, utSymGrp6Pre.res, Oblig.all])
  obtain ⟨u7, hst7, hu7pc, hu7_18, hlimbs7, hdigs7, hreg7, hmem7⟩ :=
    us2_call_group hsb hdml hsb4 v0 88 170 45 4 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.2.2.2.1 _ _ sb_jal_93 dec_sb_jal_93 (by decide) (by decide)
      u6 _ (Steps.of_eq hP6 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp6Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp6Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp6Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp6Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp6Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u6 _) (SymState.memEq_of_nil utMemGrp6Pre u6 _)
      (hlimbs6.shrink (by decide) (div_lt_of_lt_mul_le hv0 (htake_pos 170) shrink_mk_170)) hdigs6 hu6_18
  -- Group 7 (`[94..99]`): 68^4, nl=2, off=174..178
  have hP7 := symRun_reloc utSymGrp7Pre utIndepGrp7Pre (CodeAt.sub hsb 94 5 (by decide)) u7 hu7pc
    (by simp [Result.obligs, utSymGrp7Pre.res, Oblig.all])
  obtain ⟨u8, hst8, hu8pc, hu8_18, hlimbs8, hdigs8, hreg8, hmem8⟩ :=
    us2_call_group hsb hdml hsb4 v0 94 174 68 4 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.2.2.2.2.1 _ _ sb_jal_99 dec_sb_jal_99 (by decide) (by decide)
      u7 _ (Steps.of_eq hP7 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp7Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp7Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp7Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp7Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp7Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u7 _) (SymState.memEq_of_nil utMemGrp7Pre u7 _)
      (hlimbs7.shrink (by decide) (div_lt_of_lt_mul_le hv0 (htake_pos 174) shrink_mk_174)) hdigs7 hu7_18
  -- Group 8 (`[100..105]`): 68^3, nl=1, off=178..181
  have hlt178 : v0 / (smallRadList.take 178).prod < 2 ^ (32 * 1) :=
    div_lt_of_lt_mul_le hv0 (htake_pos 178) shrink_mk_178
  have hlimb1_u8 : u8.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * 1)) = 0#64 := by
    have h1 := hlimbs8.2 1 (by decide)
    rw [h1, Nat.div_eq_of_lt hlt178]; rfl
  have hP8 := symRun_reloc utSymGrp8Pre utIndepGrp8Pre (CodeAt.sub hsb 100 5 (by decide)) u8 hu8pc
    (by simp [Result.obligs, utSymGrp8Pre.res, Oblig.all])
  obtain ⟨u9, hst9, hu9pc, _, hlimbs9, hdigs9, hreg9, hmem9⟩ :=
    us2_call_group hsb hdml hsb4 v0 100 178 68 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) mk_slice_check.2.2.2.2.2.2.2.2 _ _ sb_jal_105 dec_sb_jal_105 (by decide) (by decide)
      u8 _ (Steps.of_eq hP8 rfl rfl)
      (by simp only [SymState.toState_pc, utSymGrp8Pre.res, E.eval]; exact bv_reloc_off sbBase _ _ _ rfl)
      (by simp only [SymState.toState_getReg, utSymGrp8Pre.res, RegFile.get, E.eval, BinOp.eval]; decide)
      (by simp only [SymState.toState_getReg, utSymGrp8Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp8Pre.res, RegFile.get, E.eval])
      (by simp only [SymState.toState_getReg, utSymGrp8Pre.res, RegFile.get, E.eval])
      (SymState.regsPreserved (by decide) u8 _) (SymState.memEq_of_nil utMemGrp8Pre u8 _)
      (hlimbs8.shrink (by decide) hlt178) hdigs8 hu8_18
  -- `[106]` jump back to `0x1e70 = sbBase - 0x11e0#64`
  have hf106 : fetch image u9 = some (.base (.JAL .x0 0x1fec78#21)) := by
    rw [CodeAt.fetch_at hsb 106 _ sb_j_106 u9 hu9pc, dec_sb_j_106]
  have hj106 := Steps.of_j hf106
  set t := u9.setPC (u9.pc + signExtend21 0x1fec78#21) with ht
  have hall : smallRadList.take 181 = smallRadList :=
    List.take_of_length_le (by rw [smallRadList_length])
  rw [hall] at hlimbs9
  have hfin_lt32 : v0 / smallRadList.prod < 2 ^ 32 :=
    div_lt_of_lt_mul_le hv0 (by rw [smallRadList_prod_eq]; positivity) shrink_final
  have hlimbs_t : LimbsInMem t 2 (v0 / smallRadList.prod) := by
    refine ⟨lt_trans hfin_lt32 (by decide), fun i hi => ?_⟩
    rw [ht, MachineState.getMem_setPC]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hlimbs9.2 0 (by decide)
    · rw [hmem9 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> decide),
          hlimb1_u8, Nat.div_eq_of_lt hfin_lt32]; rfl
  have hstTot := hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans
    (hst6.trans (hst7.trans (hst8.trans (hst9.trans hj106)))))))))
  refine ⟨t, Steps.of_eq hstTot (by decide) (by decide),
    by change u9.pc + signExtend21 0x1fec78#21 = sbBase - 0x11e0#64
       rw [hu9pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 106) + signExtend21 0x1fec78#21 = -0x11e0#64 by decide,
         ← sub_eq_add_neg],
    hlimbs_t,
    fun i hi => by rw [ht, MachineState.getMem_setPC]; exact hdigs9 i hi,
    fun r hr => by
      rw [ht, MachineState.getReg_setPC, hreg9 r hr, hreg8 r hr, hreg7 r hr, hreg6 r hr,
          hreg5 r hr, hreg4 r hr, hreg3 r hr, hreg2 r hr, hreg1 r hr, hreg0 r hr],
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [ht, MachineState.getMem_setPC,
          hmem9 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem8 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem7 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem6 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem5 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem4 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem3 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem2 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem1 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          hmem0 a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)]⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfUnpackSigTail
