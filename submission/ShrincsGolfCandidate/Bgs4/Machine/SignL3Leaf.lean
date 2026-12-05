import ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre

/-!
# `S = 2,889 B` signer: `compute_l3_signed_leaf` (`SignL3Leaf.lean`)

Proves `computeL3SignedLeaf_spec` for `compute_l3_signed_leaf` (`SG_PC_compute_l3_signed_leaf = 0x31e8`,
103 words):
1. Copies the 9 layer-3 authentication nodes `T_3[d][(leaf / 2^d) ^^^ 1]` (`d = 0..8`) into
   `NARR[172 + d]` (`l3AuthPathOf t3 leaf`), 0 hash queries.
2. Runs the 11 pairs (22 chains, `w - 1 = 42`) of `Scheme.leafSkipM skSeed 3 0 leaf vf`, writing each
   chain mid-node to `NARR[chainIdxNat 3 120 s1Idx ci]`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignL3Leaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and symbolic blocks -/

def NarrSlotEqExcept (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ j < N_NARR, ¬ P j →
    t.getMem (narrW j 0) = s.getMem (narrW j 0) ∧
    t.getMem (narrW j 8) = s.getMem (narrW j 8) ∧
    t.getMem (narrW j 16) = s.getMem (narrW j 16)

private theorem t3Slot_valid (d i : Nat) (hd : d < 9) (hi : i < 2 ^ (9 - d)) (k : Nat) (hk : k ≤ 16) (hk8 : k % 8 = 0) :
    accessValid (t3Slot d i + BitVec.ofNat 64 k) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [t3Slot_toNat d i k hd hi hk]; have : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d ≤ 9 by omega); unfold MEMORY_BYTES; omega)
    (by rw [t3Slot_toNat d i k hd hi hk]; omega)

abbrev cl3B : Word := AutoLayout.SG_PC_compute_l3_signed_leaf

theorem cl3B_al : cl3B.toNat % 4 = 0 := by decide

theorem codeAt_cl3 : CodeAt signImage cl3B signCode_compute_l3_signed_leaf :=
  AutoLayout.codeAt_SG_compute_l3_signed_leaf

def cl3Slice (i n : Nat) : List (BitVec 32) := (signCode_compute_l3_signed_leaf.drop i).take n

def cl3BlkPro     : List (BitVec 32) := cl3Slice 0 9
def cl3BlkAuth    : List (BitVec 32) := cl3Slice 9 11
def cl3BlkAuthNx  : List (BitVec 32) := cl3Slice 21 2
def cl3BlkChInit  : List (BitVec 32) := cl3Slice 23 3
def cl3BlkParity  : List (BitVec 32) := cl3Slice 26 2
def cl3BlkPrfPre  : List (BitVec 32) := cl3Slice 28 25
def cl3BlkPrfPost : List (BitVec 32) := cl3Slice 54 11
def cl3BlkOdd     : List (BitVec 32) := cl3Slice 65 4
def cl3BlkChPre1  : List (BitVec 32) := cl3Slice 69 11
def cl3BlkChPre2  : List (BitVec 32) := cl3Slice 81 4
def cl3BlkIdx1    : List (BitVec 32) := cl3Slice 86 4
def cl3BlkIdx2    : List (BitVec 32) := cl3Slice 90 3
def cl3BlkChNx    : List (BitVec 32) := cl3Slice 94 2
def cl3BlkEpi     : List (BitVec 32) := cl3Slice 96 6

shrincs_block cl3SymPro     := symRun {} cl3BlkPro 0x1000#64 12
shrincs_block cl3SymAuth    := symRun {} cl3BlkAuth 0x1000#64 14
shrincs_block cl3SymAuthNx  := symRun {} cl3BlkAuthNx 0x1000#64 4
shrincs_block cl3SymChInit  := symRun {} cl3BlkChInit 0x1000#64 6
shrincs_block cl3SymParity  := symRun {} cl3BlkParity 0x1000#64 4
shrincs_block cl3SymPrfPre  := symRun {} cl3BlkPrfPre 0x1000#64 30
shrincs_block cl3SymPrfPost := symRun {} cl3BlkPrfPost 0x1000#64 14
shrincs_block cl3SymOdd     := symRun {} cl3BlkOdd 0x1000#64 6
shrincs_block cl3SymChPre1  := symRun {} cl3BlkChPre1 0x1000#64 14
shrincs_block cl3SymChPre2  := symRun {} cl3BlkChPre2 0x1000#64 6
shrincs_block cl3SymIdx1    := symRun {} cl3BlkIdx1 0x1000#64 6
shrincs_block cl3SymIdx2    := symRun {} cl3BlkIdx2 0x1000#64 6
shrincs_block cl3SymChNx    := symRun {} cl3BlkChNx 0x1000#64 4
shrincs_block cl3SymEpi     := symRun {} cl3BlkEpi 0x1000#64 10

private theorem cl3IndepPro     : allPcIndep cl3BlkPro = true := rfl
private theorem cl3IndepAuth    : allPcIndep cl3BlkAuth = true := rfl
private theorem cl3IndepAuthNx  : allPcIndep cl3BlkAuthNx = true := rfl
private theorem cl3IndepChInit  : allPcIndep cl3BlkChInit = true := rfl
private theorem cl3IndepParity  : allPcIndep cl3BlkParity = true := rfl
private theorem cl3IndepPrfPre  : allPcIndep cl3BlkPrfPre = true := rfl
private theorem cl3IndepPrfPost : allPcIndep cl3BlkPrfPost = true := rfl
private theorem cl3IndepOdd     : allPcIndep cl3BlkOdd = true := rfl
private theorem cl3IndepChPre1  : allPcIndep cl3BlkChPre1 = true := rfl
private theorem cl3IndepChPre2  : allPcIndep cl3BlkChPre2 = true := rfl
private theorem cl3IndepIdx1    : allPcIndep cl3BlkIdx1 = true := rfl
private theorem cl3IndepIdx2    : allPcIndep cl3BlkIdx2 = true := rfl
private theorem cl3IndepChNx    : allPcIndep cl3BlkChNx = true := rfl
private theorem cl3IndepEpi     : allPcIndep cl3BlkEpi = true := rfl

private theorem cl3PresPro     : regFilePreserved [.x2, .x8, .x9, .x18] cl3SymPro.res.st.regs = true := rfl
private theorem cl3PresAuth    : regFilePreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16] cl3SymAuth.res.st.regs = true := rfl
private theorem cl3PresAuthNx  : regFilePreserved [.x9] cl3SymAuthNx.res.st.regs = true := rfl
private theorem cl3PresChInit  : regFilePreserved [.x9, .x18, .x17] cl3SymChInit.res.st.regs = true := rfl
private theorem cl3PresParity  : regFilePreserved [.x5] cl3SymParity.res.st.regs = true := rfl
private theorem cl3PresPrfPre  : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] cl3SymPrfPre.res.st.regs = true := rfl
private theorem cl3PresPrfPost : regFilePreserved [.x6, .x7, .x14, .x15, .x28] cl3SymPrfPost.res.st.regs = true := rfl
private theorem cl3PresOdd     : regFilePreserved [.x6, .x14, .x15] cl3SymOdd.res.st.regs = true := rfl
private theorem cl3PresChPre1  : regFilePreserved [.x5, .x7, .x10, .x11, .x16] cl3SymChPre1.res.st.regs = true := rfl
private theorem cl3PresChPre2  : regFilePreserved [.x12, .x13, .x17] cl3SymChPre2.res.st.regs = true := rfl
private theorem cl3PresIdx1    : regFilePreserved [.x5, .x10] cl3SymIdx1.res.st.regs = true := rfl
private theorem cl3PresIdx2    : regFilePreserved [.x6, .x10] cl3SymIdx2.res.st.regs = true := rfl
private theorem cl3PresChNx    : regFilePreserved [.x9] cl3SymChNx.res.st.regs = true := rfl
private theorem cl3PresEpi     : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19] cl3SymEpi.res.st.regs = true := rfl

private theorem cl3MemAuth    : cl3SymAuth.res.st.mem = [] := rfl
private theorem cl3MemAuthNx  : cl3SymAuthNx.res.st.mem = [] := rfl
private theorem cl3MemChInit  : cl3SymChInit.res.st.mem = [] := rfl
private theorem cl3MemParity  : cl3SymParity.res.st.mem = [] := rfl
private theorem cl3MemOdd     : cl3SymOdd.res.st.mem = [] := rfl
private theorem cl3MemChPre1  : cl3SymChPre1.res.st.mem = [] := rfl
private theorem cl3MemChPre2  : cl3SymChPre2.res.st.mem = [] := rfl
private theorem cl3MemIdx1    : cl3SymIdx1.res.st.mem = [] := rfl
private theorem cl3MemIdx2    : cl3SymIdx2.res.st.mem = [] := rfl
private theorem cl3MemChNx    : cl3SymChNx.res.st.mem = [] := rfl
private theorem cl3MemEpi     : cl3SymEpi.res.st.mem = [] := rfl

private theorem cl3_call_wsn1 :
    signCode_compute_l3_signed_leaf[20]? = some 0xdbdfe0ef#32 ∧
    decodeInstruction 0xdbdfe0ef#32 = some (.base (.JAL .x1 (-4676#21))) ∧
    cl3B + BitVec.ofNat 64 (4 * 20) + signExtend21 (-4676#21) = AutoLayout.SG_PC_write_sig_node := by
  refine ⟨rfl, rfl, by decide⟩

private theorem cl3_call_rc :
    signCode_compute_l3_signed_leaf[85]? = some 0xbddfe0ef#32 ∧
    decodeInstruction 0xbddfe0ef#32 = some (.base (.JAL .x1 (-5156#21))) ∧
    cl3B + BitVec.ofNat 64 (4 * 85) + signExtend21 (-5156#21) = AutoLayout.SG_PC_run_chain := by
  refine ⟨rfl, rfl, by decide⟩

private theorem cl3_call_wsn2 :
    signCode_compute_l3_signed_leaf[93]? = some 0xc99fe0ef#32 ∧
    decodeInstruction 0xc99fe0ef#32 = some (.base (.JAL .x1 (-4968#21))) ∧
    cl3B + BitVec.ofNat 64 (4 * 93) + signExtend21 (-4968#21) = AutoLayout.SG_PC_write_sig_node := by
  refine ⟨rfl, rfl, by decide⟩

/-- Registers clobbered by `compute_l3_signed_leaf` (caller-saved only; `sp, s0..s3` preserved). -/
def cl3Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Registers clobbered inside the body (includes `s1 = x9`, `s2 = x18` as loop counters). -/
private def cl3BodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Memory modified by `compute_l3_signed_leaf`: `HBUF` (64B), `HOUT` (32B), `PAIRBUF` (16B),
    `NARR` (`[0x3000, 0x46a0)`), and the 48-byte stack frame. -/
def cl3Mem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10), (0x3000, 0x46a0), (sp.toNat - 48, sp.toNat)]

private def cl3BodyMem : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10), (0x3000, 0x46a0)]

/-! ### 2. Auth-path copy loop (`w[9..23)`, 9 iterations) -/

private theorem t3_addr_eval (leaf d : Nat) (hlf : leaf < 512) (hd : d < 9) :
    ((((BitVec.ofNat 64 leaf >>> ((BitVec.ofNat 64 d).toNat % 64)) ^^^ 1#64) <<< ((5#64 : Word).toNat % 64)) +
      (BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64))) + 0x20000#64 =
      t3Slot d ((leaf / 2 ^ d) ^^^ 1) := by
  have hsh : (BitVec.ofNat 64 d).toNat % 64 = d := by rw [bv_ofNat_toNat_small (by omega)]; omega
  have hdiv : leaf / 2 ^ d < 2 ^ (9 - d) := by
    have : 512 = 2 ^ (9 - d) * 2 ^ d := by rw [← Nat.pow_add, show 9 - d + d = 9 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2 (by omega)
  have hxor : (leaf / 2 ^ d) ^^^ 1 < 2 ^ (9 - d) :=
    Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
  have h2pow : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d ≤ 9 by omega)
  have hshr : BitVec.ofNat 64 leaf >>> d = BitVec.ofNat 64 (leaf / 2 ^ d) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hxorbv : BitVec.ofNat 64 (leaf / 2 ^ d) ^^^ 1#64 = BitVec.ofNat 64 ((leaf / 2 ^ d) ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_xor]
  rw [hsh, hshr, hxorbv,
      show (5#64 : Word).toNat % 64 = 5 from rfl, show (14#64 : Word).toNat % 64 = 14 from rfl,
      bv_ofNat_shl, bv_ofNat_shl, bv_ofNat_add, show (0x20000#64 : Word) = BitVec.ofNat 64 0x20000 from rfl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq; unfold t3Slot ADDR_T3; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem cl3AuthStep_spec (t3 : Nat → Nat → Node) (leaf d : Nat)
    (hlf : leaf < 512) (hd : d < 9)
    (s : MachineState) (hpc : s.pc = cl3B + BitVec.ofNat 64 (4 * 9))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 leaf)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 d)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 9)
    (ht3 : T3TableAt t3 s) :
    ∃ t, Steps signImage s 21 21 t ∧
      t.pc = (if d + 1 < 9 then cl3B + BitVec.ofNat 64 (4 * 9) else cl3B + BitVec.ofNat 64 (4 * 23)) ∧
      t.getReg .x9 = BitVec.ofNat 64 (d + 1) ∧
      NarrAt t (172 + d) (t3 d ((leaf / 2 ^ d) ^^^ 1)) ∧
      NarrSlotEqExcept (fun j => j = 172 + d) s t ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x14, .x15, .x16] s t ∧
      MemEqOutside [(0x3000, 0x46a0)] s t := by
  have hsubA : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 9)) cl3BlkAuth := CodeAt.sub codeAt_cl3 9 11 (by decide)
  have hsubNx : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 21)) cl3BlkAuthNx := CodeAt.sub codeAt_cl3 21 2 (by decide)
  have hdiv : leaf / 2 ^ d < 2 ^ (9 - d) := by
    have : 512 = 2 ^ (9 - d) * 2 ^ d := by rw [← Nat.pow_add, show 9 - d + d = 9 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).2 (by omega)
  have hxor : (leaf / 2 ^ d) ^^^ 1 < 2 ^ (9 - d) :=
    Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
  set idx := (leaf / 2 ^ d) ^^^ 1
  have hslot := t3_addr_eval leaf d hlf hd
  have hslot8 : ((BitVec.ofNat 64 leaf >>> ((BitVec.ofNat 64 d).toNat % 64) ^^^ 1#64) <<< ((5#64 : Word).toNat % 64) +
      BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64) + 131080#64) = t3Slot d idx + 8#64 := by
    rw [← hslot]; bv_omega
  have hslot16 : ((BitVec.ofNat 64 leaf >>> ((BitVec.ofNat 64 d).toNat % 64) ^^^ 1#64) <<< ((5#64 : Word).toNat % 64) +
      BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64) + 131088#64) = t3Slot d idx + 16#64 := by
    rw [← hslot]; bv_omega
  have hoblA : cl3SymAuth.res.obligs s := by
    simp only [Result.obligs, cl3SymAuth.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs0, hs1, BitVec.add_zero]
    rw [hslot, hslot8, hslot16]
    exact ⟨t3Slot_valid d idx hd hxor 16 (by decide) (by decide),
           t3Slot_valid d idx hd hxor 8 (by decide) (by decide),
           by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using t3Slot_valid d idx hd hxor 0 (by decide) (by decide)⟩
  have hstA := symRun_reloc cl3SymAuth cl3IndepAuth hsubA s hpc hoblA
  set s1 := cl3SymAuth.res.st.toState s (cl3SymAuth.res.pc.eval s + (cl3B + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16] s s1 := SymState.regsPreserved cl3PresAuth s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cl3MemAuth s _
  have hpc1 : s1.pc = cl3B + BitVec.ofNat 64 (4 * 20) := by
    simp only [s1, SymState.toState_pc, cl3SymAuth.res, E.eval]; exact bv_reloc_idx cl3B 9 11
  obtain ⟨ht0, ht8, ht16⟩ := ht3 d hd idx hxor
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (172 + d) := by
    simp only [s1, SymState.toState_getReg, cl3SymAuth.res, RegFile.get, E.eval, BinOp.eval, hs1]
    rw [show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, bv_ofNat_add]; congr 1; omega
  have hs1_14 : s1.getReg .x14 = nodeLo0 (t3 d idx) := by
    simp only [s1, SymState.toState_getReg, cl3SymAuth.res, RegFile.get, E.eval, BinOp.eval, hs0, hs1, BitVec.add_zero]
    rw [hslot]; exact ht0
  have hs1_15 : s1.getReg .x15 = nodeLo1 (t3 d idx) := by
    simp only [s1, SymState.toState_getReg, cl3SymAuth.res, RegFile.get, E.eval, BinOp.eval, hs0, hs1]
    rw [hslot8]; exact ht8
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (t3 d idx)) := by
    simp only [s1, SymState.toState_getReg, cl3SymAuth.res, RegFile.get, E.eval, BinOp.eval, hs0, hs1]
    rw [hslot16]; exact ht16
  have hjal := Steps.of_jal_ra_code codeAt_cl3 20 0xdbdfe0ef#32 (-4676#21) cl3_call_wsn1.1 cl3_call_wsn1.2.1
    (cl3B + BitVec.ofNat 64 (4 * 21)) AutoLayout.SG_PC_write_sig_node (by decide) cl3_call_wsn1.2.2 s1 hpc1
  set s2 := (s1.setReg .x1 (cl3B + BitVec.ofNat 64 (4 * 21))).setPC AutoLayout.SG_PC_write_sig_node
  have hpc2 : s2.pc = AutoLayout.SG_PC_write_sig_node := rfl
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 (172 + d) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs1_10
  obtain ⟨s3, hstW, hpc3_raw, hw0, hw8, hw16, hwoth, hregW⟩ :=
    writeSigNode_spec codeAt_writeSigNode_sign s2 hpc2 (172 + d) (by unfold N_NARR; omega) hs2_10
  have hpc3 : s3.pc = cl3B + BitVec.ofNat 64 (4 * 21) := by
    rw [hpc3_raw]; change (cl3B + BitVec.ofNat 64 (4 * 21)) &&& ~~~1#64 = _; decide
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 d := by
    rw [hregW .x9 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x9 (by decide), hs1]
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 9 := by
    rw [hregW .x18 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x18 (by decide), hs2]
  have hstNx := symRun_reloc cl3SymAuthNx cl3IndepAuthNx hsubNx s3 hpc3 trivial
  set s4 := cl3SymAuthNx.res.st.toState s3 (cl3SymAuthNx.res.pc.eval s3 + (cl3B + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hreg4 : RegsPreserved [.x9] s3 s4 := SymState.regsPreserved cl3PresAuthNx s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil cl3MemAuthNx s3 _
  have hpc4 : s4.pc = (if d + 1 < 9 then cl3B + BitVec.ofNat 64 (4 * 9) else cl3B + BitVec.ofNat 64 (4 * 23)) := by
    simp only [s4, SymState.toState_pc, cl3SymAuthNx.res, E.eval, BinOp.eval, CmpOp.eval, hs3_9, hs3_18]
    have hlt : BitVec.slt (BitVec.ofNat 64 d + 1#64) (BitVec.ofNat 64 9) = decide (d + 1 < 9) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact bv_ofNat_slt_small (by omega) (by decide)
    rw [hlt]; by_cases hd' : d + 1 < 9 <;> simp only [hd', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> (unfold cl3B; decide)
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (d + 1) := by
    simp only [s4, SymState.toState_getReg, cl3SymAuthNx.res, RegFile.get, E.eval, BinOp.eval, hs3_9]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hs2_14 : s2.getReg .x14 = nodeLo0 (t3 d idx) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs1_14
  have hs2_15 : s2.getReg .x15 = nodeLo1 (t3 d idx) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs1_15
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (t3 d idx)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs1_16
  have hmem_s4 : ∀ a, a ≠ narrW (172 + d) 0 → a ≠ narrW (172 + d) 8 → a ≠ narrW (172 + d) 16 →
      s4.getMem a = s.getMem a := fun a h0 h8 h16 => by
    rw [hmem4, hwoth a h0 h8 h16]; exact hmem1 a
  refine ⟨s4, Steps.of_eq (((hstA.trans hjal).trans hstW).trans hstNx) rfl rfl, hpc4, hs4_9,
    ⟨by rw [hmem4, hw0, hs2_14], by rw [hmem4, hw8, hs2_15], by rw [hmem4, hw16, hs2_16]⟩,
    fun j hj hne => ⟨hmem_s4 _ (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne)),
                     hmem_s4 _ (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne)),
                     hmem_s4 _ (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))
                               (narrW_ne hj (by unfold N_NARR; omega) (by decide) (by decide) (Or.inl hne))⟩,
    ?_, fun a ha => by
      have h1 := ha (0x3000, 0x46a0) (by simp)
      refine hmem_s4 a ?_ ?_ ?_ <;> (intro heq; rw [heq, Base.narrW_toNat (by unfold N_NARR; omega) (by decide)] at h1; omega)⟩
  · intro r hr
    have h9 : r ≠ .x9 := fun h => hr (by subst h; decide)
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hreg4 r (by simp [h9]),
        hregW r (by intro h; apply hr; simp [writeSigNodeClob] at h; rcases h with rfl|rfl|rfl <;> decide),
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
        hreg1 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]

private theorem cl3AuthLoop_spec (t3 : Nat → Nat → Node) (leaf : Nat) (hlf : leaf < 512) :
    ∀ rem d (s : MachineState), rem + d = 9 →
    s.pc = (if rem = 0 then cl3B + BitVec.ofNat 64 (4 * 23) else cl3B + BitVec.ofNat 64 (4 * 9)) →
    s.getReg .x8 = BitVec.ofNat 64 leaf →
    s.getReg .x9 = BitVec.ofNat 64 d →
    s.getReg .x18 = BitVec.ofNat 64 9 →
    T3TableAt t3 s →
    ∃ t, Steps signImage s (21 * rem) (21 * rem) t ∧
      t.pc = cl3B + BitVec.ofNat 64 (4 * 23) ∧
      (∀ i, d ≤ i → i < 9 → NarrAt t (172 + i) (t3 i ((leaf / 2 ^ i) ^^^ 1))) ∧
      NarrSlotEqExcept (fun j => ∃ i, d ≤ i ∧ i < 9 ∧ j = 172 + i) s t ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x14, .x15, .x16] s t ∧
      MemEqOutside [(0x3000, 0x46a0)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro d s _ hpc _ _ _ _
    exact ⟨s, Steps.refl s, by simpa using hpc, fun i hi1 hi2 => by omega,
      fun _ _ _ => ⟨rfl, rfl, rfl⟩, RegsPreserved.refl _ s, MemEqOutside.refl _ s⟩
  | succ rem ih =>
    intro d s hsum hpc hs0 hs1 hs2 ht3
    rw [if_neg (by omega)] at hpc
    obtain ⟨s1, hst1, hpc1, hs1_9, hna1, hneq1, hreg1, hmem1⟩ :=
      cl3AuthStep_spec t3 leaf d hlf (by omega) s hpc hs0 hs1 hs2 ht3
    have hpc1' : s1.pc = (if rem = 0 then cl3B + BitVec.ofNat 64 (4 * 23) else cl3B + BitVec.ofNat 64 (4 * 9)) := by
      rw [hpc1]; by_cases hrem : rem = 0 <;> simp [hrem, show d + 1 < 9 ↔ rem ≠ 0 by omega]
    have ht3_1 : T3TableAt t3 s1 := ht3.of_memEqOutside hmem1 (by decide)
    obtain ⟨t, hst2, hpct, hnat, hneq2, hreg2, hmem2⟩ :=
      ih (d + 1) s1 (by omega) hpc1' ((hreg1 .x8 (by decide)).trans hs0) hs1_9 ((hreg1 .x18 (by decide)).trans hs2) ht3_1
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), hpct, fun i hi1 hi2 => ?_,
      fun j hj hnot => ?_, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2⟩
    · by_cases hid : i = d
      · subst hid
        have hn := hneq2 (172 + i) (by unfold N_NARR; omega) (by rintro ⟨k, hk1, _, hkeq⟩; omega)
        exact ⟨hn.1.trans hna1.1, hn.2.1.trans hna1.2.1, hn.2.2.trans hna1.2.2⟩
      · exact hnat i (by omega) hi2
    · have h2 := hneq2 j hj (fun ⟨i, hi1, hi2, heq⟩ => hnot ⟨i, by omega, hi2, heq⟩)
      have h1 := hneq1 j hj (fun heq => hnot ⟨d, le_rfl, by omega, heq⟩)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ### 3. Chain loop (`w[26..96)`, 11 pairs = 22 chains, `leafSkipM`) -/

private theorem cl3PrfStep_spec (skSeed : BitVec 128) (leaf pair : Nat)
    (hlf : leaf < 512) (hpair : pair < 11)
    (s : MachineState) (hpc : s.pc = cl3B + BitVec.ofNat 64 (4 * 26))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 leaf)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (hQuery (wirePrfHt 3 0 leaf pair skSeed)) 40
      (fun t ans cost =>
        t.pc = cl3B + BitVec.ofNat 64 (4 * 69) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_PAIRBUF = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_PAIRBUF + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost.steps ≤ 40 ∧ cost.cycles ≤ 40 + ORACLE_QUERY_RISCV_CYCLES) := by
  have hsubPar : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 26)) cl3BlkParity := CodeAt.sub codeAt_cl3 26 2 (by decide)
  have hsubPre : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 28)) cl3BlkPrfPre := CodeAt.sub codeAt_cl3 28 25 (by decide)
  have hsubPost : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 54)) cl3BlkPrfPost := CodeAt.sub codeAt_cl3 54 11 (by decide)
  have hstPar := symRun_reloc cl3SymParity cl3IndepParity hsubPar s hpc trivial
  set s1 := cl3SymParity.res.st.toState s (cl3SymParity.res.pc.eval s + (cl3B + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved cl3PresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cl3MemParity s _
  have hpc1 : s1.pc = cl3B + BitVec.ofNat 64 (4 * 28) := by
    simp only [s1, SymState.toState_pc, cl3SymParity.res, E.eval, BinOp.eval, CmpOp.eval, hs1]
    have hev : BitVec.ofNat 64 (2 * pair) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
      show (2 * pair) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
    rw [hev]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx cl3B 26 2
  have hoblPre : cl3SymPrfPre.res.obligs s1 := by simp [Result.obligs, cl3SymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPre := symRun_reloc cl3SymPrfPre cl3IndepPrfPre hsubPre s1 hpc1 hoblPre
  set s2 := cl3SymPrfPre.res.st.toState s1 (cl3SymPrfPre.res.pc.eval s1 + (cl3B + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
  have hreg2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 := SymState.regsPreserved cl3PresPrfPre s1 _
  have hmem2 : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [cl3SymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hpc2 : s2.pc = cl3B + BitVec.ofNat 64 (4 * 53) := by
    simp only [s2, SymState.toState_pc, cl3SymPrfPre.res, E.eval]; exact bv_reloc_idx cl3B 28 25
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 leaf := (hreg1 .x8 (by decide)).trans hs0
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (2 * pair) := (hreg1 .x9 (by decide)).trans hs1
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, cl3SymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, cl3SymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, cl3SymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, cl3SymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc : fetch signImage s2 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_cl3 53 0x00000073#32 rfl s2 hpc2, decode_ecall]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s2 = wirePrfHt 3 0 leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 (by decide) hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [s2, SymState.toState_getMem, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
        hs1_8, hs1_9, BitVec.add_zero]
      have hsr : BitVec.ofNat 64 (2 * pair) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 pair := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      rw [hsr]
      exact packHdr0_prfHt 3 leaf pair (by decide) (by omega) (by omega)
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem1, hsk0]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hmem1, hsk1]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s2, cl3SymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then (Steps.of_eq (hstPar.trans hstPre) rfl rfl : Steps signImage s 27 27 s2)
    (SimRun.of_hash hfEc hs2_5 hval hq)
  refine (SimRun.then_steps (k := 11) (cyc := 11)
    (f := fun s3 => cl3SymPrfPost.res.st.toState s3 (cl3SymPrfPost.res.pc.eval s3 + (cl3B + BitVec.ofNat 64 (4 * 54) - 0x1000#64)))
    hPreHash (fun s3 ans _ ⟨_, ⟨hs3_eq, _⟩, _, _⟩ _ => by
      subst hs3_eq
      have hpc3 : (writeHash s2 ans).pc = cl3B + BitVec.ofNat 64 (4 * 54) := by
        rw [writeHash_pc, hpc2]; bv_omega
      have hoblP : cl3SymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, cl3SymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      exact Steps.of_eq (symRun_reloc cl3SymPrfPost cl3IndepPrfPost hsubPost _ hpc3 hoblP) rfl rfl)).conseq
    (m₂ := 40) (by omega) ?_
  rintro t ans c ⟨s3, c1, ⟨c0, ⟨hs3_eq, hc0_eq⟩, _, hc1_eq⟩, _, ht_eq, hc_eq⟩ _
  subst hs3_eq; subst hc0_eq; subst ht_eq; subst hc1_eq; subst hc_eq
  set sH := writeHash s2 ans
  set s4 := cl3SymPrfPost.res.st.toState sH (cl3SymPrfPost.res.pc.eval sH + (cl3B + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
  have hw := writeHash_getMem_words s2 ans; rw [hs2_12] at hw
  have hw0 : sH.getMem 4608#64 = ans.extractLsb' 0 64 := hw.1
  have hw1 : sH.getMem 4616#64 = ans.extractLsb' 64 64 := by rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide]; exact hw.2.1
  have hw2 : sH.getMem 4624#64 = ans.extractLsb' 128 64 := by rw [show (4624#64 : Word) = ADDR_HOUT + 16#64 by decide]; exact hw.2.2.1
  have hw3 : sH.getMem 4632#64 = ans.extractLsb' 192 64 := by rw [show (4632#64 : Word) = ADDR_HOUT + 24#64 by decide]; exact hw.2.2.2
  have hreg4 : RegsPreserved [.x6, .x7, .x14, .x15, .x28] sH s4 := SymState.regsPreserved cl3PresPrfPost sH _
  have hmem4 : MemEqOutside [(0x2a00, 0x2a10)] sH s4 := by
    apply SymState.memEqOutside sH _
    intro kv hkv a ha; have h1 := ha (0x2a00, 0x2a10) (by simp)
    simp only [cl3SymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl|rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hblk : (wirePrfHt 3 0 leaf pair skSeed).blocks = 1 := rfl
  refine ⟨by simp only [s4, SymState.toState_pc, cl3SymPrfPost.res, E.eval]; exact bv_reloc_idx cl3B 54 15,
    by simp [s4, SymState.toState_getReg, cl3SymPrfPost.res, RegFile.get, E.eval, hw0, nodeLo0_seedNode_lo],
    by simp [s4, SymState.toState_getReg, cl3SymPrfPost.res, RegFile.get, E.eval, hw1, nodeLo1_seedNode_lo],
    by simp [s4, SymState.toState_getMem, cl3SymPrfPost.res, memEval, Addr.eval, E.eval, hw2, nodeLo0_seedNode_hi, ADDR_PAIRBUF],
    by simp [s4, SymState.toState_getMem, cl3SymPrfPost.res, memEval, Addr.eval, E.eval, hw3, nodeLo1_seedNode_hi, ADDR_PAIRBUF],
    ((hreg1.trans hreg2 (by decide) (fun _ h => h)).trans (writeHash_regsPreserved [] s2 ans) (fun _ h => h) (by simp)).trans hreg4 (by decide) (by decide),
    fun a ha => by
      have h1 := ha (0x1000, 0x1040) (by simp); have h2 := ha (0x1200, 0x1220) (by simp); have h3 := ha (0x2a00, 0x2a10) (by simp)
      rw [hmem4 a (fun r hr => by simp at hr; rw [hr]; exact h3),
          writeHash_getMem_ne s2 ans a (by rw [hs2_12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs2_12]; intro heq; rw [heq] at h2; simp [ADDR_HOUT] at h2),
          hmem2 a (fun r hr => by simp at hr; rw [hr]; exact h1), hmem1],
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hblk]; omega⟩

private theorem cl3OddStep_spec (nd : Node) (pair : Nat) (hpair : pair < 11)
    (s : MachineState) (hpc : s.pc = cl3B + BitVec.ofNat 64 (4 * 26))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (2 * pair + 1))
    (hpb0 : s.getMem ADDR_PAIRBUF = nodeLo0 nd)
    (hpb1 : s.getMem (ADDR_PAIRBUF + 8#64) = nodeLo1 nd) :
    ∃ t, Steps signImage s 6 6 t ∧
      t.pc = cl3B + BitVec.ofNat 64 (4 * 69) ∧
      t.getReg .x14 = nodeLo0 nd ∧ t.getReg .x15 = nodeLo1 nd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 26)) cl3BlkParity := CodeAt.sub codeAt_cl3 26 2 (by decide)
  have hsubOdd : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 65)) cl3BlkOdd := CodeAt.sub codeAt_cl3 65 4 (by decide)
  have hstPar := symRun_reloc cl3SymParity cl3IndepParity hsubPar s hpc trivial
  set s1 := cl3SymParity.res.st.toState s (cl3SymParity.res.pc.eval s + (cl3B + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved cl3PresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cl3MemParity s _
  have hpc1 : s1.pc = cl3B + BitVec.ofNat 64 (4 * 65) := by
    simp only [s1, SymState.toState_pc, cl3SymParity.res, E.eval, BinOp.eval, CmpOp.eval, hs1]
    have hodd : BitVec.ofNat 64 (2 * pair + 1) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]; simp
    rw [hodd]; unfold cl3B; decide
  have hoblOdd : cl3SymOdd.res.obligs s1 := by simp [Result.obligs, cl3SymOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstOdd := symRun_reloc cl3SymOdd cl3IndepOdd hsubOdd s1 hpc1 hoblOdd
  set s2 := cl3SymOdd.res.st.toState s1 (cl3SymOdd.res.pc.eval s1 + (cl3B + BitVec.ofNat 64 (4 * 65) - 0x1000#64))
  have hreg2 : RegsPreserved [.x6, .x14, .x15] s1 s2 := SymState.regsPreserved cl3PresOdd s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil cl3MemOdd s1 _
  refine ⟨s2, Steps.of_eq (hstPar.trans hstOdd) rfl rfl,
    by simp only [s2, SymState.toState_pc, cl3SymOdd.res, E.eval]; exact bv_reloc_idx cl3B 65 4,
    by simp only [s2, SymState.toState_getReg, cl3SymOdd.res, RegFile.get, E.eval, BinOp.eval, hmem1]; exact hpb0,
    by simp only [s2, SymState.toState_getReg, cl3SymOdd.res, RegFile.get, E.eval, BinOp.eval, hmem1]; exact hpb1,
    hreg1.trans hreg2 (by decide) (by decide), fun a => (hmem2 a).trans (hmem1 a)⟩

private theorem cl3ChainStep_spec (leaf ci s1Idx : Nat) (vf : Nat → Nat) (sd : BitVec 128)
    (hlf : leaf < 512) (hci : ci < 22) (hs1lt : s1Idx < 22) (hvf : vf ci ≤ 42)
    (s : MachineState) (hpc : s.pc = cl3B + BitVec.ofNat 64 (4 * 69))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 leaf)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 ci)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 22)
    (ha4 : s.getReg .x14 = nodeLo0 (seedNode sd))
    (ha5 : s.getReg .x15 = nodeLo1 (seedNode sd))
    (hvbuf : s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = BitVec.ofNat 8 (vf ci))
    (hs1m : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx) :
    SimRun signImage s (chainM 3 0 leaf ci 0 (42 - vf ci) (seedNode sd)) (50 + 26 * 42)
      (fun t mid cost =>
        t.pc = (if ci + 1 < 22 then cl3B + BitVec.ofNat 64 (4 * 26) else cl3B + BitVec.ofNat 64 (4 * 96)) ∧
        t.getReg .x9 = BitVec.ofNat 64 (ci + 1) ∧
        NarrAt t (chainIdxNat 3 120 s1Idx ci) mid ∧
        NarrSlotEqExcept (fun j => j = chainIdxNat 3 120 s1Idx ci) s t ∧
        RegsPreserved cl3BodyClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x3000, 0x46a0)] s t ∧
        cost.steps ≤ 50 + 26 * 42 ∧
        cost.cycles ≤ 50 + (28 + ORACLE_QUERY_RISCV_CYCLES) * 42) := by
  have hsubP1 : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 69)) cl3BlkChPre1 := CodeAt.sub codeAt_cl3 69 11 (by decide)
  have hsubP2 : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 81)) cl3BlkChPre2 := CodeAt.sub codeAt_cl3 81 4 (by decide)
  have hsubI1 : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 86)) cl3BlkIdx1 := CodeAt.sub codeAt_cl3 86 4 (by decide)
  have hsubI2 : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 90)) cl3BlkIdx2 := CodeAt.sub codeAt_cl3 90 3 (by decide)
  have hsubNx : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 94)) cl3BlkChNx := CodeAt.sub codeAt_cl3 94 2 (by decide)
  -- 1. `w[69..80)` + `w[80]` (`lbu`) + `w[81..85)` + `jal run_chain` (`w[85]`)
  have hst1 := symRun_reloc cl3SymChPre1 cl3IndepChPre1 hsubP1 s hpc trivial
  set s1 := cl3SymChPre1.res.st.toState s (cl3SymChPre1.res.pc.eval s + (cl3B + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x7, .x10, .x11, .x16] s s1 := SymState.regsPreserved cl3PresChPre1 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil cl3MemChPre1 s _
  have hpc1 : s1.pc = cl3B + BitVec.ofNat 64 (4 * 80) := by
    simp only [s1, SymState.toState_pc, cl3SymChPre1.res, E.eval]; exact bv_reloc_idx cl3B 69 11
  have hs1_5 : s1.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [s1, SymState.toState_getReg, cl3SymChPre1.res, RegFile.get, E.eval, BinOp.eval, hs1, ADDR_DIGITS]; bv_omega
  have hflbu : fetch signImage s1 = some (.base (.LBU .x6 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_cl3 80 0x0002c303#32 rfl s1 hpc1, decode_lbu_x6_x5_0]
  have hvlbu : accessValid (s1.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact accessValid_of_nat _ 1 (by simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega) (Nat.mod_one _)
  have hstLbu := Steps.of_lbu hflbu hvlbu
  set s2 := (s1.setReg .x6 (BitVec.zeroExtend 64 (s1.getByte (s1.getReg .x5 + signExtend12 0#12)))).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = cl3B + BitVec.ofNat 64 (4 * 81) := by
    change s1.pc + 4#64 = _; rw [hpc1]; bv_omega
  have hs2_6 : s2.getReg .x6 = BitVec.ofNat 64 (vf ci) := by
    change BitVec.zeroExtend 64 (s1.getByte (s1.getReg .x5 + signExtend12 0#12)) = _
    rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hgb : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      unfold MachineState.getByte; rw [hmem1]
    rw [hgb, hvbuf]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hstP2 := symRun_reloc cl3SymChPre2 cl3IndepChPre2 hsubP2 s2 hpc2 trivial
  set s3 := cl3SymChPre2.res.st.toState s2 (cl3SymChPre2.res.pc.eval s2 + (cl3B + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
  have hreg3 : RegsPreserved [.x12, .x13, .x17] s2 s3 := SymState.regsPreserved cl3PresChPre2 s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil cl3MemChPre2 s2 _
  have hpc3 : s3.pc = cl3B + BitVec.ofNat 64 (4 * 85) := by
    simp only [s3, SymState.toState_pc, cl3SymChPre2.res, E.eval]; exact bv_reloc_idx cl3B 81 4
  have hjalRC := Steps.of_jal_ra_code codeAt_cl3 85 0xbddfe0ef#32 (-5156#21) cl3_call_rc.1 cl3_call_rc.2.1
    (cl3B + BitVec.ofNat 64 (4 * 86)) AutoLayout.SG_PC_run_chain (by decide) cl3_call_rc.2.2 s3 hpc3
  set s4 := (s3.setReg .x1 (cl3B + BitVec.ofNat 64 (4 * 86))).setPC AutoLayout.SG_PC_run_chain
  have hpc4 : s4.pc = AutoLayout.SG_PC_run_chain := rfl
  have hs4_10 : s4.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg3 .x10 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, cl3SymChPre1.res, RegFile.get, E.eval, BinOp.eval, hs0, hs1]
    unfold packHdr0 TAG_CIRCUIT KIND_F_HT
    simp only [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    have h0 : (12288#64 : Word) = BitVec.ofNat 64 (3 * 2 ^ 12) := rfl
    rw [h0, bv_or_shift_eq_add (k := 16) (by decide) (by decide) (by omega),
        bv_or_shift_eq_add (k := 28) (by omega) (by decide) (by omega)]
    apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (by decide : 0 < 16), Nat.mod_eq_of_lt (by decide : 3 < 16),
      Nat.mod_eq_of_lt (by omega : leaf < 4096), Nat.mod_eq_of_lt (by omega : ci < 32)]; omega
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 0 := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg3 .x11 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s1, cl3SymChPre1.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 0 := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s3, cl3SymChPre2.res, RegFile.get, E.eval]
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 (42 - vf ci) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s3, SymState.toState_getReg, cl3SymChPre2.res, RegFile.get, E.eval, BinOp.eval, hs2_6]
    rw [show (42#64 : Word) = BitVec.ofNat 64 42 from rfl]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega),
        bv_ofNat_toNat_small (by omega)]; omega
  have hs4_14 : s4.getReg .x14 = nodeLo0 (seedNode sd) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg3 .x14 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x14 (by decide), ha4]
  have hs4_15 : s4.getReg .x15 = nodeLo1 (seedNode sd) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg3 .x15 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x15 (by decide), ha5]
  have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (seedNode sd)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg3 .x16 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s1, cl3SymChPre1.res, RegFile.get, E.eval, nodeHiBit_seedNode]
  have hs4_17 : s4.getReg .x17 = BitVec.ofNat 64 1 := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s3, cl3SymChPre2.res, RegFile.get, E.eval]
  have hrc := runChain_spec codeAt_runChain_sign KIND_F_HT 3 0 leaf ci 1 0 (42 - vf ci) (seedNode sd)
    (by decide) (by decide) (by omega) (by omega) (by decide) (by omega) s4 hpc4
    hs4_10 hs4_11 hs4_12 hs4_13 hs4_14 hs4_15 hs4_16 hs4_17
  rw [chainWireM_F] at hrc
  have hst04 : Steps signImage s 17 17 s4 := Steps.of_eq (((hst1.trans hstLbu).trans hstP2).trans hjalRC) rfl rfl
  have hmem04 : ∀ a, s4.getMem a = s.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3,
        MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hreg04 : RegsPreserved cl3BodyClob s s4 := fun r hr => by
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    have h6 : r ≠ .x6 := fun h => hr (by subst h; decide)
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
        hreg3 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl <;> decide),
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6),
        hreg1 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)]
  -- 2. Post-chain: compute `chainIdxNat 3 120 s1Idx ci`, `call write_sig_node`, `s1 += 1; blt`
  set idx := chainIdxNat 3 120 s1Idx ci
  have hidx_lt : idx < N_NARR := by unfold idx chainIdxNat N_NARR; split_ifs <;> omega
  have hpost : ∀ (s5 : MachineState) (mid : Node),
      s5.pc = cl3B + BitVec.ofNat 64 (4 * 86) →
      s5.getReg .x9 = BitVec.ofNat 64 ci → s5.getReg .x18 = BitVec.ofNat 64 22 →
      s5.getReg .x14 = nodeLo0 mid → s5.getReg .x15 = nodeLo1 mid →
      s5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) →
      s5.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx →
      ∃ k t, Steps signImage s5 k k t ∧ k ≤ 18 ∧
        t.pc = (if ci + 1 < 22 then cl3B + BitVec.ofNat 64 (4 * 26) else cl3B + BitVec.ofNat 64 (4 * 96)) ∧
        t.getReg .x9 = BitVec.ofNat 64 (ci + 1) ∧
        NarrAt t idx mid ∧
        NarrSlotEqExcept (fun j => j = idx) s5 t ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10] s5 t ∧
        MemEqOutside [(0x3000, 0x46a0)] s5 t := by
    intro s5 mid hpc5 hs5_9 hs5_18 hs5_14 hs5_15 hs5_16 hs5_s1
    have hoblI1 : cl3SymIdx1.res.obligs s5 := by simp [Result.obligs, cl3SymIdx1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have hstI1 := symRun_reloc cl3SymIdx1 cl3IndepIdx1 hsubI1 s5 hpc5 hoblI1
    set s6 := cl3SymIdx1.res.st.toState s5 (cl3SymIdx1.res.pc.eval s5 + (cl3B + BitVec.ofNat 64 (4 * 86) - 0x1000#64))
    have hreg6 : RegsPreserved [.x5, .x10] s5 s6 := SymState.regsPreserved cl3PresIdx1 s5 _
    have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil cl3MemIdx1 s5 _
    have hs6_5 : s6.getReg .x5 = BitVec.ofNat 64 s1Idx := by
      simp only [s6, SymState.toState_getReg, cl3SymIdx1.res, RegFile.get, E.eval, BinOp.eval]
      exact hs5_s1
    have hs6_10 : s6.getReg .x10 = 11#64 := by simp [s6, cl3SymIdx1.res, RegFile.get, E.eval]
    have hs5_s1' : s5.getMem 4992#64 = BitVec.ofNat 64 s1Idx := hs5_s1
    have hmid : ∃ k1 s7, Steps signImage s6 k1 k1 s7 ∧ k1 ≤ 3 ∧
        s7.pc = cl3B + BitVec.ofNat 64 (4 * 93) ∧
        s7.getReg .x10 = BitVec.ofNat 64 idx ∧
        RegsPreserved [.x6, .x10] s6 s7 ∧ (∀ a, s7.getMem a = s6.getMem a) := by
      by_cases heq : ci = s1Idx
      · have hpc6 : s6.pc = cl3B + BitVec.ofNat 64 (4 * 93) := by
          simp only [s6, SymState.toState_pc, cl3SymIdx1.res, E.eval, BinOp.eval, CmpOp.eval, hs5_9, hs5_s1', heq, beq_self_eq_true, ↓reduceIte]
          unfold cl3B; decide
        refine ⟨0, s6, Steps.refl s6, by omega, hpc6, ?_, RegsPreserved.refl _ s6, fun _ => rfl⟩
        rw [hs6_10]; unfold idx chainIdxNat; rw [if_pos heq]
      · have hne : (BitVec.ofNat 64 ci == BitVec.ofNat 64 s1Idx) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; exact heq (by have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; exact this)
        have hpc6 : s6.pc = cl3B + BitVec.ofNat 64 (4 * 90) := by
          simp only [s6, SymState.toState_pc, cl3SymIdx1.res, E.eval, BinOp.eval, CmpOp.eval, hs5_9, hs5_s1', hne, Bool.false_eq_true, ↓reduceIte]
          unfold cl3B; decide
        have hstI2 := symRun_reloc cl3SymIdx2 cl3IndepIdx2 hsubI2 s6 hpc6 trivial
        set s7 := cl3SymIdx2.res.st.toState s6 (cl3SymIdx2.res.pc.eval s6 + (cl3B + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
        have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 ci := (hreg6 .x9 (by decide)).trans hs5_9
        refine ⟨3, s7, Steps.of_eq hstI2 rfl rfl, by omega,
          by simp only [s7, SymState.toState_pc, cl3SymIdx2.res, E.eval]; exact bv_reloc_idx cl3B 90 3, ?_,
          SymState.regsPreserved cl3PresIdx2 s6 _, SymState.memEq_of_nil cl3MemIdx2 s6 _⟩
        simp only [s7, SymState.toState_getReg, cl3SymIdx2.res, RegFile.get, E.eval, BinOp.eval, hs6_5, hs6_9]
        have hlt : BitVec.ult (BitVec.ofNat 64 s1Idx) (BitVec.ofNat 64 ci) = decide (s1Idx < ci) := by
          unfold BitVec.ult
          rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
        rw [hlt]; unfold idx chainIdxNat; rw [if_neg heq]
        by_cases hsc : s1Idx < ci
        · simp only [hsc, decide_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
            show (1 : Word).toNat = 1 from rfl, show (120#64 : Word).toNat = 120 from rfl]; omega
        · simp only [hsc, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
            show (0 : Word).toNat = 0 from rfl, show (120#64 : Word).toNat = 120 from rfl]; omega
    obtain ⟨k1, s7, hst7, hk1, hpc7, hs7_10, hreg7, hmem7⟩ := hmid
    have hjalW := Steps.of_jal_ra_code codeAt_cl3 93 0xc99fe0ef#32 (-4968#21) cl3_call_wsn2.1 cl3_call_wsn2.2.1
      (cl3B + BitVec.ofNat 64 (4 * 94)) AutoLayout.SG_PC_write_sig_node (by decide) cl3_call_wsn2.2.2 s7 hpc7
    set s8 := (s7.setReg .x1 (cl3B + BitVec.ofNat 64 (4 * 94))).setPC AutoLayout.SG_PC_write_sig_node
    have hpc8 : s8.pc = AutoLayout.SG_PC_write_sig_node := rfl
    have hs8_10 : s8.getReg .x10 = BitVec.ofNat 64 idx := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hs7_10
    obtain ⟨s9, hstW, hpc9_raw, hw0, hw8, hw16, hwoth, hregW⟩ :=
      writeSigNode_spec codeAt_writeSigNode_sign s8 hpc8 idx hidx_lt hs8_10
    have hpc9 : s9.pc = cl3B + BitVec.ofNat 64 (4 * 94) := by
      rw [hpc9_raw]; change (cl3B + BitVec.ofNat 64 (4 * 94)) &&& ~~~1#64 = _; decide
    have hs9_9 : s9.getReg .x9 = BitVec.ofNat 64 ci := by
      rw [hregW .x9 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg7 .x9 (by decide), hreg6 .x9 (by decide), hs5_9]
    have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 22 := by
      rw [hregW .x18 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg7 .x18 (by decide), hreg6 .x18 (by decide), hs5_18]
    have hstNx := symRun_reloc cl3SymChNx cl3IndepChNx hsubNx s9 hpc9 trivial
    set s10 := cl3SymChNx.res.st.toState s9 (cl3SymChNx.res.pc.eval s9 + (cl3B + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
    have hreg10 : RegsPreserved [.x9] s9 s10 := SymState.regsPreserved cl3PresChNx s9 _
    have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil cl3MemChNx s9 _
    have hpc10 : s10.pc = (if ci + 1 < 22 then cl3B + BitVec.ofNat 64 (4 * 26) else cl3B + BitVec.ofNat 64 (4 * 96)) := by
      simp only [s10, SymState.toState_pc, cl3SymChNx.res, E.eval, BinOp.eval, CmpOp.eval, hs9_9, hs9_18]
      have hlt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 22) = decide (ci + 1 < 22) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        exact bv_ofNat_slt_small (by omega) (by decide)
      rw [hlt]; by_cases hci' : ci + 1 < 22 <;> simp only [hci', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> bv_omega
    have hs10_9 : s10.getReg .x9 = BitVec.ofNat 64 (ci + 1) := by
      simp only [s10, SymState.toState_getReg, cl3SymChNx.res, RegFile.get, E.eval, BinOp.eval, hs9_9]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hs8_14 : s8.getReg .x14 = nodeLo0 mid := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg7 .x14 (by decide), hreg6 .x14 (by decide), hs5_14]
    have hs8_15 : s8.getReg .x15 = nodeLo1 mid := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg7 .x15 (by decide), hreg6 .x15 (by decide), hs5_15]
    have hs8_16 : s8.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) := by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hreg7 .x16 (by decide), hreg6 .x16 (by decide), hs5_16]
    have hmem_s10 : ∀ a, a ≠ narrW idx 0 → a ≠ narrW idx 8 → a ≠ narrW idx 16 → s10.getMem a = s5.getMem a := fun a h0 h8 h16 => by
      rw [hmem10, hwoth a h0 h8 h16, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7, hmem6]
    have hstI1_eq : cl3SymIdx1.res.steps = 4 := rfl
    have hcyI1_eq : cl3SymIdx1.res.cycles = 4 := rfl
    have hstNx_eq : cl3SymChNx.res.steps = 2 := rfl
    have hcyNx_eq : cl3SymChNx.res.cycles = 2 := rfl
    refine ⟨4 + k1 + 1 + 7 + 2, s10, Steps.of_eq ((((hstI1.trans hst7).trans hjalW).trans hstW).trans hstNx) (by rw [hstI1_eq, hstNx_eq]) (by rw [hcyI1_eq, hcyNx_eq]),
      by omega, hpc10, hs10_9,
      ⟨by rw [hmem10, hw0, hs8_14], by rw [hmem10, hw8, hs8_15], by rw [hmem10, hw16, hs8_16]⟩,
      fun j hj hne => ⟨hmem_s10 _ (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne)),
                       hmem_s10 _ (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne)),
                       hmem_s10 _ (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))
                                  (narrW_ne hj hidx_lt (by decide) (by decide) (Or.inl hne))⟩,
      ?_, fun a ha => by
        have h1 := ha (0x3000, 0x46a0) (by simp)
        have hidx181 : idx < 181 := hidx_lt
        refine hmem_s10 a ?_ ?_ ?_ <;> (intro heq; rw [heq, narrW_toNat hidx_lt (by decide)] at h1; omega)⟩
    · intro r hr
      have h9 : r ≠ .x9 := fun h => hr (by subst h; decide)
      have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
      rw [hreg10 r (by simp [h9]),
          hregW r (by intro h; apply hr; simp [writeSigNodeClob] at h; rcases h with rfl|rfl|rfl <;> decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
          hreg7 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl <;> decide),
          hreg6 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl <;> decide)]
  rw [← bind_pure (chainM 3 0 leaf ci 0 (42 - vf ci) (seedNode sd))]
  refine (SimRun.steps_then hst04
    (SimRun.bind (m₂ := 18)
      (P₂ := fun _ _ _ t mid c =>
        t.pc = (if ci + 1 < 22 then cl3B + BitVec.ofNat 64 (4 * 26) else cl3B + BitVec.ofNat 64 (4 * 96)) ∧
        t.getReg .x9 = BitVec.ofNat 64 (ci + 1) ∧
        NarrAt t idx mid ∧ NarrSlotEqExcept (fun j => j = idx) s t ∧
        RegsPreserved cl3BodyClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x3000, 0x46a0)] s t ∧
        c.steps ≤ 18 ∧ c.cycles ≤ 18)
      hrc (fun s5 mid _ ⟨hpc5_raw, hs5_14, hs5_15, hs5_16, hregRC, hmemRC, _⟩ _ => by
        have hpc5 : s5.pc = cl3B + BitVec.ofNat 64 (4 * 86) := by
          rw [hpc5_raw]; change (cl3B + BitVec.ofNat 64 (4 * 86)) &&& ~~~1#64 = _; decide
        have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 ci := by
          rw [hregRC .x9 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hreg3 .x9 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hreg1 .x9 (by decide), hs1]
        have hs5_18 : s5.getReg .x18 = BitVec.ofNat 64 22 := (hregRC .x18 (by decide)).trans ((hreg04 .x18 (by decide)).trans hs2)
        have hs5_s1 : s5.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx := by
          rw [hmemRC _ (fun r hr => by simp [runChainMem] at hr; rcases hr with rfl|rfl <;> (right; decide)), hmem04, hs1m]
        obtain ⟨k, t, hstk, hk, hpct, ht9, hna, hneq, hregP, hmemP⟩ :=
          hpost s5 mid hpc5 hs5_9 hs5_18 hs5_14 hs5_15 hs5_16 hs5_s1
        have hmem_s_s5 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s5 := fun a ha => by
          rw [hmemRC a (fun r hr => by simp [runChainMem] at hr; rcases hr with rfl|rfl <;> exact ha _ (by simp)), hmem04]
        refine (SimRun.of_steps_val mid hstk).conseq (m₂ := 18) (by omega) ?_
        rintro u res c ⟨rfl, rfl, hc⟩ _
        refine ⟨hpct, ht9, hna, fun j hj hne => ?_,
          (hreg04.trans hregRC (fun _ h => h) (by decide)).trans hregP (fun _ h => h) (by decide),
          fun a ha => by
            rw [hmemP a (fun r hr => by simp at hr; rw [hr]; exact ha (0x3000, 0x46a0) (by simp)),
                hmem_s_s5 a (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> exact ha _ (by simp))],
          by rw [hc]; omega, by rw [hc]; omega⟩
        · have hn := hneq j hj hne
          have h0 : s5.getMem (narrW j 0) = s.getMem (narrW j 0) :=
            hmem_s_s5 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
          have h8 : s5.getMem (narrW j 8) = s.getMem (narrW j 8) :=
            hmem_s_s5 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
          have h16 : s5.getMem (narrW j 16) = s.getMem (narrW j 16) :=
            hmem_s_s5 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
          exact ⟨hn.1.trans h0, hn.2.1.trans h8, hn.2.2.trans h16⟩))).conseq (m₂ := 50 + 26 * 42) (by omega) ?_
  rintro t mid c ⟨c0, ⟨s5, mid', c1, c2, ⟨_, _, _, _, _, _, hc1⟩, _, ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
  obtain ⟨hc1_st, hc1_cy⟩ := runChain_bounds 1 0 (42 - vf ci) c1 hc1
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  exact ⟨h1, h2, h3, h4, h5, h6, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hO]; omega⟩

private theorem chainIdxNat_l3_inj (s1Idx a b : Nat) (ha : a < 22) (hb : b < 22) (hs1 : s1Idx < 22)
    (heq : chainIdxNat 3 120 s1Idx a = chainIdxNat 3 120 s1Idx b) : a = b := by
  unfold chainIdxNat at heq; split_ifs at heq <;> omega

private theorem cl3PairLoop_spec (skSeed : BitVec 128) (leaf s1Idx : Nat) (vf : Nat → Nat)
    (hlf : leaf < 512) (hs1lt : s1Idx < 22) (hvf : ∀ i < 22, vf i ≤ 42) :
    ∀ rem pair (saved : List Node) (s : MachineState),
      rem + pair = 11 → saved.length = 2 * pair →
      s.pc = (if rem = 0 then cl3B + BitVec.ofNat 64 (4 * 96) else cl3B + BitVec.ofNat 64 (4 * 26)) →
      s.getReg .x8 = BitVec.ofNat 64 leaf →
      s.getReg .x9 = BitVec.ofNat 64 (2 * pair) →
      s.getReg .x18 = BitVec.ofNat 64 22 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < 22, s.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (vf i)) →
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx →
      (∀ ci < 2 * pair, NarrAt s (chainIdxNat 3 120 s1Idx ci) (saved.reverse.getD ci 0)) →
      SimRun signImage s (leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 pair rem saved)
        (rem * (150 + 52 * 42))
        (fun t res cost =>
          t.pc = cl3B + BitVec.ofNat 64 (4 * 96) ∧
          res.length = 22 ∧
          (∀ ci < 22, NarrAt t (chainIdxNat 3 120 s1Idx ci) (res.getD ci 0)) ∧
          NarrSlotEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 120 s1Idx ci) s t ∧
          RegsPreserved cl3BodyClob s t ∧
          MemEqOutside cl3BodyMem s t ∧
          cost.steps ≤ rem * (150 + 52 * 42) ∧
          cost.cycles ≤ rem * (150 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * 42)) := by
  intro rem
  induction rem with
  | zero =>
    intro pair saved s hsum hlen hpc _ _ _ _ _ _ _ hna
    rw [if_pos rfl] at hpc
    refine (SimRun.of_steps_val saved.reverse (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨ht, hres, hc⟩ _
    subst ht hres hc
    exact ⟨hpc, by rw [List.length_reverse]; omega, fun ci hci => hna ci (by omega),
      fun _ _ _ => ⟨rfl, rfl, rfl⟩, RegsPreserved.refl _ t, MemEqOutside.refl _ t, by simp, by simp⟩
  | succ rem ih =>
    intro pair saved s hsum hlen hpc hs0 hs1 hs2 hsk0 hsk1 hvbuf hs1m hna
    rw [if_neg (by omega)] at hpc
    have hprf := cl3PrfStep_spec skSeed leaf pair hlf (by omega) s hpc hs0 hs1 hsk0 hsk1
    unfold leafSkipM.goPairs
    simp only [show 2 * pair + 1 < 22 by omega, ↓reduceIte]
    refine (SimRun.bind (m₂ := 50 + 26 * 42 + (6 + (50 + 26 * 42) + rem * (150 + 52 * 42)))
      (P₂ := fun _ _ _ t res c =>
        t.pc = cl3B + BitVec.ofNat 64 (4 * 96) ∧ res.length = 22 ∧
        (∀ ci < 22, NarrAt t (chainIdxNat 3 120 s1Idx ci) (res.getD ci 0)) ∧
        NarrSlotEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 120 s1Idx ci) s t ∧
        RegsPreserved cl3BodyClob s t ∧ MemEqOutside cl3BodyMem s t ∧
        c.steps ≤ 110 + 52 * 42 + rem * (150 + 52 * 42) ∧
        c.cycles ≤ 110 + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * 42 +
          rem * (150 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * 42))
      hprf (fun s1 ans _ ⟨hs1_pc, hs1_14, hs1_15, hpb0, hpb1, hreg1, hmem1, _, _⟩ _ => by
      have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 leaf := (hreg1 .x8 (by decide)).trans hs0
      have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (2 * pair) := (hreg1 .x9 (by decide)).trans hs1
      have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 22 := (hreg1 .x18 (by decide)).trans hs2
      have hvbuf1 : ∀ i < 22, s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (vf i) := fun i hi => by
        unfold MachineState.getByte
        rw [hmem1 _ (fun r hr => by
          have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = (0x1300 + i) / 8 * 8 := by
            rw [alignToDword_toNat]; simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          simp at hr; rcases hr with rfl|rfl|rfl <;> (try right; rw [ha]; omega); left; rw [ha]; omega)]
        exact hvbuf i hi
      have hs1m1 : s1.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx := by
        rw [hmem1 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (first | right; decide | left; decide)), hs1m]
      have hch0 := cl3ChainStep_spec leaf (2 * pair) s1Idx vf (ans.extractLsb' 0 128) hlf (by omega) hs1lt (hvf _ (by omega))
        s1 hs1_pc hs1_8 hs1_9 hs1_18 hs1_14 hs1_15 (hvbuf1 _ (by omega)) hs1m1
      refine (SimRun.bind (m₂ := 6 + (50 + 26 * 42) + rem * (150 + 52 * 42))
        (P₂ := fun _ _ _ t res c =>
          t.pc = cl3B + BitVec.ofNat 64 (4 * 96) ∧ res.length = 22 ∧
          (∀ ci < 22, NarrAt t (chainIdxNat 3 120 s1Idx ci) (res.getD ci 0)) ∧
          NarrSlotEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 120 s1Idx ci) s t ∧
          RegsPreserved cl3BodyClob s t ∧ MemEqOutside cl3BodyMem s t ∧
          c.steps ≤ 6 + (50 + 26 * 42) + rem * (150 + 52 * 42) ∧
          c.cycles ≤ 6 + (50 + (28 + ORACLE_QUERY_RISCV_CYCLES) * 42) +
            rem * (150 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * 42))
        hch0 (fun s2 m0 _ ⟨hs2_pc_raw, hs2_9, hna2, hneq2, hreg2, hmem2, _, _⟩ _ => by
        have hs2_pc : s2.pc = cl3B + BitVec.ofNat 64 (4 * 26) := by rw [if_pos (by omega)] at hs2_pc_raw; exact hs2_pc_raw
        have hpb0_2 : s2.getMem ADDR_PAIRBUF = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
          rw [hmem2 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (first | right; decide | left; decide)), hpb0]
        have hpb1_2 : s2.getMem (ADDR_PAIRBUF + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
          rw [hmem2 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (first | right; decide | left; decide)), hpb1]
        obtain ⟨s3, hstOdd, hs3_pc, hs3_14, hs3_15, hreg3, hmem3⟩ :=
          cl3OddStep_spec (seedNode (ans.extractLsb' 128 128)) pair (by omega) s2 hs2_pc hs2_9 hpb0_2 hpb1_2
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 leaf := (hreg3 .x8 (by decide)).trans ((hreg2 .x8 (by decide)).trans hs1_8)
        have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (2 * pair + 1) := (hreg3 .x9 (by decide)).trans hs2_9
        have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 22 := (hreg3 .x18 (by decide)).trans ((hreg2 .x18 (by decide)).trans hs1_18)
        have hvbuf3 : ∀ i < 22, s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (vf i) := fun i hi => by
          unfold MachineState.getByte
          rw [hmem3, hmem2 _ (fun r hr => by
            have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = (0x1300 + i) / 8 * 8 := by
              rw [alignToDword_toNat]; simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            simp at hr; rcases hr with rfl|rfl|rfl <;> (first | (right; rw [ha]; omega) | (left; rw [ha]; omega)))]
          exact hvbuf1 i hi
        have hs1m3 : s3.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx := by
          rw [hmem3, hmem2 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (first | right; decide | left; decide)), hs1m1]
        have hch1 := cl3ChainStep_spec leaf (2 * pair + 1) s1Idx vf (ans.extractLsb' 128 128) hlf (by omega) hs1lt (hvf _ (by omega))
          s3 hs3_pc hs3_8 hs3_9 hs3_18 hs3_14 hs3_15 (hvbuf3 _ (by omega)) hs1m3
        refine (SimRun.steps_then hstOdd
          (SimRun.bind (m₂ := rem * (150 + 52 * 42))
            (P₂ := fun _ _ _ t res c =>
              t.pc = cl3B + BitVec.ofNat 64 (4 * 96) ∧ res.length = 22 ∧
              (∀ ci < 22, NarrAt t (chainIdxNat 3 120 s1Idx ci) (res.getD ci 0)) ∧
              NarrSlotEqExcept (fun j => ∃ ci, 2 * pair ≤ ci ∧ ci < 22 ∧ j = chainIdxNat 3 120 s1Idx ci) s t ∧
              RegsPreserved cl3BodyClob s t ∧ MemEqOutside cl3BodyMem s t ∧
              c.steps ≤ rem * (150 + 52 * 42) ∧
              c.cycles ≤ rem * (150 + ORACLE_QUERY_RISCV_CYCLES + 2 * (28 + ORACLE_QUERY_RISCV_CYCLES) * 42))
            hch1 (fun s4 m1 _ ⟨hs4_pc_raw, hs4_9, hna4, hneq4, hreg4, hmem4, _, _⟩ _ => by
            have hs4_pc : s4.pc = (if rem = 0 then cl3B + BitVec.ofNat 64 (4 * 96) else cl3B + BitVec.ofNat 64 (4 * 26)) := by
              rw [hs4_pc_raw]; by_cases hrem : rem = 0 <;> simp [hrem, show 2 * pair + 1 + 1 < 22 ↔ rem ≠ 0 by omega]
            have hmem04 : MemEqOutside cl3BodyMem s s4 := fun a ha => by
              rw [hmem4 a (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> exact ha _ (by simp [cl3BodyMem])),
                  hmem3,
                  hmem2 a (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> exact ha _ (by simp [cl3BodyMem])),
                  hmem1 a (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> exact ha _ (by simp [cl3BodyMem]))]
            have hreg04 : RegsPreserved cl3BodyClob s s4 :=
              ((hreg1.trans hreg2 (by decide) (fun _ h => h)).trans hreg3 (fun _ h => h) (by decide)).trans
                hreg4 (fun _ h => h) (fun _ h => h)
            have hna_s4 : ∀ ci < 2 * (pair + 1), NarrAt s4 (chainIdxNat 3 120 s1Idx ci) ((m1 :: m0 :: saved).reverse.getD ci 0) := by
              intro ci hci
              have hrev : (m1 :: m0 :: saved).reverse = saved.reverse ++ [m0, m1] := by simp [List.reverse_cons]
              rw [hrev]
              by_cases hc1 : ci = 2 * pair + 1
              · subst hc1
                have hgd : (saved.reverse ++ [m0, m1]).getD (2 * pair + 1) 0 = m1 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse]; omega)]
                  simp [hlen]
                rw [hgd]; exact hna4
              · by_cases hc0 : ci = 2 * pair
                · subst hc0
                  have hgd : (saved.reverse ++ [m0, m1]).getD (2 * pair) 0 = m0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse]; omega)]
                    simp [hlen]
                  rw [hgd]
                  have hne : chainIdxNat 3 120 s1Idx (2 * pair) ≠ chainIdxNat 3 120 s1Idx (2 * pair + 1) :=
                    fun h => by have := chainIdxNat_l3_inj s1Idx _ _ (by omega) (by omega) hs1lt h; omega
                  have hidx0 : chainIdxNat 3 120 s1Idx (2 * pair) < N_NARR := by unfold chainIdxNat N_NARR; split_ifs <;> omega
                  have hq := hneq4 _ hidx0 hne
                  exact ⟨hq.1.trans ((hmem3 _).trans hna2.1), hq.2.1.trans ((hmem3 _).trans hna2.2.1), hq.2.2.trans ((hmem3 _).trans hna2.2.2)⟩
                · have hgd : (saved.reverse ++ [m0, m1]).getD ci 0 = saved.reverse.getD ci 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                        List.getElem?_append_left (by rw [List.length_reverse]; omega)]
                  rw [hgd]
                  have hne0 : chainIdxNat 3 120 s1Idx ci ≠ chainIdxNat 3 120 s1Idx (2 * pair) :=
                    fun h => by have := chainIdxNat_l3_inj s1Idx _ _ (by omega) (by omega) hs1lt h; omega
                  have hne1 : chainIdxNat 3 120 s1Idx ci ≠ chainIdxNat 3 120 s1Idx (2 * pair + 1) :=
                    fun h => by have := chainIdxNat_l3_inj s1Idx _ _ (by omega) (by omega) hs1lt h; omega
                  have hidx : chainIdxNat 3 120 s1Idx ci < N_NARR := by unfold chainIdxNat N_NARR; split_ifs <;> omega
                  have hq4 := hneq4 _ hidx hne1
                  have hq2 := hneq2 _ hidx hne0
                  have hq1_0 : s1.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 0) = s.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 0) :=
                    hmem1 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hidx (by decide)]; omega))
                  have hq1_8 : s1.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 8) = s.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 8) :=
                    hmem1 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hidx (by decide)]; omega))
                  have hq1_16 : s1.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 16) = s.getMem (narrW (chainIdxNat 3 120 s1Idx ci) 16) :=
                    hmem1 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hidx (by decide)]; omega))
                  have hprev := hna ci (by omega)
                  exact ⟨hq4.1.trans ((hmem3 _).trans (hq2.1.trans (hq1_0.trans hprev.1))),
                         hq4.2.1.trans ((hmem3 _).trans (hq2.2.1.trans (hq1_8.trans hprev.2.1))),
                         hq4.2.2.trans ((hmem3 _).trans (hq2.2.2.trans (hq1_16.trans hprev.2.2)))⟩
            have hrec := ih (pair + 1) (m1 :: m0 :: saved) s4 (by omega) (by simp; omega) hs4_pc
              ((hreg4 .x8 (by decide)).trans hs3_8) hs4_9 ((hreg4 .x18 (by decide)).trans hs3_18)
              (by rw [hmem04 16#64 (by decide), hsk0]) (by rw [hmem04 24#64 (by decide), hsk1])
              (fun i hi => by
                unfold MachineState.getByte
                rw [hmem04 _ (fun r hr => by
                  have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = (0x1300 + i) / 8 * 8 := by
                    rw [alignToDword_toNat]; simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  simp [cl3BodyMem] at hr; rcases hr with rfl|rfl|rfl|rfl <;> (first | (right; rw [ha]; omega) | (left; rw [ha]; omega)))]
                exact hvbuf i hi)
              (by rw [hmem04 _ (fun r hr => by simp [cl3BodyMem] at hr; rcases hr with rfl|rfl|rfl|rfl <;> (first | right; decide | left; decide)), hs1m])
              hna_s4
            refine hrec.conseq le_rfl ?_
            rintro t res c ⟨hpct, hresl, hnat, hneqt, hregt, hmemt, hstt, hcyt⟩ _
            refine ⟨hpct, hresl, hnat, fun j hj hnot => ?_,
              hreg04.trans hregt (fun _ h => h) (fun _ h => h), hmem04.trans hmemt, hstt, hcyt⟩
            have ht := hneqt j hj (fun ⟨ci, hc1, hc2, hce⟩ => hnot ⟨ci, by omega, hc2, hce⟩)
            have h4 := hneq4 j hj (fun h => hnot ⟨2 * pair + 1, by omega, by omega, h⟩)
            have h2 := hneq2 j hj (fun h => hnot ⟨2 * pair, le_rfl, by omega, h⟩)
            have h1_0 := hmem1 (narrW j 0) (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
            have h1_8 := hmem1 (narrW j 8) (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
            have h1_16 := hmem1 (narrW j 16) (fun r hr => by simp at hr; rcases hr with rfl|rfl|rfl <;> (right; rw [narrW_toNat hj (by decide)]; omega))
            exact ⟨ht.1.trans (h4.1.trans ((hmem3 _).trans (h2.1.trans h1_0))),
                   ht.2.1.trans (h4.2.1.trans ((hmem3 _).trans (h2.2.1.trans h1_8))),
                   ht.2.2.trans (h4.2.2.trans ((hmem3 _).trans (h2.2.2.trans h1_16)))⟩))).conseq
          (by omega) (fun t res c ⟨c0, ⟨s4, m1, c1, c2, ⟨_, _, _, _, _, _, hst1, hcy1⟩, _,
            ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, hc12⟩, _, hcc⟩ _ =>
            ⟨h1, h2, h3, h4, h5, h6, by rw [hcc, hc12]; simp only [ExecCost.add]; omega, by rw [hcc, hc12]; simp only [ExecCost.add]; omega⟩))).conseq
        (by omega) (fun t res c ⟨s2, m0, c1, c2, ⟨_, _, _, _, _, _, hst1, hcy1⟩, _,
          ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, hc12⟩ _ =>
          ⟨h1, h2, h3, h4, h5, h6, by rw [hc12]; simp only [ExecCost.add]; omega, by rw [hc12]; simp only [ExecCost.add]; omega⟩))).conseq
      (by omega) (fun t res c ⟨s1, ans, c1, c2, ⟨_, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, hc12⟩ _ =>
        ⟨h1, h2, h3, h4, h5, h6, by rw [hc12]; simp only [ExecCost.add]; nlinarith, by rw [hc12]; simp only [ExecCost.add]; nlinarith⟩)

/-! ### 4. Prologue, Epilogue, and Full `computeL3SignedLeaf_spec` -/

private theorem cl3Pro_spec (leaf : Nat)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_compute_l3_signed_leaf)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf) :
    ∃ s1, Steps signImage s 9 9 s1 ∧
      s1.pc = cl3B + BitVec.ofNat 64 (4 * 9) ∧
      s1.getReg .x2 = s.getReg .x2 - 48#64 ∧
      s1.getReg .x8 = BitVec.ofNat 64 leaf ∧
      s1.getReg .x9 = BitVec.ofNat 64 0 ∧
      s1.getReg .x18 = BitVec.ofNat 64 9 ∧
      s1.getMem (s.getReg .x2 - 48#64) = s.getReg .x1 ∧
      s1.getMem (s.getReg .x2 - 48#64 + 8#64) = s.getReg .x8 ∧
      s1.getMem (s.getReg .x2 - 48#64 + 16#64) = s.getReg .x9 ∧
      s1.getMem (s.getReg .x2 - 48#64 + 24#64) = s.getReg .x18 ∧
      s1.getMem (s.getReg .x2 - 48#64 + 32#64) = s.getReg .x19 ∧
      RegsPreserved [.x2, .x8, .x9, .x18] s s1 ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s s1 := by
  set sp := s.getReg .x2 with hspdef
  have hsp_sub_nat : ∀ k ≤ 48, (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hm48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := by bv_omega
  have hm40 : sp + 0xffffffffffffffd8#64 = sp - 48#64 + 8#64 := by bv_omega
  have hm32 : sp + 0xffffffffffffffe0#64 = sp - 48#64 + 16#64 := by bv_omega
  have hm24 : sp + 0xffffffffffffffe8#64 = sp - 48#64 + 24#64 := by bv_omega
  have hm16 : sp + 0xfffffffffffffff0#64 = sp - 48#64 + 32#64 := by bv_omega
  have hsubPro : CodeAt signImage cl3B cl3BlkPro := by
    have := CodeAt.sub codeAt_cl3 0 9 (by decide); simpa [cl3BlkPro, cl3Slice] using this
  have hoblPro : cl3SymPro.res.obligs s := by
    simp only [Result.obligs, cl3SymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ← hspdef,
      hm16, hm24, hm32, hm40, hm48]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstPro := symRun_reloc cl3SymPro cl3IndepPro hsubPro s hpc hoblPro
  set s1 := cl3SymPro.res.st.toState s (cl3SymPro.res.pc.eval s + (cl3B - 0x1000#64))
  have hregPro : RegsPreserved [.x2, .x8, .x9, .x18] s s1 := SymState.regsPreserved cl3PresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 48, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 48, sp.toNat) (by simp)
    simp only [cl3SymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, ← hspdef, hm16, hm24, hm32, hm40, hm48]; intro heq)
    · rw [heq, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)] at h1; omega
    · rw [heq, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)] at h1; omega
    · rw [heq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)] at h1; omega
    · rw [heq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)] at h1; omega
    · have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
      rw [heq, h0] at h1; omega
  have hne : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → sp - 48#64 + BitVec.ofNat 64 a ≠ sp - 48#64 + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
    have := congrArg BitVec.toNat heq; rw [hsp_sub_nat a (by omega), hsp_sub_nat b (by omega)] at this; omega
  have hsn0 : ∀ (c : Word) (b : Nat), 0 < b → b ≤ 32 → s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
      sp - 48#64 ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun c b hb1 hb2 hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; have h := hne 0 b (by omega) hb2 (by omega)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hsn : ∀ (a : Nat) (c : Word) (b : Nat), a ≤ 32 → b ≤ 32 → a ≠ b →
      s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
      sp - 48#64 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c b ha hb hab hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; exact hne a b ha hb hab
  have hse0 : sp - 48#64 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffd0#64⟩ := by dsimp only [Addr.eval, E.eval]; exact hm48.symm
  have hse : ∀ (a : Nat) (c : Word), s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 a →
      sp - 48#64 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c hc => by dsimp only [Addr.eval, E.eval]; exact hc.symm
  have hpc1 : s1.pc = cl3B + BitVec.ofNat 64 (4 * 9) := by
    have hpc0 : cl3SymPro.res.pc = .c 0x1024#64 := rfl
    dsimp only [s1]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx cl3B 0 9
  refine ⟨s1, Steps.of_eq hstPro rfl rfl, hpc1,
    by simp only [s1, SymState.toState_getReg, cl3SymPro.res, RegFile.get, E.eval, BinOp.eval, ← hspdef, hm48],
    by simp [s1, cl3SymPro.res, RegFile.get, E.eval, ha0],
    by simp [s1, cl3SymPro.res, RegFile.get, E.eval],
    by simp [s1, cl3SymPro.res, RegFile.get, E.eval],
    ?_, ?_, ?_, ?_, ?_, hregPro, hmemPro⟩
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cl3SymPro.res, memEval]
    rw [if_neg (hsn0 _ 32 (by omega) (by omega) hm16), if_neg (hsn0 _ 24 (by omega) (by omega) hm24),
        if_neg (hsn0 _ 16 (by omega) (by omega) hm32), if_neg (hsn0 _ 8 (by omega) (by omega) hm40), if_pos hse0]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cl3SymPro.res, memEval]
    rw [if_neg (hsn 8 _ 32 (by omega) (by omega) (by omega) hm16), if_neg (hsn 8 _ 24 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 8 _ 16 (by omega) (by omega) (by omega) hm32), if_pos (hse 8 _ hm40)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cl3SymPro.res, memEval]
    rw [if_neg (hsn 16 _ 32 (by omega) (by omega) (by omega) hm16), if_neg (hsn 16 _ 24 (by omega) (by omega) (by omega) hm24),
        if_pos (hse 16 _ hm32)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cl3SymPro.res, memEval]
    rw [if_neg (hsn 24 _ 32 (by omega) (by omega) (by omega) hm16), if_pos (hse 24 _ hm24)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [cl3SymPro.res, memEval]
    rw [if_pos (hse 32 _ hm16)]; rfl

private def cl3EpiState (s3 : MachineState) : MachineState :=
  let s4 := cl3SymEpi.res.st.toState s3 (cl3SymEpi.res.pc.eval s3 + (cl3B + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
  s4.setPC (s4.getReg .x1 &&& ~~~1#64)

private theorem cl3Epi_spec (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s3 : MachineState) (hpc3 : s3.pc = cl3B + BitVec.ofNat 64 (4 * 96))
    (hs3_2 : s3.getReg .x2 = sp - 48#64) :
    Steps signImage s3 7 7 (cl3EpiState s3) ∧
    (cl3EpiState s3).pc = s3.getMem (sp - 48#64) &&& ~~~1#64 ∧
    (cl3EpiState s3).getReg .x2 = sp ∧
    (cl3EpiState s3).getReg .x8 = s3.getMem (sp - 48#64 + 8#64) ∧
    (cl3EpiState s3).getReg .x9 = s3.getMem (sp - 48#64 + 16#64) ∧
    (cl3EpiState s3).getReg .x18 = s3.getMem (sp - 48#64 + 24#64) ∧
    (cl3EpiState s3).getReg .x19 = s3.getMem (sp - 48#64 + 32#64) ∧
    RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s3 (cl3EpiState s3) ∧
    (∀ a, (cl3EpiState s3).getMem a = s3.getMem a) := by
  have hsp_sub_nat : ∀ k ≤ 48, (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsubEpi : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 96)) cl3BlkEpi := CodeAt.sub codeAt_cl3 96 6 (by decide)
  have hoblEpi : cl3SymEpi.res.obligs s3 := by
    simp only [Result.obligs, cl3SymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstEpi := symRun_reloc cl3SymEpi cl3IndepEpi hsubEpi s3 hpc3 hoblEpi
  set s4 := cl3SymEpi.res.st.toState s3 (cl3SymEpi.res.pc.eval s3 + (cl3B + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
  have hpc4 : s4.pc = cl3B + BitVec.ofNat 64 (4 * 102) := by
    have hpc0 : cl3SymEpi.res.pc = .c 0x1018#64 := rfl
    dsimp only [s4]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx cl3B 96 6
  have hregEpi : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s3 s4 := SymState.regsPreserved cl3PresEpi s3 _
  have hmemEpi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil cl3MemEpi s3 _
  have hs4_ra : s4.getReg .x1 = s3.getMem (sp - 48#64) := by
    simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, hs3_2, BitVec.add_zero]
  have hcs : cl3EpiState s3 = s4.setPC (s4.getReg .x1 &&& ~~~1#64) := rfl
  rw [hcs]
  refine ⟨Steps.of_eq (hstEpi.trans (Steps.of_ret codeAt_cl3 102 rfl s4 hpc4)) rfl rfl,
    by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_ra],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2]; bv_omega,
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, cl3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregEpi r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmemEpi a⟩

/-- Full RV64IM specification of `compute_l3_signed_leaf` (`SG_PC_compute_l3_signed_leaf = 0x31e8`):
    copies `l3AuthPathOf t3 leaf` to `NARR[172..181)` and simulates `Scheme.leafSkipM skSeed 3 0 leaf vf`,
    writing the 22 chain mid-nodes to `NARR[chainIdxNat 3 120 s1Idx ci]`. -/
theorem computeL3SignedLeaf_spec (skSeed : BitVec 128) (t3 : Nat → Nat → Node)
    (leaf s1Idx : Nat) (vf : Nat → Nat)
    (hlf : leaf < 512) (hs1lt : s1Idx < 22) (hvf : ∀ i < 22, vf i ≤ 42)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_compute_l3_signed_leaf)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x44000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 leaf)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (ht3 : T3TableAt t3 s)
    (hvbuf : ∀ i < 22, s.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 (vf i))
    (hs1m : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1Idx) :
    SimRun signImage s (leafSkipM skSeed 3 0 leaf vf) 28000
      (fun t saved cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        saved.length = 22 ∧
        (∀ d < 9, NarrAt t (172 + d) ((l3AuthPathOf t3 leaf).getD d 0)) ∧
        (∀ ci < 22, NarrAt t (chainIdxNat 3 120 s1Idx ci) (saved.getD ci 0)) ∧
        NarrSlotEqExcept (fun j => (172 ≤ j ∧ j < 181) ∨ (∃ ci < 22, j = chainIdxNat 3 120 s1Idx ci)) s t ∧
        RegsPreserved cl3Clob s t ∧
        MemEqOutside (cl3Mem (s.getReg .x2)) s t ∧
        cost.steps ≤ 28000 ∧ cost.cycles ≤ 150000) := by
  set sp := s.getReg .x2 with hspdef
  have hsp_sub_nat : ∀ k ≤ 48, (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  obtain ⟨s1, hstPro, hpc1, hs1_2, hs1_8, hs1_9, hs1_18, hsav0, hsav8, hsav16, hsav24, hsav32, hregPro, hmemPro⟩ :=
    cl3Pro_spec leaf s hpc hsp_al (by rw [← hspdef]; omega) hsp_hi ha0
  have ht3_1 : T3TableAt t3 s1 := ht3.of_memEqOutside hmemPro (by intro r hr; simp at hr; rw [hr, ← hspdef]; omega)
  obtain ⟨s2, hstAuth, hpc2, hauth2, hneqAuth, hregAuth, hmemAuth⟩ :=
    cl3AuthLoop_spec t3 leaf hlf 9 0 s1 rfl (by simpa using hpc1) hs1_8 hs1_9 hs1_18 ht3_1
  have hsubChI : CodeAt signImage (cl3B + BitVec.ofNat 64 (4 * 23)) cl3BlkChInit := CodeAt.sub codeAt_cl3 23 3 (by decide)
  have hstChI := symRun_reloc cl3SymChInit cl3IndepChInit hsubChI s2 hpc2 trivial
  set s3 := cl3SymChInit.res.st.toState s2 (cl3SymChInit.res.pc.eval s2 + (cl3B + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hregChI : RegsPreserved [.x9, .x18, .x17] s2 s3 := SymState.regsPreserved cl3PresChInit s2 _
  have hmemChI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil cl3MemChInit s2 _
  have hpc3 : s3.pc = cl3B + BitVec.ofNat 64 (4 * 26) := by
    simp only [s3, SymState.toState_pc, cl3SymChInit.res, E.eval]; exact bv_reloc_idx cl3B 23 3
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 leaf := (hregChI .x8 (by decide)).trans ((hregAuth .x8 (by decide)).trans hs1_8)
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (2 * 0) := by simp [s3, cl3SymChInit.res, RegFile.get, E.eval]
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 22 := by simp [s3, cl3SymChInit.res, RegFile.get, E.eval]
  have hmem03 : MemEqOutside [(0x3000, 0x46a0), (sp.toNat - 48, sp.toNat)] s s3 := fun a ha => by
    rw [hmemChI, hmemAuth a (fun r hr => by simp at hr; rw [hr]; exact ha (0x3000, 0x46a0) (by simp)),
        hmemPro a (fun r hr => by simp at hr; rw [hr, ← hspdef]; exact ha (sp.toNat - 48, sp.toNat) (by simp))]
  have hst03 : Steps signImage s 201 201 s3 := Steps.of_eq ((hstPro.trans hstAuth).trans hstChI) rfl rfl
  have hpairs := cl3PairLoop_spec skSeed leaf s1Idx vf hlf hs1lt hvf 11 0 [] s3 rfl rfl (by simpa using hpc3)
    hs3_8 hs3_9 hs3_18
    (by rw [hmem03 16#64 (fun r hr => by simp at hr; rcases hr with rfl|rfl; exact Or.inl (by decide); exact Or.inl (by change 16 < sp.toNat - 48; omega)), hsk0])
    (by rw [hmem03 24#64 (fun r hr => by simp at hr; rcases hr with rfl|rfl; exact Or.inl (by decide); exact Or.inl (by change 24 < sp.toNat - 48; omega)), hsk1])
    (fun i hi => by
      unfold MachineState.getByte
      rw [hmem03 _ (fun r hr => by
        have ha : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = (0x1300 + i) / 8 * 8 := by
          rw [alignToDword_toNat]; simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp at hr; rcases hr with rfl|rfl <;> (left; rw [ha]; dsimp only; omega))]
      exact hvbuf i hi)
    (by rw [hmem03 _ (fun r hr => by simp at hr; rcases hr with rfl|rfl; exact Or.inl (by decide); exact Or.inl (by dsimp only; simp [ADDR_CTRS]; omega)), hs1m])
    (fun ci hci => by omega)
  have hsp_lo' : 0x6000 ≤ sp.toNat - 48 := by omega
  unfold leafSkipM; dsimp only
  change SimRun signImage s (leafSkipM.goPairs skSeed 3 0 leaf vf 22 42 0 11 []) 28000 _
  refine (SimRun.steps_then hst03
    (SimRun.then_steps (k := 7) (cyc := 7) (f := cl3EpiState) hpairs
      (fun s4 _ _ ⟨hs4_pc, _, _, _, hregP, _, _, _⟩ _ =>
        (cl3Epi_spec sp hsp_al hsp_lo' hsp_hi s4 hs4_pc
          ((hregP .x2 (by decide)).trans ((hregChI .x2 (by decide)).trans ((hregAuth .x2 (by decide)).trans hs1_2)))).1))).conseq
    (m₂ := 28000) (by omega) ?_
  rintro t saved c ⟨c0, ⟨s4, c1, ⟨hs4_pc, hlen, hnaCh, hneqCh, hregP, hmemP, hstP, hcyP⟩, _, rfl, rfl⟩, _, rfl⟩ _
  have hs4_2 : s4.getReg .x2 = sp - 48#64 :=
    (hregP .x2 (by decide)).trans ((hregChI .x2 (by decide)).trans ((hregAuth .x2 (by decide)).trans hs1_2))
  obtain ⟨_, hepc, he2, he8, he9, he18, he19, hregEpi, hmemEpi⟩ :=
    cl3Epi_spec sp hsp_al hsp_lo' hsp_hi s4 hs4_pc hs4_2
  have hstk : ∀ k ≤ 32, s4.getMem (sp - 48#64 + BitVec.ofNat 64 k) = s1.getMem (sp - 48#64 + BitVec.ofNat 64 k) := fun k hk => by
    rw [hmemP _ (fun r hr => by simp [cl3BodyMem] at hr; rcases hr with rfl|rfl|rfl|rfl <;> (right; rw [hsp_sub_nat k (by omega)]; omega)),
        hmemChI, hmemAuth _ (fun r hr => by simp at hr; rw [hr]; right; rw [hsp_sub_nat k (by omega)]; omega)]
  have hstk0 : s4.getMem (sp - 48#64) = s1.getMem (sp - 48#64) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hstk 0 (by omega)
  have hmem14 : MemEqOutside (cl3Mem sp) s s4 := fun a ha => by
    rw [hmemP a (fun r hr => by simp [cl3BodyMem] at hr; rcases hr with rfl|rfl|rfl|rfl <;> exact ha _ (by simp [cl3Mem])),
        hmem03 a (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> exact ha _ (by simp [cl3Mem]))]
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  refine ⟨by rw [hepc, hstk0, hsav0], hlen, fun d hd => ?_,
    fun ci hci => ⟨(hmemEpi _).trans (hnaCh ci hci).1, (hmemEpi _).trans (hnaCh ci hci).2.1, (hmemEpi _).trans (hnaCh ci hci).2.2⟩,
    fun j hj hnot => ?_, ?_, fun a ha => (hmemEpi a).trans (hmem14 a ha),
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hO]; omega⟩
  · have hht3 : htHeight 3 = 9 := rfl
    have hgd : (l3AuthPathOf t3 leaf).getD d 0 = t3 d ((leaf / 2 ^ d) ^^^ 1) := by
      unfold l3AuthPathOf; rw [hht3, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]; rfl
    rw [hgd]
    have hnotCh : ¬ (∃ ci, 2 * 0 ≤ ci ∧ ci < 22 ∧ 172 + d = chainIdxNat 3 120 s1Idx ci) := by
      rintro ⟨ci, _, hci, heq⟩; unfold chainIdxNat at heq; split_ifs at heq <;> omega
    have hq := hneqCh (172 + d) (by unfold N_NARR; omega) hnotCh
    have ha := hauth2 d (by omega) hd
    exact ⟨(hmemEpi _).trans (hq.1.trans ((hmemChI _).trans ha.1)),
           (hmemEpi _).trans (hq.2.1.trans ((hmemChI _).trans ha.2.1)),
           (hmemEpi _).trans (hq.2.2.trans ((hmemChI _).trans ha.2.2))⟩
  · have hq4 := hneqCh j hj (fun ⟨ci, _, hci, heq⟩ => hnot (Or.inr ⟨ci, hci, heq⟩))
    have hq2 := hneqAuth j hj (fun ⟨i, _, hi, heq⟩ => hnot (Or.inl ⟨by omega, by omega⟩))
    have hq1_0 : s1.getMem (narrW j 0) = s.getMem (narrW j 0) :=
      hmemPro _ (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; rw [narrW_toNat hj (by decide)]; unfold N_NARR at hj; omega)
    have hq1_8 : s1.getMem (narrW j 8) = s.getMem (narrW j 8) :=
      hmemPro _ (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; rw [narrW_toNat hj (by decide)]; unfold N_NARR at hj; omega)
    have hq1_16 : s1.getMem (narrW j 16) = s.getMem (narrW j 16) :=
      hmemPro _ (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; rw [narrW_toNat hj (by decide)]; unfold N_NARR at hj; omega)
    exact ⟨(hmemEpi _).trans (hq4.1.trans ((hmemChI _).trans (hq2.1.trans hq1_0))),
           (hmemEpi _).trans (hq4.2.1.trans ((hmemChI _).trans (hq2.2.1.trans hq1_8))),
           (hmemEpi _).trans (hq4.2.2.trans ((hmemChI _).trans (hq2.2.2.trans hq1_16)))⟩
  · intro r hr
    by_cases h2 : r = .x2;   · subst h2; exact he2.trans hspdef
    by_cases h8 : r = .x8;   · subst h8; rw [he8, hstk 8 (by omega), hsav8]
    by_cases h9 : r = .x9;   · subst h9; rw [he9, hstk 16 (by omega), hsav16]
    by_cases h18 : r = .x18; · subst h18; rw [he18, hstk 24 (by omega), hsav24]
    by_cases h19 : r = .x19; · subst h19; rw [he19, hstk 32 (by omega), hsav32]
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hregEpi r (by simp [h1, h2, h8, h9, h18, h19]),
        hregP r (by intro h; apply hr; simp [cl3BodyClob] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide),
        hregChI r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl <;> first | contradiction | decide),
        hregAuth r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide),
        hregPro r (by simp [h2, h8, h9, h18])]

end ShrincsGolfCandidate.Bgs4.Machine.SignL3Leaf
