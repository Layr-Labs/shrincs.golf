import ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
import ShrincsGolfCandidate.Bgs4.Machine.Divmod128
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

/-!
# `S = 2,889 B` signer: `precompute_t3` (`SignPrecomp.lean`)

Proves `precomputeT3_spec` for `precompute_t3` (`SG_PC_precompute_t3 = 0x2f64`, 161 words):
1. Builds the two height-8 halves of the layer-3 hypertree (`Scheme.precomputeT3M skSeed`),
   storing every node `t3 d i` (`d < 9, i < 2^(9 - d)`) at `0x20000 + d * 0x4000 + i * 32`
   (`T3TableAt t3`) with `(t3 d i).toNat < MERKLE_RADIX < 2^128`.
2. Runs the 208-iteration `pt3_mod_loop` (`divmod_128_by_u32` by `Q_MSG = 71203`), writing
   `(t3 1 (j ^^^ 1)).toNat % Q_MSG` to `0x50000 + 4 * j` (`L3Auth1ModTableAt (l3Auth1ModOf t3)`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignPrecomp

set_option maxHeartbeats 1600000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.Divmod128
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.SignLeafPre
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and symbolic blocks -/

abbrev pt3B : Word := AutoLayout.SG_PC_precompute_t3

theorem pt3B_al : pt3B.toNat % 4 = 0 := by decide

theorem codeAt_pt3 : CodeAt signImage pt3B signCode_precompute_t3 :=
  AutoLayout.codeAt_SG_precompute_t3

def pt3Slice (i n : Nat) : List (BitVec 32) := (signCode_precompute_t3.drop i).take n

def pt3BlkPro      : List (BitVec 32) := pt3Slice 0 11
def pt3BlkBr       : List (BitVec 32) := pt3Slice 11 1
def pt3BlkCslPre   : List (BitVec 32) := pt3Slice 12 5
def pt3BlkJReady   : List (BitVec 32) := pt3Slice 18 1
def pt3BlkPadPrf   : List (BitVec 32) := pt3Slice 19 22
def pt3BlkPadHdr   : List (BitVec 32) := pt3Slice 42 19
def pt3BlkPadPre   : List (BitVec 32) := pt3Slice 64 5
def pt3BlkReady    : List (BitVec 32) := pt3Slice 72 2
def pt3BlkStoreT3  : List (BitVec 32) := pt3Slice 74 10
def pt3BlkParity   : List (BitVec 32) := pt3Slice 84 2
def pt3BlkPush     : List (BitVec 32) := pt3Slice 86 8
def pt3BlkMerge    : List (BitVec 32) := pt3Slice 94 34
def pt3BlkClimbNx  : List (BitVec 32) := pt3Slice 131 2
def pt3BlkNextLeaf : List (BitVec 32) := pt3Slice 133 2
def pt3BlkModInit  : List (BitVec 32) := pt3Slice 135 2
def pt3BlkModPre   : List (BitVec 32) := pt3Slice 137 8
def pt3BlkModAddr  : List (BitVec 32) := pt3Slice 146 3
def pt3BlkModNx    : List (BitVec 32) := pt3Slice 150 2
def pt3BlkEpi      : List (BitVec 32) := pt3Slice 152 8

shrincs_block pt3SymPro      := symRun {} pt3BlkPro 0x1000#64 14
shrincs_block pt3SymBr       := symRun {} pt3BlkBr 0x1000#64 4
shrincs_block pt3SymCslPre   := symRun {} pt3BlkCslPre 0x1000#64 8
shrincs_block pt3SymJReady   := symRun {} pt3BlkJReady 0x1000#64 4
shrincs_block pt3SymPadPrf   := symRun {} pt3BlkPadPrf 0x1000#64 26
shrincs_block pt3SymPadHdr   := symRun {} pt3BlkPadHdr 0x1000#64 24
shrincs_block pt3SymPadPre   := symRun {} pt3BlkPadPre 0x1000#64 8
shrincs_block pt3SymReady    := symRun {} pt3BlkReady 0x1000#64 4
shrincs_block pt3SymStoreT3  := symRun {} pt3BlkStoreT3 0x1000#64 14
shrincs_block pt3SymParity   := symRun {} pt3BlkParity 0x1000#64 4
shrincs_block pt3SymPush     := symRun {} pt3BlkPush 0x1000#64 12
shrincs_block pt3SymMerge    := symRun {} pt3BlkMerge 0x1000#64 40
shrincs_block pt3SymClimbNx  := symRun {} pt3BlkClimbNx 0x1000#64 4
shrincs_block pt3SymNextLeaf := symRun {} pt3BlkNextLeaf 0x1000#64 4
shrincs_block pt3SymModInit  := symRun {} pt3BlkModInit 0x1000#64 4
shrincs_block pt3SymModPre   := symRun {} pt3BlkModPre 0x1000#64 12
shrincs_block pt3SymModAddr  := symRun {} pt3BlkModAddr 0x1000#64 6
shrincs_block pt3SymModNx    := symRun {} pt3BlkModNx 0x1000#64 4
shrincs_block pt3SymEpi      := symRun {} pt3BlkEpi 0x1000#64 12

private theorem pt3IndepPro      : allPcIndep pt3BlkPro = true := rfl
private theorem pt3IndepBr       : allPcIndep pt3BlkBr = true := rfl
private theorem pt3IndepCslPre   : allPcIndep pt3BlkCslPre = true := rfl
private theorem pt3IndepJReady   : allPcIndep pt3BlkJReady = true := rfl
private theorem pt3IndepPadPrf   : allPcIndep pt3BlkPadPrf = true := rfl
private theorem pt3IndepPadHdr   : allPcIndep pt3BlkPadHdr = true := rfl
private theorem pt3IndepPadPre   : allPcIndep pt3BlkPadPre = true := rfl
private theorem pt3IndepReady    : allPcIndep pt3BlkReady = true := rfl
private theorem pt3IndepStoreT3  : allPcIndep pt3BlkStoreT3 = true := rfl
private theorem pt3IndepParity   : allPcIndep pt3BlkParity = true := rfl
private theorem pt3IndepPush     : allPcIndep pt3BlkPush = true := rfl
private theorem pt3IndepMerge    : allPcIndep pt3BlkMerge = true := rfl
private theorem pt3IndepClimbNx  : allPcIndep pt3BlkClimbNx = true := rfl
private theorem pt3IndepNextLeaf : allPcIndep pt3BlkNextLeaf = true := rfl
private theorem pt3IndepModInit  : allPcIndep pt3BlkModInit = true := rfl
private theorem pt3IndepModPre   : allPcIndep pt3BlkModPre = true := rfl
private theorem pt3IndepModAddr  : allPcIndep pt3BlkModAddr = true := rfl
private theorem pt3IndepModNx    : allPcIndep pt3BlkModNx = true := rfl
private theorem pt3IndepEpi      : allPcIndep pt3BlkEpi = true := rfl

private theorem pt3PresPro      : regFilePreserved [.x2, .x8, .x9, .x18] pt3SymPro.res.st.regs = true := rfl
private theorem pt3PresBr       : regFilePreserved [] pt3SymBr.res.st.regs = true := rfl
private theorem pt3PresCslPre   : regFilePreserved [.x10, .x11, .x12, .x13, .x14] pt3SymCslPre.res.st.regs = true := rfl
private theorem pt3PresJReady   : regFilePreserved [] pt3SymJReady.res.st.regs = true := rfl
private theorem pt3PresPadPrf   : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] pt3SymPadPrf.res.st.regs = true := rfl
private theorem pt3PresPadHdr   : regFilePreserved [.x5, .x6, .x7, .x28, .x29] pt3SymPadHdr.res.st.regs = true := rfl
private theorem pt3PresPadPre   : regFilePreserved [.x5, .x10, .x11, .x12] pt3SymPadPre.res.st.regs = true := rfl
private theorem pt3PresReady    : regFilePreserved [.x19, .x20] pt3SymReady.res.st.regs = true := rfl
private theorem pt3PresStoreT3  : regFilePreserved [.x5, .x6] pt3SymStoreT3.res.st.regs = true := rfl
private theorem pt3PresParity   : regFilePreserved [.x5] pt3SymParity.res.st.regs = true := rfl
private theorem pt3PresPush     : regFilePreserved [.x5, .x6] pt3SymPush.res.st.regs = true := rfl
private theorem pt3PresMerge    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20, .x28, .x29, .x30] pt3SymMerge.res.st.regs = true := rfl
private theorem pt3PresClimbNx  : regFilePreserved [.x19] pt3SymClimbNx.res.st.regs = true := rfl
private theorem pt3PresNextLeaf : regFilePreserved [.x8] pt3SymNextLeaf.res.st.regs = true := rfl
private theorem pt3PresModInit  : regFilePreserved [.x8, .x9] pt3SymModInit.res.st.regs = true := rfl
private theorem pt3PresModPre   : regFilePreserved [.x5, .x6, .x10, .x14, .x15] pt3SymModPre.res.st.regs = true := rfl
private theorem pt3PresModAddr  : regFilePreserved [.x5, .x6] pt3SymModAddr.res.st.regs = true := rfl
private theorem pt3PresModNx    : regFilePreserved [.x8] pt3SymModNx.res.st.regs = true := rfl
private theorem pt3PresEpi      : regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] pt3SymEpi.res.st.regs = true := rfl

private theorem pt3MemBr       : pt3SymBr.res.st.mem = [] := rfl
private theorem pt3MemCslPre   : pt3SymCslPre.res.st.mem = [] := rfl
private theorem pt3MemJReady   : pt3SymJReady.res.st.mem = [] := rfl
private theorem pt3MemPadPre   : pt3SymPadPre.res.st.mem = [] := rfl
private theorem pt3MemReady    : pt3SymReady.res.st.mem = [] := rfl
private theorem pt3MemParity   : pt3SymParity.res.st.mem = [] := rfl
private theorem pt3MemClimbNx  : pt3SymClimbNx.res.st.mem = [] := rfl
private theorem pt3MemNextLeaf : pt3SymNextLeaf.res.st.mem = [] := rfl
private theorem pt3MemModInit  : pt3SymModInit.res.st.mem = [] := rfl
private theorem pt3MemModPre   : pt3SymModPre.res.st.mem = [] := rfl
private theorem pt3MemModAddr  : pt3SymModAddr.res.st.mem = [] := rfl
private theorem pt3MemModNx    : pt3SymModNx.res.st.mem = [] := rfl
private theorem pt3MemEpi      : pt3SymEpi.res.st.mem = [] := rfl

private theorem pt3_zp_eq : pt3Slice 61 3 = hbtBlkLeafZp := by decide
private theorem pt3_red1_eq : pt3Slice 70 1 = hbtBlkRed56 := by decide
private theorem pt3_red2_eq : pt3Slice 129 1 = hbtBlkRed56 := by decide

private theorem pt3_call_csl :
    signCode_precompute_t3[17]? = some 0xdc5ff0ef#32 ∧
    decodeInstruction 0xdc5ff0ef#32 = some (.base (.JAL .x1 (-572#21))) ∧
    pt3B + BitVec.ofNat 64 (4 * 17) + signExtend21 (-572#21) = AutoLayout.SG_PC_compute_single_ht_leaf := by
  exact ⟨rfl, rfl, by decide⟩

private theorem pt3_call_hr1 :
    signCode_precompute_t3[71]? = some 0xf39fe0ef#32 ∧
    decodeInstruction 0xf39fe0ef#32 = some (.base (.JAL .x1 (-4296#21))) ∧
    pt3B + BitVec.ofNat 64 (4 * 71) + signExtend21 (-4296#21) = AutoLayout.SG_PC_hout_red := by
  exact ⟨rfl, rfl, by decide⟩

private theorem pt3_call_hr2 :
    signCode_precompute_t3[130]? = some 0xe4dfe0ef#32 ∧
    decodeInstruction 0xe4dfe0ef#32 = some (.base (.JAL .x1 (-4532#21))) ∧
    pt3B + BitVec.ofNat 64 (4 * 130) + signExtend21 (-4532#21) = AutoLayout.SG_PC_hout_red := by
  exact ⟨rfl, rfl, by decide⟩

private theorem pt3_call_dm :
    signCode_precompute_t3[145]? = some 0xb59ff0ef#32 ∧
    decodeInstruction 0xb59ff0ef#32 = some (.base (.JAL .x1 (-1192#21))) ∧
    pt3B + BitVec.ofNat 64 (4 * 145) + signExtend21 (-1192#21) = AutoLayout.SG_PC_divmod_128_by_u32 := by
  exact ⟨rfl, rfl, by decide⟩

private theorem decode_sw_x5_x10_0 :
    decodeInstruction 0x00a2a023#32 = some (.base (.SW .x5 .x10 0#12)) := rfl

/-- Registers clobbered by `precompute_t3` (caller-saved only; `sp, s0..s5` preserved). -/
def pt3Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Registers clobbered inside the `pt3` body (`s0, s3, s4` plus caller-saved). -/
private def pt3BodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x28, .x29, .x30, .x31]

/-- Memory modified by `precompute_t3`. -/
def pt3Mem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1700), (0x2800, 0x2980), (0x2a00, 0x2a10),
   (0x20000, 0x44000), (0x50000, 0x50340), (sp.toNat - 144, sp.toNat)]

/-- Subtree memory (excluding `L3_AUTH1_MOD`, and splitting `TSTACK` and `T_3` explicitly). -/
private def pt3SubMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1700), (0x2800, 0x2980), (0x2a00, 0x2a10),
   (0x20000, 0x44000), (sp.toNat - 144, sp.toNat - 64)]

def PRECOMP_STEPS  : Nat := 30000000
def PRECOMP_CYCLES : Nat := 170000000

/-- Every entry of `t3` (`d < 9, i < 2^(9 - d)`) has `.toNat < MERKLE_RADIX` (and hence `< 2^128`). -/
def T3InMerkle (t3 : Nat → Nat → Node) : Prop :=
  ∀ d < 9, ∀ i < 2 ^ (9 - d), (t3 d i).toNat < MERKLE_RADIX

theorem T3InMerkle.lt_two_pow {t3 : Nat → Nat → Node} (h : T3InMerkle t3) {d i : Nat}
    (hd : d < 9) (hi : i < 2 ^ (9 - d)) : (t3 d i).toNat < 2 ^ 128 :=
  lt_trans (h d hd i hi) (by unfold MERKLE_RADIX; decide)

theorem merkleNodeOf_lt_merkleRadix (ans : BitVec 256) : (merkleNodeOf ans).toNat < MERKLE_RADIX := by
  rw [merkleNodeOf_toNat]
  have h := Nat.mod_lt (ans.extractLsb' 120 64).toNat (show 0 < 134 by decide)
  have hlo : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  unfold MERKLE_RADIX; omega

/-! ### 2. `TSTACK` and `T_3` address/frame helpers -/

private def tstackSlot (d : Nat) : Word := BitVec.ofNat 64 (0x1600 + 32 * d)

private theorem tstackSlot_toNat (d k : Nat) (hd : d < 8) (hk : k < 32) :
    (tstackSlot d + BitVec.ofNat 64 k).toNat = 0x1600 + 32 * d + k := by
  unfold tstackSlot; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem tstackSlot_valid (d k : Nat) (hd : d < 8) (hk : k < 32) (hk8 : k % 8 = 0) :
    accessValid (tstackSlot d + BitVec.ofNat 64 k) 8 = true :=
  accessValid_of_nat _ 8 (by rw [tstackSlot_toNat d k hd hk]; unfold MEMORY_BYTES; omega)
    (by rw [tstackSlot_toNat d k hd hk]; omega)

private theorem tstackSlot_eval (d : Nat) (hd : d < 8) :
    (0x1600#64 : Word) + (BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64)) = tstackSlot d := by
  rw [show (5#64 : Word).toNat % 64 = 5 from rfl, bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 from rfl,
      bv_ofNat_add]
  unfold tstackSlot; congr 1; ring

private theorem t3Slot_eval (d i : Nat) (hd : d < 9) (hi : i < 2 ^ (9 - d)) :
    ((0x20000#64 : Word) + (BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64))) +
      (BitVec.ofNat 64 i <<< ((5#64 : Word).toNat % 64)) = t3Slot d i := by
  have hp : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d ≤ 9 by omega)
  rw [show (14#64 : Word).toNat % 64 = 14 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
      bv_ofNat_shl, bv_ofNat_shl, show (0x20000#64 : Word) = BitVec.ofNat 64 0x20000 from rfl,
      bv_ofNat_add, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq; unfold t3Slot ADDR_T3; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem t3Slot_toNat32 (d i : Nat) (hd : d < 9) (hi : i < 2 ^ (9 - d)) (k : Nat) (hk : k < 32) :
    (t3Slot d i + BitVec.ofNat 64 k).toNat = 0x20000 + 0x4000 * d + 32 * i + k := by
  have hp : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d ≤ 9 by omega)
  unfold t3Slot ADDR_T3
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem t3Slot_valid (d i : Nat) (hd : d < 9) (hi : i < 2 ^ (9 - d)) (k : Nat) (hk : k ≤ 16) (hk8 : k % 8 = 0) :
    accessValid (t3Slot d i + BitVec.ofNat 64 k) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [t3Slot_toNat32 d i hd hi k (by omega)]; have : 2 ^ (9 - d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d ≤ 9 by omega); unfold MEMORY_BYTES; omega)
    (by rw [t3Slot_toNat32 d i hd hi k (by omega)]; omega)

private theorem t3Slot_ne (d₁ i₁ k₁ d₂ i₂ k₂ : Nat)
    (hd₁ : d₁ < 9) (hi₁ : i₁ < 2 ^ (9 - d₁)) (hk₁ : k₁ < 32)
    (hd₂ : d₂ < 9) (hi₂ : i₂ < 2 ^ (9 - d₂)) (hk₂ : k₂ < 32)
    (hne : d₁ ≠ d₂ ∨ i₁ ≠ i₂ ∨ k₁ ≠ k₂) :
    t3Slot d₁ i₁ + BitVec.ofNat 64 k₁ ≠ t3Slot d₂ i₂ + BitVec.ofNat 64 k₂ := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [t3Slot_toNat32 d₁ i₁ hd₁ hi₁ k₁ hk₁, t3Slot_toNat32 d₂ i₂ hd₂ hi₂ k₂ hk₂] at h
  have hp1 : 2 ^ (9 - d₁) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d₁ ≤ 9 by omega)
  have hp2 : 2 ^ (9 - d₂) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 - d₂ ≤ 9 by omega)
  rcases hne with hne | hne | hne <;> omega

private theorem hst_t3Slot_other {d₁ i₁ d₂ i₂ : Nat} {s t : MachineState}
    (hd₁ : d₁ < 9) (hi₁ : i₁ < 2 ^ (9 - d₁)) (hd₂ : d₂ < 9) (hi₂ : i₂ < 2 ^ (9 - d₂))
    (hne : d₁ ≠ d₂ ∨ i₁ ≠ i₂)
    (hoth : ∀ a, a ≠ t3Slot d₂ i₂ → a ≠ t3Slot d₂ i₂ + 8#64 → a ≠ t3Slot d₂ i₂ + 16#64 → t.getMem a = s.getMem a) :
    t.getMem (t3Slot d₁ i₁) = s.getMem (t3Slot d₁ i₁) ∧
    t.getMem (t3Slot d₁ i₁ + 8#64) = s.getMem (t3Slot d₁ i₁ + 8#64) ∧
    t.getMem (t3Slot d₁ i₁ + 16#64) = s.getMem (t3Slot d₁ i₁ + 16#64) := by
  have hne' : d₁ ≠ d₂ ∨ i₁ ≠ i₂ ∨ (0 : Nat) ≠ 0 := by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h)
  have h00 := t3Slot_ne d₁ i₁ 0 d₂ i₂ 0 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h08 := t3Slot_ne d₁ i₁ 0 d₂ i₂ 8 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h016 := t3Slot_ne d₁ i₁ 0 d₂ i₂ 16 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h80 := t3Slot_ne d₁ i₁ 8 d₂ i₂ 0 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h88 := t3Slot_ne d₁ i₁ 8 d₂ i₂ 8 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h816 := t3Slot_ne d₁ i₁ 8 d₂ i₂ 16 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h160 := t3Slot_ne d₁ i₁ 16 d₂ i₂ 0 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h168 := t3Slot_ne d₁ i₁ 16 d₂ i₂ 8 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have h1616 := t3Slot_ne d₁ i₁ 16 d₂ i₂ 16 hd₁ hi₁ (by decide) hd₂ hi₂ (by decide) (by rcases hne with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h00 h08 h016 h80 h160
  exact ⟨hoth _ h00 h08 h016, hoth _ h80 h88 h816, hoth _ h160 h168 h1616⟩

private theorem tstackSlot_ne (d₁ k₁ d₂ k₂ : Nat)
    (hd₁ : d₁ < 8) (hk₁ : k₁ < 32) (hd₂ : d₂ < 8) (hk₂ : k₂ < 32)
    (hne : d₁ ≠ d₂ ∨ k₁ ≠ k₂) :
    tstackSlot d₁ + BitVec.ofNat 64 k₁ ≠ tstackSlot d₂ + BitVec.ofNat 64 k₂ := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [tstackSlot_toNat d₁ k₁ hd₁ hk₁, tstackSlot_toNat d₂ k₂ hd₂ hk₂] at h
  rcases hne with hne | hne <;> omega

/-- Partial `T_3` predicate on a subtree `(k, baseIdx)`: holds for all `d < k` and
    `baseIdx * 2^(k - d) ≤ i < (baseIdx + 1) * 2^(k - d)`. -/
private def T3SubAt (k baseIdx : Nat) (tbl : Nat → Nat → Node) (s : MachineState) : Prop :=
  ∀ d < k, ∀ i, baseIdx * 2 ^ (k - d) ≤ i → i < (baseIdx + 1) * 2 ^ (k - d) →
    s.getMem (t3Slot d i) = nodeLo0 (tbl d i) ∧
    s.getMem (t3Slot d i + 8#64) = nodeLo1 (tbl d i) ∧
    s.getMem (t3Slot d i + 16#64) = BitVec.ofNat 64 (nodeHiBit (tbl d i))

/-- `T_3` slots outside a subtree `(k, baseIdx)` are unchanged. -/
private def T3EqOutside (k baseIdx : Nat) (s t : MachineState) : Prop :=
  ∀ d < 9, ∀ i < 2 ^ (9 - d),
    ¬ (d < k ∧ baseIdx * 2 ^ (k - d) ≤ i ∧ i < (baseIdx + 1) * 2 ^ (k - d)) →
    t.getMem (t3Slot d i) = s.getMem (t3Slot d i) ∧
    t.getMem (t3Slot d i + 8#64) = s.getMem (t3Slot d i + 8#64) ∧
    t.getMem (t3Slot d i + 16#64) = s.getMem (t3Slot d i + 16#64)

/-- `TSTACK[d]` unchanged for `d ≥ k`. -/
private def TStackEqGe (k : Nat) (s t : MachineState) : Prop :=
  ∀ d, k ≤ d → d < 8 →
    t.getMem (tstackSlot d) = s.getMem (tstackSlot d) ∧
    t.getMem (tstackSlot d + 8#64) = s.getMem (tstackSlot d + 8#64) ∧
    t.getMem (tstackSlot d + 16#64) = s.getMem (tstackSlot d + 16#64)

private def T3SubInMerkle (k baseIdx : Nat) (tbl : Nat → Nat → Node) : Prop :=
  ∀ d ≤ k, ∀ i, baseIdx * 2 ^ (k - d) ≤ i → i < (baseIdx + 1) * 2 ^ (k - d) →
    (tbl d i).toNat < MERKLE_RADIX

/-! ### 3. Pad-leaf step (`w[19..72)`, `416 ≤ leaf < 512`) -/

private theorem pt3PadLeaf_spec (skSeed : BitVec 128) (leaf : Nat)
    (hlf1 : 416 ≤ leaf) (hlf2 : leaf < 512)
    (s : MachineState) (hpc : s.pc = pt3B + BitVec.ofNat 64 (4 * 19))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 leaf)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (padLeafM skSeed 3 0 leaf) 220
      (fun t ans cost =>
        t.pc = pt3B + BitVec.ofNat 64 (4 * 72) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        RegsPreserved pt3Clob s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 220 ∧ cost.cycles ≤ 220 + ORACLE_QUERY_RISCV_CYCLES * 7) := by
  have hsubPrf : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 19)) pt3BlkPadPrf := CodeAt.sub codeAt_pt3 19 22 (by decide)
  have hsubHdr : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 42)) pt3BlkPadHdr := CodeAt.sub codeAt_pt3 42 19 (by decide)
  have hsubZp  : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 61)) hbtBlkLeafZp := by
    have : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 61)) (pt3Slice 61 3) := CodeAt.sub codeAt_pt3 61 3 (by decide)
    rwa [pt3_zp_eq] at this
  have hsubPre : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 64)) pt3BlkPadPre := CodeAt.sub codeAt_pt3 64 5 (by decide)
  have hsubRed : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 70)) hbtBlkRed56 := by
    have : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 70)) (pt3Slice 70 1) := CodeAt.sub codeAt_pt3 70 1 (by decide)
    rwa [pt3_red1_eq] at this
  -- 1. PRF query (`w[19..41)` + `w[41]` ecall)
  have hobl1 : pt3SymPadPrf.res.obligs s := by simp [Result.obligs, pt3SymPadPrf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_reloc pt3SymPadPrf pt3IndepPadPrf hsubPrf s hpc hobl1
  set s1 := pt3SymPadPrf.res.st.toState s (pt3SymPadPrf.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s1 := SymState.regsPreserved pt3PresPadPrf s _
  have hmem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [pt3SymPadPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 41) := by
    simp only [s1, SymState.toState_pc, pt3SymPadPrf.res, E.eval]; exact bv_reloc_idx pt3B 19 22
  have hs1_5  : s1.getReg .x5  = 0#64 := by simp [s1, pt3SymPadPrf.res, RegFile.get, E.eval]
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, pt3SymPadPrf.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, pt3SymPadPrf.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, pt3SymPadPrf.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc1 : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_pt3 41 0x00000073#32 rfl s1 hpc1, decode_ecall]
  have hval1 : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq1 : hashInput s1 = wirePrfHt 3 0 leaf 0 skSeed := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 (by decide) hs1_10 hs1_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf; apply mkQuery_congr; intro j hj
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [s1, SymState.toState_getMem, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs0, BitVec.add_zero]
      unfold packHdr0 TAG_PRF
      simp only [show (16#64 : Word).toNat % 64 = 16 from rfl, show (4096#64 : Word) + BitVec.ofNat 64 (8 * 0) = 4096#64 from rfl, ↓reduceIte]
      repeat (rw [if_neg (by decide)])
      rw [show (12289#64 : Word) = BitVec.ofNat 64 12289 from rfl, bv_or_shift_eq_add (k := 16) (by decide) (by decide) (by omega)]
      apply congrArg (BitVec.ofNat 64); omega
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hsk0]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hsk1]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [s1, pt3SymPadPrf.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hEc1 := SimRun.of_hash hfEc1 hs1_5 hval1 hq1
  unfold padLeafM
  refine (SimRun.steps_then (Steps.of_eq hst1 rfl rfl : Steps signImage s 22 22 s1)
    (SimRun.bind (m₂ := 190)
      (P₂ := fun _ _ _ t ans c =>
        t.pc = pt3B + BitVec.ofNat 64 (4 * 72) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        RegsPreserved pt3Clob s t ∧ MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        c.steps ≤ 190 ∧ c.cycles ≤ 190 + ORACLE_QUERY_RISCV_CYCLES * 6)
      hEc1 (fun s2 prfAns _ ⟨hs2_eq, _⟩ _ => by
      subst hs2_eq
      set s2 := writeHash s1 prfAns
      have hpc2 : s2.pc = pt3B + BitVec.ofNat 64 (4 * 42) := by rw [writeHash_pc, hpc1]; bv_omega
      have hreg2 : ∀ r, s2.getReg r = s1.getReg r := fun r => writeHash_getReg _ _ _
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 leaf := (hreg2 .x8).trans ((hreg1 .x8 (by decide)).trans hs0)
      have hhout2_raw := writeHash_getMem_words s1 prfAns
      rw [hs1_12] at hhout2_raw; simp only [ADDR_HOUT] at hhout2_raw
      have hhout2 : s2.getMem 4608#64 = prfAns.extractLsb' 0 64 ∧
          s2.getMem 4616#64 = prfAns.extractLsb' 64 64 ∧
          s2.getMem 4624#64 = prfAns.extractLsb' 128 64 ∧
          s2.getMem 4632#64 = prfAns.extractLsb' 192 64 := by
        simpa only [show (4608#64 : Word) + 8#64 = 4616#64 from rfl,
          show (4608#64 : Word) + 16#64 = 4624#64 from rfl,
          show (4608#64 : Word) + 24#64 = 4632#64 from rfl] using hhout2_raw
      have hmem2 : MemEqOutside [(0x1200, 0x1220)] s1 s2 := fun a ha => by
        have h1 := ha (0x1200, 0x1220) (by simp)
        apply writeHash_getMem_ne
        all_goals (rw [hs1_12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      -- 2. Header + copy 4 dwords (`w[42..61)`)
      have hobl3 : pt3SymPadHdr.res.obligs s2 := by simp [Result.obligs, pt3SymPadHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hst3 := symRun_reloc pt3SymPadHdr pt3IndepPadHdr hsubHdr s2 hpc2 hobl3
      set s3 := pt3SymPadHdr.res.st.toState s2 (pt3SymPadHdr.res.pc.eval s2 + (pt3B + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
      have hreg3 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s2 s3 := SymState.regsPreserved pt3PresPadHdr s2 _
      have hmem3 : MemEqOutside [(0x1000, 0x1030)] s2 s3 := by
        apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h1 := ha (0x1000, 0x1030) (by simp)
        simp only [pt3SymPadHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
      have hpc3 : s3.pc = pt3B + BitVec.ofNat 64 (4 * 61) := by
        simp only [s3, SymState.toState_pc, pt3SymPadHdr.res, E.eval]; exact bv_reloc_idx pt3B 42 19
      have hs3_28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 48 := by simp [s3, pt3SymPadHdr.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3_29 : s3.getReg .x29 = ADDR_HBUF + BitVec.ofNat 64 (48 + 8 * 42) := by simp [s3, pt3SymPadHdr.res, RegFile.get, E.eval, ADDR_HBUF]
      -- 3. Zero-pad 42 dwords (`w[61..64)`)
      obtain ⟨s4, hstZp, hpc4, hzMem, hreg4, hmem4⟩ :=
        zeroPadLoop_spec 61 hsubZp 42 48 s3 (by decide) (by decide) (by decide) hpc3 hs3_28 hs3_29
      -- 4. Pre-ecall (`w[64..69)`) + `hbtHashRed56_spec` (`w[69..72)`)
      have hst5 := symRun_reloc pt3SymPadPre pt3IndepPadPre hsubPre s4 hpc4 trivial
      set s5 := pt3SymPadPre.res.st.toState s4 (pt3SymPadPre.res.pc.eval s4 + (pt3B + BitVec.ofNat 64 (4 * 64) - 0x1000#64))
      have hreg5 : RegsPreserved [.x5, .x10, .x11, .x12] s4 s5 := SymState.regsPreserved pt3PresPadPre s4 _
      have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil pt3MemPadPre s4 _
      have hpc5 : s5.pc = pt3B + BitVec.ofNat 64 (4 * 69) := by
        simp only [s5, SymState.toState_pc, pt3SymPadPre.res, E.eval]; exact bv_reloc_idx pt3B 64 5
      have hs5_5  : s5.getReg .x5  = 0#64 := by simp [s5, pt3SymPadPre.res, RegFile.get, E.eval]
      have hs5_10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, pt3SymPadPre.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp [s5, pt3SymPadPre.res, RegFile.get, E.eval]
      have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, pt3SymPadPre.res, RegFile.get, E.eval, ADDR_HOUT]
      have hfEc2 : fetch signImage s5 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_pt3 69 0x00000073#32 rfl s5 hpc5, decode_ecall]
      have hval2 : hashArgumentsValid s5 = true :=
        hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 6 hs5_10 hs5_11 hs5_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      set nd0 := seedNode (prfAns.extractLsb' 0 128)
      set nd1 := seedNode (prfAns.extractLsb' 128 128)
      have hlo0 : nodeLo0 nd0 = prfAns.extractLsb' 0 64 := nodeLo0_seedNode_lo prfAns
      have hlo1 : nodeLo1 nd0 = prfAns.extractLsb' 64 64 := nodeLo1_seedNode_lo prfAns
      have hhi0 : nodeLo0 nd1 = prfAns.extractLsb' 128 64 := nodeLo0_seedNode_hi prfAns
      have hhi1 : nodeLo1 nd1 = prfAns.extractLsb' 192 64 := nodeLo1_seedNode_hi prfAns
      have hhm : hiMaskOf [nd0, nd1] = 0 := by
        unfold hiMaskOf; simp [nd0, nd1, nodeHiBit_seedNode]
      have hq2 : hashInput s5 = wireWotsLeaf 3 0 leaf [nd0, nd1] := by
        rw [hashInput_eq_mkQuery s5 ADDR_HBUF 6 (by decide) hs5_10 hs5_11 (by decide) (by decide)]
        unfold wireWotsLeaf wireCircuit; simp only [show htWotsLeafBlocks 3 = 6 from rfl]
        apply mkQuery_congr; intro j hj
        rw [hmem5]
        by_cases hj6 : j < 6
        · rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hjc with rfl|rfl|rfl|rfl|rfl|rfl
          · simp only [s3, SymState.toState_getMem, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_8, BitVec.add_zero]
            rw [hhm]; unfold packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF
            simp only [show (16#64 : Word).toNat % 64 = 16 from rfl,
              show (4096#64 : Word) + BitVec.ofNat 64 (8 * 0) = 4096#64 from rfl, ↓reduceIte]
            repeat (rw [if_neg (by decide)])
            rw [show (12544#64 : Word) = BitVec.ofNat 64 12544 from rfl,
                bv_or_shift_eq_add (k := 16) (by decide) (by decide) (by omega)]
            apply congrArg (BitVec.ofNat 64); omega
          · simp [s3, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
          · simp [s3, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hhout2.1, hlo0, nodesPayloadWord]
          · simp [s3, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hhout2.2.1, hlo1, nodesPayloadWord]
          · simp [s3, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hhout2.2.2.1, hhi0, nodesPayloadWord]
          · simp [s3, pt3SymPadHdr.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hhout2.2.2.2, hhi1, nodesPayloadWord]
        · have hz := hzMem (j - 6) (by omega)
          rw [show 48 + 8 * (j - 6) = 8 * j by omega] at hz; rw [hz]
          have h0 : j ≠ 0 := by omega
          have h1 : j ≠ 1 := by omega
          simp [h0, h1, nodesPayloadWord, List.getElem?_eq_none (show ([nd0, nd1] : List Node).length ≤ (j - 2) / 2 by simp; omega)]
      have hHR := hbtHashRed56_spec pt3B_al 69 codeAt_houtRed_sign hsubRed
        (Steps.of_jal_ra_code codeAt_pt3 71 0xf39fe0ef#32 (-4296#21) pt3_call_hr1.1 pt3_call_hr1.2.1
          (pt3B + BitVec.ofNat 64 (4 * 72)) AutoLayout.SG_PC_hout_red (by decide) pt3_call_hr1.2.2)
        s5 hpc5 hfEc2 hs5_5 hval2 hq2 hs5_12
      have hst25 : Steps signImage s2 (19 + 3 * 42 + 5) (19 + 3 * 42 + 5) s5 :=
        Steps.of_eq ((hst3.trans hstZp).trans hst5) rfl rfl
      refine (SimRun.steps_then hst25 hHR).conseq (m₂ := 190) (by omega) ?_
      rintro t ans c ⟨cHR, ⟨htpc, h14, h15, h16, _, hregHR, hmemHR, hstHR, hcyHR⟩, _, rfl⟩ _
      have hreg05 : RegsPreserved pt3Clob s s5 := fun r hr => by
        rw [hreg5 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl <;> decide),
            hreg4 r (by intro h; apply hr; simp at h; subst h; decide),
            hreg3 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide),
            hreg2 r,
            hreg1 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      have hmem05 : MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s s5 := fun a ha => by
        have ha1 := ha (0x1000, 0x1180) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem5, hmem4 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem3 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]
      have hblk6 : (wireWotsLeaf 3 0 leaf [nd0, nd1]).blocks = 6 := by rw [blocks_wireWotsLeaf]; rfl
      refine ⟨htpc, h14, h15, h16,
        hreg05.trans hregHR (fun _ h => h) (by decide),
        hmem05.trans (fun a ha => hmemHR a (fun r hr => by simp at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp))),
        by simp only [ExecCost.add]; omega, by rw [hblk6] at hcyHR; simp only [ExecCost.add]; omega⟩))).conseq
    (m₂ := 220) (by omega) ?_
  rintro t ans c ⟨c0, ⟨s2, prfAns, c1, c2, ⟨_, hc1⟩, _, ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
  have hblk1 : (wirePrfHt 3 0 leaf 0 skSeed).blocks = 1 := by unfold wirePrfHt wirePrf mkQuery; rfl
  rw [hc1, hblk1] at *
  exact ⟨h1, h2, h3, h4, h5, h6, by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

/-! ### 4. Climb/push/merge steps and recursive `pt3Subtree_spec` -/

private theorem pt3StoreT3_spec (d idx : Nat) (nd : Node)
    (hd : d < 9) (hi : idx < 2 ^ (9 - d))
    (s : MachineState) (hpc : s.pc = pt3B + BitVec.ofNat 64 (4 * 74))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t, Steps signImage s 10 10 t ∧
      t.pc = (if d = 8 then pt3B + BitVec.ofNat 64 (4 * 133) else pt3B + BitVec.ofNat 64 (4 * 84)) ∧
      t.getMem (t3Slot d idx) = nodeLo0 nd ∧
      t.getMem (t3Slot d idx + 8#64) = nodeLo1 nd ∧
      t.getMem (t3Slot d idx + 16#64) = BitVec.ofNat 64 (nodeHiBit nd) ∧
      (∀ a, a ≠ t3Slot d idx → a ≠ t3Slot d idx + 8#64 → a ≠ t3Slot d idx + 16#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6] s t := by
  have hsub : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 74)) pt3BlkStoreT3 := CodeAt.sub codeAt_pt3 74 10 (by decide)
  have hslot := t3Slot_eval d idx hd hi
  have hslot0 : BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64) + 131072#64 + BitVec.ofNat 64 idx <<< ((5#64 : Word).toNat % 64) = t3Slot d idx := by
    rw [← hslot]; bv_omega
  have hslot8 : BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64) + 131072#64 + BitVec.ofNat 64 idx <<< ((5#64 : Word).toNat % 64) + 8#64 = t3Slot d idx + 8#64 := by
    rw [← hslot]; bv_omega
  have hslot16 : BitVec.ofNat 64 d <<< ((14#64 : Word).toNat % 64) + 131072#64 + BitVec.ofNat 64 idx <<< ((5#64 : Word).toNat % 64) + 16#64 = t3Slot d idx + 16#64 := by
    rw [← hslot]; bv_omega
  have hobl : pt3SymStoreT3.res.obligs s := by
    simp only [Result.obligs, pt3SymStoreT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3, hs4, hslot0, hslot8, hslot16, BitVec.add_zero]
    exact ⟨t3Slot_valid d idx hd hi 16 (by decide) (by decide),
           t3Slot_valid d idx hd hi 8 (by decide) (by decide),
           by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using t3Slot_valid d idx hd hi 0 (by decide) (by decide)⟩
  have hst := symRun_reloc pt3SymStoreT3 pt3IndepStoreT3 hsub s hpc hobl
  set t := pt3SymStoreT3.res.st.toState s (pt3SymStoreT3.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 74) - 0x1000#64))
  have hne08  := t3Slot_ne d idx 0  d idx 8  hd hi (by decide) hd hi (by decide) (Or.inr (Or.inr (by decide)))
  have hne016 := t3Slot_ne d idx 0  d idx 16 hd hi (by decide) hd hi (by decide) (Or.inr (Or.inr (by decide)))
  have hne816 := t3Slot_ne d idx 8  d idx 16 hd hi (by decide) hd hi (by decide) (Or.inr (Or.inr (by decide)))
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hne08 hne016
  have hmem_eval : ∀ a, t.getMem a =
      if a = t3Slot d idx + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
      if a = t3Slot d idx + 8#64 then nodeLo1 nd else
      if a = t3Slot d idx then nodeLo0 nd else s.getMem a := by
    intro a; dsimp only [t]; rw [SymState.toState_getMem]
    simp only [pt3SymStoreT3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3, hs4, ha4, ha5, ha6, hslot0, hslot8, hslot16, BitVec.add_zero]
  have hpc_t : t.pc = (if d = 8 then pt3B + BitVec.ofNat 64 (4 * 133) else pt3B + BitVec.ofNat 64 (4 * 84)) := by
    simp only [t, SymState.toState_pc, pt3SymStoreT3.res, E.eval, BinOp.eval, CmpOp.eval, hs3]
    by_cases hd8 : d = 8
    · subst hd8; simp only [show (BitVec.ofNat 64 8 == 8#64) = true from rfl, ↓reduceIte]; exact bv_reloc_idx pt3B 74 59
    · have hne : (BitVec.ofNat 64 d == 8#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; apply hd8
        have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_small (by omega)] at this; exact this
      simp only [hd8, hne, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_idx pt3B 74 10
  refine ⟨t, Steps.of_eq hst rfl rfl, hpc_t,
    by rw [hmem_eval, if_neg hne016, if_neg hne08, if_pos rfl],
    by rw [hmem_eval, if_neg hne816, if_pos rfl],
    by rw [hmem_eval, if_pos rfl],
    fun a h0 h8 h16 => by rw [hmem_eval, if_neg h16, if_neg h8, if_neg h0],
    SymState.regsPreserved pt3PresStoreT3 s _⟩

private theorem pt3PushAndNext_spec (d idx leaf : Nat) (nd : Node)
    (hd : d < 8) (heven : idx % 2 = 0) (hlf : leaf + 1 < 512)
    (s : MachineState) (hpc : s.pc = pt3B + BitVec.ofNat 64 (4 * 84))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 leaf)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 512)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 idx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t, Steps signImage s 12 12 t ∧
      t.pc = pt3B + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x8 = BitVec.ofNat 64 (leaf + 1) ∧
      t.getMem (tstackSlot d) = nodeLo0 nd ∧
      t.getMem (tstackSlot d + 8#64) = nodeLo1 nd ∧
      t.getMem (tstackSlot d + 16#64) = BitVec.ofNat 64 (nodeHiBit nd) ∧
      (∀ a, a ≠ tstackSlot d → a ≠ tstackSlot d + 8#64 → a ≠ tstackSlot d + 16#64 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x5, .x6, .x8] s t := by
  have hsubPar : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 84)) pt3BlkParity := CodeAt.sub codeAt_pt3 84 2 (by decide)
  have hsubPush : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 86)) pt3BlkPush := CodeAt.sub codeAt_pt3 86 8 (by decide)
  have hsubNx : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 133)) pt3BlkNextLeaf := CodeAt.sub codeAt_pt3 133 2 (by decide)
  have hstPar := symRun_reloc pt3SymParity pt3IndepParity hsubPar s hpc trivial
  set s1 := pt3SymParity.res.st.toState s (pt3SymParity.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved pt3PresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pt3MemParity s _
  have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 86) := by
    simp only [s1, SymState.toState_pc, pt3SymParity.res, E.eval, BinOp.eval, CmpOp.eval, hs4]
    have h0 : BitVec.ofNat 64 idx &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]; simp [BitVec.toNat_ofNat]; omega
    rw [h0]; unfold pt3B; decide
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 d := (hreg1 .x19 (by decide)).trans hs3
  have hs1_14 : s1.getReg .x14 = nodeLo0 nd := (hreg1 .x14 (by decide)).trans ha4
  have hs1_15 : s1.getReg .x15 = nodeLo1 nd := (hreg1 .x15 (by decide)).trans ha5
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := (hreg1 .x16 (by decide)).trans ha6
  have hslot := tstackSlot_eval d hd
  have hslot0 : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5632#64 = tstackSlot d := by rw [← hslot]; bv_omega
  have hslot8 : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5640#64 = tstackSlot d + 8#64 := by rw [← hslot]; bv_omega
  have hslot16 : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5648#64 = tstackSlot d + 16#64 := by rw [← hslot]; bv_omega
  have hoblPush : pt3SymPush.res.obligs s1 := by
    simp only [Result.obligs, pt3SymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_19, hslot0, hslot8, hslot16, BitVec.add_zero]
    exact ⟨tstackSlot_valid d 16 hd (by decide) (by decide),
           tstackSlot_valid d 8 hd (by decide) (by decide),
           by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using tstackSlot_valid d 0 hd (by decide) (by decide)⟩
  have hstPush := symRun_reloc pt3SymPush pt3IndepPush hsubPush s1 hpc1 hoblPush
  set s2 := pt3SymPush.res.st.toState s1 (pt3SymPush.res.pc.eval s1 + (pt3B + BitVec.ofNat 64 (4 * 86) - 0x1000#64))
  have hreg2 : RegsPreserved [.x5, .x6] s1 s2 := SymState.regsPreserved pt3PresPush s1 _
  have hpc2 : s2.pc = pt3B + BitVec.ofNat 64 (4 * 133) := by
    simp only [s2, SymState.toState_pc, pt3SymPush.res, E.eval]; exact bv_reloc_idx pt3B 86 47
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 leaf := (hreg2 .x8 (by decide)).trans ((hreg1 .x8 (by decide)).trans hs0)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 512 := (hreg2 .x9 (by decide)).trans ((hreg1 .x9 (by decide)).trans hs1)
  have hstNx := symRun_reloc pt3SymNextLeaf pt3IndepNextLeaf hsubNx s2 hpc2 trivial
  set s3 := pt3SymNextLeaf.res.st.toState s2 (pt3SymNextLeaf.res.pc.eval s2 + (pt3B + BitVec.ofNat 64 (4 * 133) - 0x1000#64))
  have hreg3 : RegsPreserved [.x8] s2 s3 := SymState.regsPreserved pt3PresNextLeaf s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil pt3MemNextLeaf s2 _
  have hpc3 : s3.pc = pt3B + BitVec.ofNat 64 (4 * 11) := by
    simp only [s3, SymState.toState_pc, pt3SymNextLeaf.res, E.eval, BinOp.eval, CmpOp.eval, hs2_8, hs2_9]
    have hlt : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) (BitVec.ofNat 64 512) = true := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact (bv_ofNat_slt_small (by omega) (by decide)).trans (by simp [hlf])
    rw [hlt]; simp only [↓reduceIte]; unfold pt3B; decide
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 (leaf + 1) := by
    simp only [s3, SymState.toState_getReg, pt3SymNextLeaf.res, RegFile.get, E.eval, BinOp.eval, hs2_8]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hne08  := tstackSlot_ne d 0  d 8  hd (by decide) hd (by decide) (Or.inr (by decide))
  have hne016 := tstackSlot_ne d 0  d 16 hd (by decide) hd (by decide) (Or.inr (by decide))
  have hne816 := tstackSlot_ne d 8  d 16 hd (by decide) hd (by decide) (Or.inr (by decide))
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hne08 hne016
  have hmem_eval : ∀ a, s3.getMem a =
      if a = tstackSlot d + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
      if a = tstackSlot d + 8#64 then nodeLo1 nd else
      if a = tstackSlot d then nodeLo0 nd else s.getMem a := by
    intro a; rw [hmem3]; dsimp only [s2]; rw [SymState.toState_getMem]
    simp only [pt3SymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_19, hs1_14, hs1_15, hs1_16, hslot0, hslot8, hslot16, BitVec.add_zero, hmem1]
  refine ⟨s3, Steps.of_eq ((hstPar.trans hstPush).trans hstNx) rfl rfl, hpc3, hs3_8,
    by rw [hmem_eval, if_neg hne016, if_neg hne08, if_pos rfl],
    by rw [hmem_eval, if_neg hne816, if_pos rfl],
    by rw [hmem_eval, if_pos rfl],
    fun a h0 h8 h16 => by rw [hmem_eval, if_neg h16, if_neg h8, if_neg h0],
    (hreg1.trans (c := [.x5, .x6]) hreg2 (by decide) (by decide)).trans hreg3 (by decide) (by decide)⟩

private theorem pt3Merge_spec (d baseIdx : Nat) (leftNd rightNd : Node)
    (hd : d < 8) (hb : baseIdx < 2 ^ (8 - d))
    (s : MachineState) (hpc : s.pc = pt3B + BitVec.ofNat 64 (4 * 84))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ha4 : s.getReg .x14 = nodeLo0 rightNd)
    (ha5 : s.getReg .x15 = nodeLo1 rightNd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit rightNd))
    (hts0 : s.getMem (tstackSlot d) = nodeLo0 leftNd)
    (hts8 : s.getMem (tstackSlot d + 8#64) = nodeLo1 leftNd)
    (hts16 : s.getMem (tstackSlot d + 16#64) = BitVec.ofNat 64 (nodeHiBit leftNd)) :
    SimRun signImage s (hQuery (wireH 3 0 baseIdx d leftNd rightNd)) 65
      (fun t ans cost =>
        t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧
        t.getReg .x19 = BitVec.ofNat 64 (d + 1) ∧
        t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x20, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 65 ∧ cost.cycles ≤ 65 + ORACLE_QUERY_RISCV_CYCLES) := by
  have hsubPar : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 84)) pt3BlkParity := CodeAt.sub codeAt_pt3 84 2 (by decide)
  have hsubMrg : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 94)) pt3BlkMerge := CodeAt.sub codeAt_pt3 94 34 (by decide)
  have hsubRed : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 129)) hbtBlkRed56 := by
    have : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 129)) (pt3Slice 129 1) := CodeAt.sub codeAt_pt3 129 1 (by decide)
    rwa [pt3_red2_eq] at this
  have hsubNx  : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 131)) pt3BlkClimbNx := CodeAt.sub codeAt_pt3 131 2 (by decide)
  have hstPar := symRun_reloc pt3SymParity pt3IndepParity hsubPar s hpc trivial
  set s1 := pt3SymParity.res.st.toState s (pt3SymParity.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved pt3PresParity s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pt3MemParity s _
  have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 94) := by
    simp only [s1, SymState.toState_pc, pt3SymParity.res, E.eval, BinOp.eval, CmpOp.eval, hs4]
    have h1 : BitVec.ofNat 64 (2 * baseIdx + 1) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]; simp [BitVec.toNat_ofNat]
    rw [h1]; unfold pt3B; decide
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 d := (hreg1 .x19 (by decide)).trans hs3
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (2 * baseIdx + 1) := (hreg1 .x20 (by decide)).trans hs4
  have hs1_14 : s1.getReg .x14 = nodeLo0 rightNd := (hreg1 .x14 (by decide)).trans ha4
  have hs1_15 : s1.getReg .x15 = nodeLo1 rightNd := (hreg1 .x15 (by decide)).trans ha5
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit rightNd) := (hreg1 .x16 (by decide)).trans ha6
  have hslot := tstackSlot_eval d hd
  have hslot0 : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5632#64 = tstackSlot d := by rw [← hslot]; bv_omega
  have hslot8_m : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5640#64 = tstackSlot d + 8#64 := by rw [← hslot]; bv_omega
  have hslot16_m : BitVec.ofNat 64 d <<< ((5#64 : Word).toNat % 64) + 5648#64 = tstackSlot d + 16#64 := by rw [← hslot]; bv_omega
  have hoblMrg : pt3SymMerge.res.obligs s1 := by
    simp only [Result.obligs, pt3SymMerge.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_19, hslot0, hslot8_m, hslot16_m, BitVec.add_zero]
    exact ⟨tstackSlot_valid d 16 hd (by decide) (by decide),
           tstackSlot_valid d 8 hd (by decide) (by decide),
           by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using tstackSlot_valid d 0 hd (by decide) (by decide)⟩
  have hstMrg := symRun_reloc pt3SymMerge pt3IndepMerge hsubMrg s1 hpc1 hoblMrg
  set s2 := pt3SymMerge.res.st.toState s1 (pt3SymMerge.res.pc.eval s1 + (pt3B + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
  have hreg2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20, .x28, .x29, .x30] s1 s2 :=
    SymState.regsPreserved pt3PresMerge s1 _
  have hmem2 : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [pt3SymMerge.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hpc2 : s2.pc = pt3B + BitVec.ofNat 64 (4 * 128) := by
    simp only [s2, SymState.toState_pc, pt3SymMerge.res, E.eval]; exact bv_reloc_idx pt3B 94 34
  have hsr : BitVec.ofNat 64 (2 * baseIdx + 1) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 baseIdx := by
    have h2p : 2 ^ (8 - d) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 - d ≤ 8 by omega)
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shr (by omega)]; congr 1; omega
  have hs2_5  : s2.getReg .x5  = 0#64 := by simp [s2, pt3SymMerge.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, pt3SymMerge.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, pt3SymMerge.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, pt3SymMerge.res, RegFile.get, E.eval, ADDR_HOUT]
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 d := (hreg2 .x19 (by decide)).trans hs1_19
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 baseIdx := by
    simp only [s2, SymState.toState_getReg, pt3SymMerge.res, RegFile.get, E.eval, BinOp.eval, hs1_20, hsr]
  have hfEc : fetch signImage s2 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_pt3 128 0x00000073#32 rfl s2 hpc2, decode_ecall]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s2 = wireH 3 0 baseIdx d leftNd rightNd := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 (by decide) hs2_10 hs2_11 (by decide) (by decide)]
    unfold wireH wireCircuit; apply mkQuery_congr; intro j hj
    have hj8 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hj8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [s2, SymState.toState_getMem, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF,
        hs1_19, hs1_20, hs1_16, hslot0, hslot8_m, hslot16_m, hmem1, hts16, hsr, BitVec.add_zero]
      have h2p : 2 ^ (8 - d) ≤ 256 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 - d ≤ 8 by omega)
      have hnL : nodeHiBit leftNd < 2 := by unfold nodeHiBit; split <;> decide
      have hnR : nodeHiBit rightNd < 2 := by unfold nodeHiBit; split <;> decide
      have hhm : hiMaskOf [leftNd, rightNd] = nodeHiBit leftNd + 2 * nodeHiBit rightNd := by
        unfold hiMaskOf; simp; omega
      rw [hhm]; unfold packHdr0 TAG_CIRCUIT KIND_H_HT
      simp only [show (16#64 : Word).toNat % 64 = 16 from rfl,
        show (28#64 : Word).toNat % 64 = 28 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl,
        show (41#64 : Word).toNat % 64 = 41 from rfl,
        show (4096#64 : Word) + BitVec.ofNat 64 (8 * 0) = 4096#64 from rfl, ↓reduceIte]
      repeat (rw [if_neg (by decide)])
      rw [show (12800#64 : Word) = BitVec.ofNat 64 12800 from rfl,
          bv_or_shift_eq_add (k := 16) (by decide) (by decide) (by omega),
          bv_or_shift_eq_add (k := 28) (by omega) (by decide) (by omega),
          bv_or_shift_eq_add (k := 40) (by omega) (by decide) (by omega),
          bv_or_shift_eq_add (k := 41) (by omega) (by decide) (by omega)]
      apply congrArg (BitVec.ofNat 64); omega
    · simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · have hslot_c : ((BitVec.ofNat 64 d <<< 5) + 5632#64) = tstackSlot d := by
        rw [← hslot, show (5#64 : Word).toNat % 64 = 5 from rfl]; bv_omega
      rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 4112#64 by decide]
      simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_19, hslot_c, hmem1, hts0, nodesPayloadWord]
    · have hslot8 : ((BitVec.ofNat 64 d <<< 5) + 5640#64) = tstackSlot d + 8#64 := by
        rw [← hslot, show (5#64 : Word).toNat % 64 = 5 from rfl]; bv_omega
      rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 4120#64 by decide]
      simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, hs1_19, hslot8, hmem1, hts8, nodesPayloadWord]
    · simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs1_14, nodesPayloadWord]
    · simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs1_15, nodesPayloadWord]
    · simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [s2, pt3SymMerge.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
  have hHR := hbtHashRed56_spec pt3B_al 128 codeAt_houtRed_sign hsubRed
    (Steps.of_jal_ra_code codeAt_pt3 130 0xe4dfe0ef#32 (-4532#21) pt3_call_hr2.1 pt3_call_hr2.2.1
      (pt3B + BitVec.ofNat 64 (4 * 131)) AutoLayout.SG_PC_hout_red (by decide) pt3_call_hr2.2.2)
    s2 hpc2 hfEc hs2_5 hval hq hs2_12
  refine (SimRun.steps_then (Steps.of_eq (hstPar.trans hstMrg) rfl rfl : Steps signImage s 36 36 s2)
    (SimRun.then_steps (k := 2) (cyc := 2)
      (f := fun s3 => pt3SymClimbNx.res.st.toState s3 (pt3SymClimbNx.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 131) - 0x1000#64)))
      hHR (fun s3 _ _ ⟨hs3_pc, _, _, _, _, _, _, _, _⟩ _ =>
        Steps.of_eq (symRun_reloc pt3SymClimbNx pt3IndepClimbNx hsubNx s3 hs3_pc trivial) rfl rfl))).conseq
    (m₂ := 65) (by omega) ?_
  rintro t ans c ⟨c0, ⟨s3, c1, ⟨hs3_pc, hs3_14, hs3_15, hs3_16, _, hregHR, hmemHR, hstHR, hcyHR⟩, _, ht_eq, rfl⟩, _, rfl⟩ _
  have hregNx : RegsPreserved [.x19] s3 t := by rw [ht_eq]; exact SymState.regsPreserved pt3PresClimbNx s3 _
  have hmemNx : ∀ a, t.getMem a = s3.getMem a := fun a => by rw [ht_eq]; exact SymState.memEq_of_nil pt3MemClimbNx s3 _ a
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 d := (hregHR .x19 (by decide)).trans hs2_19
  have hblk1 : (wireH 3 0 baseIdx d leftNd rightNd).blocks = 1 := by unfold wireH wireCircuit mkQuery; rfl
  refine ⟨by rw [ht_eq]; simp only [SymState.toState_pc, pt3SymClimbNx.res, E.eval]; unfold pt3B; decide,
    by rw [ht_eq]; simp only [SymState.toState_getReg, pt3SymClimbNx.res, RegFile.get, E.eval, BinOp.eval, hs3_19]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    (hregNx .x20 (by decide)).trans ((hregHR .x20 (by decide)).trans hs2_20),
    (hregNx .x14 (by decide)).trans hs3_14,
    (hregNx .x15 (by decide)).trans hs3_15,
    (hregNx .x16 (by decide)).trans hs3_16,
    (((hreg1.mono (by decide)).trans hreg2 (fun _ h => h) (by decide)).trans hregHR (fun _ h => h) (by decide)).trans hregNx (fun _ h => h) (by decide),
    fun a ha => by
      rw [hmemNx, hmemHR a (fun r hr => by simp at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp)),
          hmem2 a (fun r hr => by simp at hr; rw [hr]; exact ha (0x1000, 0x1040) (by simp)), hmem1],
    by simp only [ExecCost.add]; omega, by rw [hblk1] at hcyHR; simp only [ExecCost.add]; omega⟩

private theorem treehashTblM_succ (skSeed : BitVec 128) (k baseIdx : Nat) :
    treehashTblM skSeed 3 0 (k + 1) baseIdx =
      (treehashTblM skSeed 3 0 k (2 * baseIdx) >>= fun lRes =>
       treehashTblM skSeed 3 0 k (2 * baseIdx + 1) >>= fun rRes =>
       hQuery (wireH 3 0 baseIdx k (merkleNodeOf lRes.1) (merkleNodeOf rRes.1)) >>= fun ans =>
       pure (ans, fun d i =>
         if d = k + 1 ∧ i = baseIdx then merkleNodeOf ans
         else if d ≤ k ∧ i < (2 * baseIdx + 1) * 2 ^ (k - d) then lRes.2 d i else rRes.2 d i)) := rfl

private theorem pt3Subtree_spec (skSeed : BitVec 128) (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x50340 ≤ sp.toNat - 144) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ k baseIdx (s : MachineState),
      k ≤ 8 → (baseIdx + 1) * 2 ^ k ≤ 512 →
      s.pc = pt3B + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x2 = sp - 64#64 →
      s.getReg .x8 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x9 = BitVec.ofNat 64 512 →
      s.getReg .x18 = BitVec.ofNat 64 416 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      SimRun signImage s (treehashTblM skSeed 3 0 k baseIdx) (2 ^ k * 56500 - 200)
        (fun t res cost =>
          t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧
          t.getReg .x8 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x19 = BitVec.ofNat 64 k ∧
          t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          res.2 k baseIdx = merkleNodeOf res.1 ∧
          T3SubAt k baseIdx res.2 t ∧
          T3SubInMerkle k baseIdx res.2 ∧
          T3EqOutside k baseIdx s t ∧
          TStackEqGe k s t ∧
          RegsPreserved pt3BodyClob s t ∧
          MemEqOutside (pt3SubMem sp) s t ∧
          cost.steps ≤ 2 ^ k * 56500 - 200 ∧
          cost.cycles ≤ 2 ^ k * 316500 - 500) := by
  intro k
  induction k with
  | zero =>
    intro baseIdx s _ hb hpc hsp2 hs0 hs1 hs2 hsk0 hsk1
    simp only [Nat.pow_zero, Nat.mul_one] at hb hs0 ⊢
    have hsubBr : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 11)) pt3BlkBr := CodeAt.sub codeAt_pt3 11 1 (by decide)
    have hsubRdy : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 72)) pt3BlkReady := CodeAt.sub codeAt_pt3 72 2 (by decide)
    have hstBr := symRun_reloc pt3SymBr pt3IndepBr hsubBr s hpc trivial
    set s1 := pt3SymBr.res.st.toState s (pt3SymBr.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hreg1 : RegsPreserved [] s s1 := SymState.regsPreserved pt3PresBr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pt3MemBr s _
    have hslt : BitVec.slt (BitVec.ofNat 64 baseIdx) (BitVec.ofNat 64 416) = decide (baseIdx < 416) :=
      bv_ofNat_slt_small (by omega) (by decide)
    have hrdy : ∀ (s3 : MachineState) (ans : BitVec 256),
        s3.pc = pt3B + BitVec.ofNat 64 (4 * 72) →
        s3.getReg .x8 = BitVec.ofNat 64 baseIdx →
        s3.getReg .x14 = nodeLo0 (merkleNodeOf ans) →
        s3.getReg .x15 = nodeLo1 (merkleNodeOf ans) →
        s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) →
        ∃ t, Steps signImage s3 2 2 t ∧
          t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧
          t.getReg .x8 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
          RegsPreserved [.x19, .x20] s3 t ∧ (∀ a, t.getMem a = s3.getMem a) := by
      intro s3 ans hpc3 hs3_8 hs3_14 hs3_15 hs3_16
      have hstR := symRun_reloc pt3SymReady pt3IndepReady hsubRdy s3 hpc3 trivial
      set t := pt3SymReady.res.st.toState s3 (pt3SymReady.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 72) - 0x1000#64))
      have hregR : RegsPreserved [.x19, .x20] s3 t := SymState.regsPreserved pt3PresReady s3 _
      refine ⟨t, Steps.of_eq hstR rfl rfl,
        by simp only [t, SymState.toState_pc, pt3SymReady.res, E.eval]; exact bv_reloc_idx pt3B 72 2,
        (hregR .x8 (by decide)).trans hs3_8,
        by simp [t, pt3SymReady.res, RegFile.get, E.eval],
        by simp [t, pt3SymReady.res, RegFile.get, E.eval, hs3_8],
        (hregR .x14 (by decide)).trans hs3_14, (hregR .x15 (by decide)).trans hs3_15, (hregR .x16 (by decide)).trans hs3_16,
        hregR, SymState.memEq_of_nil pt3MemReady s3 _⟩
    unfold treehashTblM
    by_cases hlt : baseIdx < 416
    · rw [if_pos (show baseIdx < htN 3 by unfold htN; exact hlt)]
      have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 12) := by
        simp only [s1, SymState.toState_pc, pt3SymBr.res, E.eval, BinOp.eval, CmpOp.eval, hs0, hs2, hslt, hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx pt3B 11 1
      have hsubCsl : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 12)) pt3BlkCslPre := CodeAt.sub codeAt_pt3 12 5 (by decide)
      have hsubJR : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 18)) pt3BlkJReady := CodeAt.sub codeAt_pt3 18 1 (by decide)
      have hstPre := symRun_reloc pt3SymCslPre pt3IndepCslPre hsubCsl s1 hpc1 trivial
      set s2 := pt3SymCslPre.res.st.toState s1 (pt3SymCslPre.res.pc.eval s1 + (pt3B + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
      have hreg2 : RegsPreserved [.x10, .x11, .x12, .x13, .x14] s1 s2 := SymState.regsPreserved pt3PresCslPre s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil pt3MemCslPre s1 _
      have hpc2 : s2.pc = pt3B + BitVec.ofNat 64 (4 * 17) := by
        simp only [s2, SymState.toState_pc, pt3SymCslPre.res, E.eval]; exact bv_reloc_idx pt3B 12 5
      have hjal := Steps.of_jal_ra_code codeAt_pt3 17 0xdc5ff0ef#32 (-572#21) pt3_call_csl.1 pt3_call_csl.2.1
        (pt3B + BitVec.ofNat 64 (4 * 18)) AutoLayout.SG_PC_compute_single_ht_leaf (by decide) pt3_call_csl.2.2 s2 hpc2
      set s3 := (s2.setReg .x1 (pt3B + BitVec.ofNat 64 (4 * 18))).setPC AutoLayout.SG_PC_compute_single_ht_leaf
      have hpc3 : s3.pc = AutoLayout.SG_PC_compute_single_ht_leaf := rfl
      have hsp3 : s3.getReg .x2 = sp - 64#64 := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hreg2 .x2 (by decide), hreg1 .x2 (by decide), hsp2]
      have hsp3_nat : (s3.getReg .x2).toNat = sp.toNat - 64 := by
        rw [hsp3, BitVec.toNat_sub, show (64#64 : Word).toNat = 64 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
      have hcs := computeSingleHtLeaf_spec skSeed 3 0 baseIdx (by decide) (by omega) s3 hpc3
        (by omega) (by omega) (by unfold MEMORY_BYTES at hsp_hi ⊢; omega)
        (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [s2, pt3SymCslPre.res, RegFile.get, E.eval])
        (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [s2, pt3SymCslPre.res, RegFile.get, E.eval])
        (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [s2, pt3SymCslPre.res, RegFile.get, E.eval, hreg1 .x8 (by decide), hs0])
        (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [s2, pt3SymCslPre.res, RegFile.get, E.eval, htL])
        (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [s2, pt3SymCslPre.res, RegFile.get, E.eval, htW])
        (by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2, hmem1, hsk0])
        (by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2, hmem1, hsk1])
      have hst03 : Steps signImage s 7 7 s3 := Steps.of_eq ((hstBr.trans hstPre).trans hjal) rfl rfl
      have hmem03 : ∀ a, s3.getMem a = s.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2, hmem1]
      have hreg03 : RegsPreserved pt3BodyClob s s3 := fun r hr => by
        have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
            hreg2 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide),
            hreg1 r (by simp)]
      refine (SimRun.steps_then hst03
        (SimRun.bind (m₂ := 3)
          (P₂ := fun _ _ _ t res c =>
            t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧ t.getReg .x8 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            res.2 0 baseIdx = merkleNodeOf res.1 ∧ T3SubAt 0 baseIdx res.2 t ∧
            T3SubInMerkle 0 baseIdx res.2 ∧ T3EqOutside 0 baseIdx s t ∧ TStackEqGe 0 s t ∧
            RegsPreserved pt3BodyClob s t ∧ MemEqOutside (pt3SubMem sp) s t ∧
            c.steps ≤ 3 ∧ c.cycles ≤ 3)
          hcs (fun s4 pRes _ ⟨hs4_pc_raw, _, hs4_14, hs4_15, hs4_16, _, hregC, hmemC, _, _⟩ _ => by
          have hs4_pc : s4.pc = pt3B + BitVec.ofNat 64 (4 * 18) := by
            rw [hs4_pc_raw]; change (pt3B + BitVec.ofNat 64 (4 * 18)) &&& ~~~1#64 = _; decide
          have hstJR := symRun_reloc pt3SymJReady pt3IndepJReady hsubJR s4 hs4_pc trivial
          set s5 := pt3SymJReady.res.st.toState s4 (pt3SymJReady.res.pc.eval s4 + (pt3B + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
          have hregJR : RegsPreserved [] s4 s5 := SymState.regsPreserved pt3PresJReady s4 _
          have hmemJR : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil pt3MemJReady s4 _
          have hpc5 : s5.pc = pt3B + BitVec.ofNat 64 (4 * 72) := by
            simp only [s5, SymState.toState_pc, pt3SymJReady.res, E.eval]; exact bv_reloc_idx pt3B 18 54
          have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 baseIdx := by
            rw [hregC .x8 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hreg2 .x8 (by decide), hreg1 .x8 (by decide), hs0]
          obtain ⟨t, hstR, htpc, ht8, ht19, ht20, ht14, ht15, ht16, hregR, hmemR⟩ :=
            hrdy s5 pRes.1 hpc5 ((hregJR .x8 (by decide)).trans hs4_8)
              ((hregJR .x14 (by decide)).trans hs4_14) ((hregJR .x15 (by decide)).trans hs4_15) ((hregJR .x16 (by decide)).trans hs4_16)
          have hmem_s_t : MemEqOutside (pt3SubMem sp) s t := fun a ha => by
            rw [hmemR, hmemJR, hmemC a (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl
              · exact ha (0x1000, 0x11c0) (by simp [pt3SubMem])
              · exact ha (0x1200, 0x1220) (by simp [pt3SubMem])
              · exact ha (0x2800, 0x2980) (by simp [pt3SubMem])
              · exact ha (0x2a00, 0x2a10) (by simp [pt3SubMem])
              · have := ha (sp.toNat - 144, sp.toNat - 64) (by simp [pt3SubMem]); omega), hmem03]
          refine (SimRun.of_steps_val (pRes.1, fun d i => if d = 0 ∧ i = baseIdx then merkleNodeOf pRes.1 else 0)
            (Steps.of_eq (hstJR.trans hstR) rfl rfl : Steps signImage s4 3 3 t)).conseq (m₂ := 3) le_rfl ?_
          rintro u res c ⟨hu, hres, hc⟩ _
          subst hu hres hc
          refine ⟨htpc, ht8, ht19, ht20, ht14, ht15, ht16, by simp, fun d hd => by omega,
            fun d hd i hi1 hi2 => by
              have hd0 : d = 0 := by omega
              have hi0 : i = baseIdx := by subst hd0; simp at hi1 hi2; omega
              subst hd0; subst hi0; simp [merkleNodeOf_lt_merkleRadix],
            fun d hd i hi _ => ⟨hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;>
                (first | (right; rw [show t3Slot d i = t3Slot d i + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 d i hd hi 0 (by decide)]; omega)
                       | (left; rw [show t3Slot d i = t3Slot d i + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 d i hd hi 0 (by decide)]; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - d ≤ 9 by omega); omega)))).trans (hmem03 _))),
              hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;>
                (first | (right; rw [t3Slot_toNat32 d i hd hi 8 (by decide)]; omega)
                       | (left; rw [t3Slot_toNat32 d i hd hi 8 (by decide)]; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - d ≤ 9 by omega); omega)))).trans (hmem03 _))),
              hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;>
                (first | (right; rw [t3Slot_toNat32 d i hd hi 16 (by decide)]; omega)
                       | (left; rw [t3Slot_toNat32 d i hd hi 16 (by decide)]; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - d ≤ 9 by omega); omega)))).trans (hmem03 _)))⟩,
            fun d _ hd => ⟨hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;> (first | (right; rw [show tstackSlot d = tstackSlot d + BitVec.ofNat 64 0 by simp, tstackSlot_toNat d 0 hd (by decide)]; omega) | (left; rw [show tstackSlot d = tstackSlot d + BitVec.ofNat 64 0 by simp, tstackSlot_toNat d 0 hd (by decide)]; omega)))).trans (hmem03 _))),
              hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;> (first | (right; rw [tstackSlot_toNat d 8 hd (by decide)]; omega) | (left; rw [tstackSlot_toNat d 8 hd (by decide)]; omega)))).trans (hmem03 _))),
              hmemR _ |>.trans ((hmemJR _).trans ((hmemC _ (fun r hr => by
              simp only [cslMem, hsp3_nat, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl|rfl|rfl|rfl|rfl <;> (first | (right; rw [tstackSlot_toNat d 16 hd (by decide)]; omega) | (left; rw [tstackSlot_toNat d 16 hd (by decide)]; omega)))).trans (hmem03 _)))⟩,
            ((hreg03.trans hregC (fun _ h => h) (by decide)).trans hregJR (fun _ h => h) (by decide)).trans hregR (fun _ h => h) (by decide),
            hmem_s_t, by simp, by simp⟩))).conseq
        (m₂ := 56500 - 200) (by omega) ?_
      rintro t res c ⟨c0, ⟨s4, pRes, c1, c2, ⟨_, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
      exact ⟨h1, by simpa using h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
    · rw [if_neg (show ¬ baseIdx < htN 3 by unfold htN; exact hlt)]
      have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 19) := by
        simp only [s1, SymState.toState_pc, pt3SymBr.res, E.eval, BinOp.eval, CmpOp.eval, hs0, hs2, hslt, hlt, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx pt3B 11 8
      have hpad := pt3PadLeaf_spec skSeed baseIdx (by omega) (by omega) s1 hpc1
        ((hreg1 .x8 (by decide)).trans hs0) (by rw [hmem1, hsk0]) (by rw [hmem1, hsk1])
      refine (SimRun.steps_then (Steps.of_eq hstBr rfl rfl : Steps signImage s 1 1 s1)
        (SimRun.bind (m₂ := 2)
          (P₂ := fun _ _ _ t res c =>
            t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧ t.getReg .x8 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x19 = BitVec.ofNat 64 0 ∧ t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            res.2 0 baseIdx = merkleNodeOf res.1 ∧ T3SubAt 0 baseIdx res.2 t ∧
            T3SubInMerkle 0 baseIdx res.2 ∧ T3EqOutside 0 baseIdx s t ∧ TStackEqGe 0 s t ∧
            RegsPreserved pt3BodyClob s t ∧ MemEqOutside (pt3SubMem sp) s t ∧
            c.steps ≤ 2 ∧ c.cycles ≤ 2)
          hpad (fun s2 ans _ ⟨hs2_pc, hs2_14, hs2_15, hs2_16, hregP, hmemP, _, _⟩ _ => by
          obtain ⟨t, hstR, htpc, ht8, ht19, ht20, ht14, ht15, ht16, hregR, hmemR⟩ :=
            hrdy s2 ans hs2_pc ((hregP .x8 (by decide)).trans ((hreg1 .x8 (by decide)).trans hs0)) hs2_14 hs2_15 hs2_16
          have hmem_s_t : MemEqOutside (pt3SubMem sp) s t := fun a ha => by
            rw [hmemR, hmemP a (fun r hr => by
              simp at hr; rcases hr with rfl|rfl
              · have := ha (0x1000, 0x11c0) (by simp [pt3SubMem]); omega
              · exact ha (0x1200, 0x1220) (by simp [pt3SubMem])), hmem1]
          refine (SimRun.of_steps_val (ans, fun d i => if d = 0 ∧ i = baseIdx then merkleNodeOf ans else 0) hstR).conseq
            (m₂ := 2) le_rfl ?_
          rintro u res c ⟨hu, hres, hc⟩ _
          subst hu hres hc
          refine ⟨htpc, ht8, ht19, ht20, ht14, ht15, ht16, by simp, fun d hd => by omega,
            fun d hd i hi1 hi2 => by
              have hd0 : d = 0 := by omega
              have hi0 : i = baseIdx := by subst hd0; simp at hi1 hi2; omega
              subst hd0; subst hi0; simp [merkleNodeOf_lt_merkleRadix],
            fun d hd i hi _ => ⟨hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [show t3Slot d i = t3Slot d i + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 d i hd hi 0 (by decide)]; omega))).trans (hmem1 _)),
              hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [t3Slot_toNat32 d i hd hi 8 (by decide)]; omega))).trans (hmem1 _)),
              hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [t3Slot_toNat32 d i hd hi 16 (by decide)]; omega))).trans (hmem1 _))⟩,
            fun d _ hd => ⟨hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [show tstackSlot d = tstackSlot d + BitVec.ofNat 64 0 by simp, tstackSlot_toNat d 0 hd (by decide)]; omega))).trans (hmem1 _)),
              hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [tstackSlot_toNat d 8 hd (by decide)]; omega))).trans (hmem1 _)),
              hmemR _ |>.trans ((hmemP _ (fun r hr => by
              simp at hr; rcases hr with rfl|rfl <;> (right; rw [tstackSlot_toNat d 16 hd (by decide)]; omega))).trans (hmem1 _))⟩,
            (hreg1.trans hregP (by decide) (by decide)).trans hregR (fun _ h => h) (by decide),
            hmem_s_t, le_rfl, le_rfl⟩))).conseq
        (m₂ := 56500 - 200) (by omega) ?_
      rintro t res c ⟨c0, ⟨s2, ans, c1, c2, ⟨_, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
      have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl; rw [hO] at hcy1
      exact ⟨h1, by simpa using h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
  | succ k ih =>
    intro baseIdx s hk1 hb hpc hsp2 hs0 hs1 hs2 hsk0 hsk1
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hbL : (2 * baseIdx + 1) * 2 ^ k ≤ 512 := by nlinarith
    have hbR : (2 * baseIdx + 1 + 1) * 2 ^ k ≤ 512 := by nlinarith
    have hidxL : 2 * baseIdx < 2 ^ (9 - k) := by
      have hpow9 : 2 ^ (9 - k) * 2 ^ k = 512 := by rw [← Nat.pow_add, show 9 - k + k = 9 by omega]
      have hlt : 2 * baseIdx * 2 ^ k < (2 * baseIdx + 1) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
      exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp (by rw [hpow9]; omega)
    have hidxR : 2 * baseIdx + 1 < 2 ^ (9 - k) := by
      have hpow9 : 2 ^ (9 - k) * 2 ^ k = 512 := by rw [← Nat.pow_add, show 9 - k + k = 9 by omega]
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (2 * baseIdx + 1 + 1) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
      exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mp (by rw [hpow9]; omega)
    have hleaf_sum : (2 * baseIdx + 1) * 2 ^ k + 2 ^ k ≤ 512 := by
      rw [show (2 * baseIdx + 1) * 2 ^ k + 2 ^ k = (2 * baseIdx + 1 + 1) * 2 ^ k by ring]; exact hbR
    have hleaf_pos : 1 ≤ (2 * baseIdx + 1) * 2 ^ k := Nat.le_trans hpow_pos (Nat.le_mul_of_pos_left _ (by omega))
    have hleft := ih (2 * baseIdx) s (by omega) hbL hpc hsp2
      (by rw [hs0]; congr 1; rw [h2k_eq]; ring) hs1 hs2 hsk0 hsk1
    rw [treehashTblM_succ]
    have hbd_outer : (2 ^ k * 56500 - 200) + (22 + (2 ^ k * 56500 - 200) + (10 + 65)) ≤ 2 ^ (k + 1) * 56500 - 200 := by
      rw [h2k_eq]; omega
    refine (SimRun.bind (m₂ := 22 + (2 ^ k * 56500 - 200) + (10 + 65))
      (P₂ := fun _ _ _ t res c =>
        t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧
        t.getReg .x8 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        res.2 (k + 1) baseIdx = merkleNodeOf res.1 ∧
        T3SubAt (k + 1) baseIdx res.2 t ∧ T3SubInMerkle (k + 1) baseIdx res.2 ∧
        T3EqOutside (k + 1) baseIdx s t ∧ TStackEqGe (k + 1) s t ∧
        RegsPreserved pt3BodyClob s t ∧ MemEqOutside (pt3SubMem sp) s t ∧
        c.steps ≤ 22 + (2 ^ k * 56500 - 200) + 75 ∧
        c.cycles ≤ 22 + (2 ^ k * 316500 - 500) + (75 + ORACLE_QUERY_RISCV_CYCLES))
      hleft (fun s1 lRes _ hP1 _ => ?_)).conseq (m₂ := 2 ^ (k + 1) * 56500 - 200) hbd_outer ?_
    · obtain ⟨hs1_pc, hs1_8, hs1_19, hs1_20, hs1_14, hs1_15, hs1_16, hlSelf, hsubL, hmkL, houtL, htsL, hregL, hmemL, _, _⟩ := hP1
      -- Store left root to `T_3[k][2*baseIdx]` + push to `TSTACK[k]` + next leaf
      obtain ⟨s2, hstStL, hs2_pc_raw, hstL0, hstL8, hstL16, hstLoth, hregStL⟩ :=
        pt3StoreT3_spec k (2 * baseIdx) (merkleNodeOf lRes.1) (by omega) hidxL s1 hs1_pc hs1_19 hs1_20 hs1_14 hs1_15 hs1_16
      have hs2_pc : s2.pc = pt3B + BitVec.ofNat 64 (4 * 84) := by rw [if_neg (by omega)] at hs2_pc_raw; exact hs2_pc_raw
      obtain ⟨s3, hstPu, hs3_pc, hs3_8, hpu0, hpu8, hpu16, hpuOth, hregPu⟩ :=
        pt3PushAndNext_spec k (2 * baseIdx) ((2 * baseIdx + 1) * 2 ^ k - 1) (merkleNodeOf lRes.1) (by omega) (by omega) (by omega)
          s2 hs2_pc ((hregStL .x8 (by decide)).trans hs1_8) ((hregStL .x9 (by decide)).trans ((hregL .x9 (by decide)).trans hs1))
          ((hregStL .x19 (by decide)).trans hs1_19) ((hregStL .x20 (by decide)).trans hs1_20)
          ((hregStL .x14 (by decide)).trans hs1_14) ((hregStL .x15 (by decide)).trans hs1_15) ((hregStL .x16 (by decide)).trans hs1_16)
      have hmem13 : MemEqOutside (pt3SubMem sp) s1 s3 := fun a ha => by
        have ht3r := ha (0x20000, 0x44000) (by simp [pt3SubMem])
        have htsr := ha (0x1600, 0x1700) (by simp [pt3SubMem])
        rw [hpuOth a (by intro h; rw [h, show tstackSlot k = tstackSlot k + BitVec.ofNat 64 0 by simp, tstackSlot_toNat k 0 (by omega) (by decide)] at htsr; omega)
                     (by intro h; rw [h, tstackSlot_toNat k 8 (by omega) (by decide)] at htsr; omega)
                     (by intro h; rw [h, tstackSlot_toNat k 16 (by omega) (by decide)] at htsr; omega),
            hstLoth a (by intro h; rw [h, show t3Slot k (2 * baseIdx) = t3Slot k (2 * baseIdx) + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 k (2 * baseIdx) (by omega) hidxL 0 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)
                      (by intro h; rw [h, t3Slot_toNat32 k (2 * baseIdx) (by omega) hidxL 8 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)
                      (by intro h; rw [h, t3Slot_toNat32 k (2 * baseIdx) (by omega) hidxL 16 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)]
      have hreg03 : RegsPreserved pt3BodyClob s s3 :=
        (hregL.trans hregStL (fun _ h => h) (by decide)).trans hregPu (fun _ h => h) (by decide)
      have hmem03 : MemEqOutside (pt3SubMem sp) s s3 := hmemL.trans hmem13
      have hright := ih (2 * baseIdx + 1) s3 (by omega) hbR hs3_pc
        ((hreg03 .x2 (by decide)).trans hsp2) (by rw [hs3_8]; congr 1; omega)
        ((hreg03 .x9 (by decide)).trans hs1) ((hreg03 .x18 (by decide)).trans hs2)
        (by rw [hmem03 16#64 (fun r hr => by simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | (left; decide) | (left; change 16 < sp.toNat - 144; omega))), hsk0])
        (by rw [hmem03 24#64 (fun r hr => by simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | (left; decide) | (left; change 24 < sp.toNat - 144; omega))), hsk1])
      refine (SimRun.steps_then (Steps.of_eq (hstStL.trans hstPu) rfl rfl : Steps signImage s1 22 22 s3)
        (SimRun.bind (m₂ := 10 + 65)
          (P₂ := fun _ _ _ t res c =>
            t.pc = pt3B + BitVec.ofNat 64 (4 * 74) ∧
            t.getReg .x8 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
            t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x20 = BitVec.ofNat 64 baseIdx ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
            res.2 (k + 1) baseIdx = merkleNodeOf res.1 ∧
            T3SubAt (k + 1) baseIdx res.2 t ∧ T3SubInMerkle (k + 1) baseIdx res.2 ∧
            T3EqOutside (k + 1) baseIdx s t ∧ TStackEqGe (k + 1) s t ∧
            RegsPreserved pt3BodyClob s t ∧ MemEqOutside (pt3SubMem sp) s t ∧
            c.steps ≤ 75 ∧ c.cycles ≤ 75 + ORACLE_QUERY_RISCV_CYCLES)
          hright (fun s4 rRes _ hP2 _ => ?_))).conseq (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) ?_
      · obtain ⟨hs4_pc, hs4_8, hs4_19, hs4_20, hs4_14, hs4_15, hs4_16, hrSelf, hsubR, hmkR, houtR, htsR, hregR, hmemR, _, _⟩ := hP2
        -- Store right root to `T_3[k][2*baseIdx + 1]` + merge with `TSTACK[k]`
        obtain ⟨s5, hstStR, hs5_pc_raw, hstR0, hstR8, hstR16, hstRoth, hregStR⟩ :=
          pt3StoreT3_spec k (2 * baseIdx + 1) (merkleNodeOf rRes.1) (by omega) hidxR s4 hs4_pc hs4_19 hs4_20 hs4_14 hs4_15 hs4_16
        have hs5_pc : s5.pc = pt3B + BitVec.ofNat 64 (4 * 84) := by rw [if_neg (by omega)] at hs5_pc_raw; exact hs5_pc_raw
        have hts_s5 : s5.getMem (tstackSlot k) = nodeLo0 (merkleNodeOf lRes.1) ∧
            s5.getMem (tstackSlot k + 8#64) = nodeLo1 (merkleNodeOf lRes.1) ∧
            s5.getMem (tstackSlot k + 16#64) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf lRes.1)) := by
          have h43 := htsR k le_rfl (by omega)
          have hne_ts : ∀ c, c < 32 → ∀ e, e < 32 → tstackSlot k + BitVec.ofNat 64 c ≠ t3Slot k (2 * baseIdx + 1) + BitVec.ofNat 64 e := fun c hc e he heq => by
            have := congrArg BitVec.toNat heq
            rw [tstackSlot_toNat k c (by omega) hc, t3Slot_toNat32 k (2 * baseIdx + 1) (by omega) hidxR e he] at this; omega
          refine ⟨by rw [hstRoth _ (by simpa using hne_ts 0 (by decide) 0 (by decide)) (by simpa using hne_ts 0 (by decide) 8 (by decide)) (by simpa using hne_ts 0 (by decide) 16 (by decide)), h43.1, hpu0],
                  by rw [hstRoth _ (by simpa using hne_ts 8 (by decide) 0 (by decide)) (by simpa using hne_ts 8 (by decide) 8 (by decide)) (by simpa using hne_ts 8 (by decide) 16 (by decide)), h43.2.1, hpu8],
                  by rw [hstRoth _ (by simpa using hne_ts 16 (by decide) 0 (by decide)) (by simpa using hne_ts 16 (by decide) 8 (by decide)) (by simpa using hne_ts 16 (by decide) 16 (by decide)), h43.2.2, hpu16]⟩
        have hb8 : baseIdx < 2 ^ (8 - k) := by
          have h8k : 2 ^ (8 - k) * 2 ^ (k + 1) = 512 := by rw [← Nat.pow_add, show 8 - k + (k + 1) = 9 by omega]
          have hlt : baseIdx * 2 ^ (k + 1) < (baseIdx + 1) * 2 ^ (k + 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos (k + 1))
          exact (Nat.mul_lt_mul_right (Nat.two_pow_pos (k + 1))).mp (by rw [h8k]; omega)
        have hmrg := pt3Merge_spec k baseIdx (merkleNodeOf lRes.1) (merkleNodeOf rRes.1) (by omega) hb8
          s5 hs5_pc ((hregStR .x19 (by decide)).trans hs4_19) ((hregStR .x20 (by decide)).trans hs4_20)
          ((hregStR .x14 (by decide)).trans hs4_14) ((hregStR .x15 (by decide)).trans hs4_15) ((hregStR .x16 (by decide)).trans hs4_16)
          hts_s5.1 hts_s5.2.1 hts_s5.2.2
        refine (SimRun.steps_then hstStR
          (SimRun.bind (m₂ := 0) (P₂ := fun s6 ans _ t res c =>
            t = s6 ∧ res = (ans, fun d i =>
              if d = k + 1 ∧ i = baseIdx then merkleNodeOf ans
              else if d ≤ k ∧ i < (2 * baseIdx + 1) * 2 ^ (k - d) then lRes.2 d i else rRes.2 d i) ∧
            c = ⟨0, 0, 0, 0⟩)
            hmrg (fun s6 ans _ _ _ =>
              (SimRun.of_steps_val (ans, fun d i =>
                if d = k + 1 ∧ i = baseIdx then merkleNodeOf ans
                else if d ≤ k ∧ i < (2 * baseIdx + 1) * 2 ^ (k - d) then lRes.2 d i else rRes.2 d i)
                (Steps.refl s6)).conseq le_rfl (fun _ _ _ h _ => h)))).conseq
          (m₂ := 75) (by omega) ?_
        rintro t res c ⟨c0, ⟨s6, ans, c1, c2, ⟨htpc, ht19, ht20, ht14, ht15, ht16, hregM, hmemM, hstM, hcyM⟩, _, ⟨ht_eq, hres_eq, hc2_eq⟩, _, hc12⟩, _, hcc⟩ _
        subst ht_eq hres_eq hc2_eq hc12 hcc
        have ht3_ne_ts : ∀ d i c, d < 9 → i < 2 ^ (9 - d) → c < 32 →
            ∀ e, e < 32 → t3Slot d i + BitVec.ofNat 64 c ≠ tstackSlot k + BitVec.ofNat 64 e := fun d i c hd hi hc e he heq => by
          have := congrArg BitVec.toNat heq
          rw [t3Slot_toNat32 d i hd hi c hc, tstackSlot_toNat k e (by omega) he] at this; omega
        have ht3_eq_m : ∀ d i, d < 9 → i < 2 ^ (9 - d) →
            t.getMem (t3Slot d i) = s5.getMem (t3Slot d i) ∧
            t.getMem (t3Slot d i + 8#64) = s5.getMem (t3Slot d i + 8#64) ∧
            t.getMem (t3Slot d i + 16#64) = s5.getMem (t3Slot d i + 16#64) := fun d i hd hi =>
          ⟨hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [show t3Slot d i = t3Slot d i + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 d i hd hi 0 (by decide)]; omega)),
           hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [t3Slot_toNat32 d i hd hi 8 (by decide)]; omega)),
           hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [t3Slot_toNat32 d i hd hi 16 (by decide)]; omega))⟩
        have hst5_outside : ∀ d i, d < 9 → i < 2 ^ (9 - d) → ¬(d = k ∧ i = 2 * baseIdx + 1) →
            s5.getMem (t3Slot d i) = s4.getMem (t3Slot d i) ∧
            s5.getMem (t3Slot d i + 8#64) = s4.getMem (t3Slot d i + 8#64) ∧
            s5.getMem (t3Slot d i + 16#64) = s4.getMem (t3Slot d i + 16#64) := fun d i hd hi hne =>
          hst_t3Slot_other hd hi (by omega) hidxR (by by_cases hdk : d = k; exact Or.inr (fun h => hne ⟨hdk, h⟩); exact Or.inl hdk) hstRoth
        have hst2_outside : ∀ d i, d < 9 → i < 2 ^ (9 - d) → ¬(d = k ∧ i = 2 * baseIdx) →
            s3.getMem (t3Slot d i) = s1.getMem (t3Slot d i) ∧
            s3.getMem (t3Slot d i + 8#64) = s1.getMem (t3Slot d i + 8#64) ∧
            s3.getMem (t3Slot d i + 16#64) = s1.getMem (t3Slot d i + 16#64) := fun d i hd hi hne => by
          have h21 := hst_t3Slot_other hd hi (by omega) hidxL (by by_cases hdk : d = k; exact Or.inr (fun h => hne ⟨hdk, h⟩); exact Or.inl hdk) hstLoth
          exact ⟨(hpuOth _ (by simpa using ht3_ne_ts d i 0 hd hi (by decide) 0 (by decide)) (by simpa using ht3_ne_ts d i 0 hd hi (by decide) 8 (by decide)) (by simpa using ht3_ne_ts d i 0 hd hi (by decide) 16 (by decide))).trans h21.1,
                 (hpuOth _ (by simpa using ht3_ne_ts d i 8 hd hi (by decide) 0 (by decide)) (by simpa using ht3_ne_ts d i 8 hd hi (by decide) 8 (by decide)) (by simpa using ht3_ne_ts d i 8 hd hi (by decide) 16 (by decide))).trans h21.2.1,
                 (hpuOth _ (by simpa using ht3_ne_ts d i 16 hd hi (by decide) 0 (by decide)) (by simpa using ht3_ne_ts d i 16 hd hi (by decide) 8 (by decide)) (by simpa using ht3_ne_ts d i 16 hd hi (by decide) 16 (by decide))).trans h21.2.2⟩
        have hmem45 : MemEqOutside (pt3SubMem sp) s4 s5 := fun a ha => by
          have ht3r := ha (0x20000, 0x44000) (by simp [pt3SubMem])
          exact hstRoth a (by intro h; rw [h, show t3Slot k (2 * baseIdx + 1) = t3Slot k (2 * baseIdx + 1) + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 k (2 * baseIdx + 1) (by omega) hidxR 0 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)
            (by intro h; rw [h, t3Slot_toNat32 k (2 * baseIdx + 1) (by omega) hidxR 8 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)
            (by intro h; rw [h, t3Slot_toNat32 k (2 * baseIdx + 1) (by omega) hidxR 16 (by decide)] at ht3r; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - k ≤ 9 by omega); omega)
        have hmem5t : MemEqOutside (pt3SubMem sp) s5 t := fun a ha =>
          hmemM a (fun r hr => by simp at hr; rcases hr with rfl|rfl; (have := ha (0x1000, 0x11c0) (by simp [pt3SubMem]); omega); exact ha (0x1200, 0x1220) (by simp [pt3SubMem]))
        refine ⟨htpc,
          by rw [hregM .x8 (by decide), hregStR .x8 (by decide), hs4_8]; congr 1
             rw [h2k_eq, show (2 * baseIdx + 1 + 1) * 2 ^ k = (baseIdx + 1) * (2 * 2 ^ k) by ring],
          ht19, ht20, ht14, ht15, ht16, by simp, ?_, ?_, ?_, ?_,
          ((hreg03.trans hregR (fun _ h => h) (fun _ h => h)).trans hregStR (fun _ h => h) (by decide)).trans hregM (fun _ h => h) (by decide),
          ((hmem03.trans hmemR).trans hmem45).trans hmem5t,
          by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
        · -- `T3SubAt (k + 1) baseIdx`
          intro d hd i hi1 hi2
          have hi_bd : i < 2 ^ (9 - d) := by
            have h1 : (baseIdx + 1) * 2 ^ (k + 1 - d) * 2 ^ d = (baseIdx + 1) * 2 ^ (k + 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_add, show k + 1 - d + d = k + 1 by omega]
            have h2 : 2 ^ (9 - d) * 2 ^ d = 512 := by rw [← Nat.pow_add, show 9 - d + d = 9 by omega]
            nlinarith [Nat.two_pow_pos (w := d)]
          have hpow_split : 2 ^ (k + 1 - d) = 2 * 2 ^ (k - d) := by
            rw [show k + 1 - d = (k - d) + 1 by omega, Nat.pow_succ]; ring
          have hm := ht3_eq_m d i (by omega) hi_bd
          have hne_top : ¬ (d = k + 1 ∧ i = baseIdx) := by omega
          simp only [hne_top, false_and, ↓reduceIte, show d ≤ k by omega, true_and]
          by_cases hdk : d = k
          · subst d; simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hi1 hi2 ⊢
            rw [show k + 1 - k = 1 by omega, Nat.pow_one] at hi1 hi2
            by_cases hil : i = 2 * baseIdx
            · subst hil; rw [if_pos (by omega), hlSelf]
              have h54 := hst5_outside k (2 * baseIdx) (by omega) hi_bd (by omega)
              have h43 := houtR k (by omega) (2 * baseIdx) hi_bd (by omega)
              have h32 : s3.getMem (t3Slot k (2 * baseIdx)) = s2.getMem (t3Slot k (2 * baseIdx)) ∧
                  s3.getMem (t3Slot k (2 * baseIdx) + 8#64) = s2.getMem (t3Slot k (2 * baseIdx) + 8#64) ∧
                  s3.getMem (t3Slot k (2 * baseIdx) + 16#64) = s2.getMem (t3Slot k (2 * baseIdx) + 16#64) :=
                ⟨hpuOth _ (by simpa using ht3_ne_ts k (2 * baseIdx) 0 (by omega) hi_bd (by decide) 0 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 0 (by omega) hi_bd (by decide) 8 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 0 (by omega) hi_bd (by decide) 16 (by decide)),
                 hpuOth _ (by simpa using ht3_ne_ts k (2 * baseIdx) 8 (by omega) hi_bd (by decide) 0 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 8 (by omega) hi_bd (by decide) 8 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 8 (by omega) hi_bd (by decide) 16 (by decide)),
                 hpuOth _ (by simpa using ht3_ne_ts k (2 * baseIdx) 16 (by omega) hi_bd (by decide) 0 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 16 (by omega) hi_bd (by decide) 8 (by decide)) (by simpa using ht3_ne_ts k (2 * baseIdx) 16 (by omega) hi_bd (by decide) 16 (by decide))⟩
              exact ⟨hm.1.trans (h54.1.trans (h43.1.trans (h32.1.trans hstL0))),
                     hm.2.1.trans (h54.2.1.trans (h43.2.1.trans (h32.2.1.trans hstL8))),
                     hm.2.2.trans (h54.2.2.trans (h43.2.2.trans (h32.2.2.trans hstL16)))⟩
            · have hir : i = 2 * baseIdx + 1 := by omega
              subst hir; rw [if_neg (by omega), hrSelf]
              exact ⟨hm.1.trans hstR0, hm.2.1.trans hstR8, hm.2.2.trans hstR16⟩
          · have h54 := hst5_outside d i (by omega) hi_bd (by omega)
            by_cases hside : i < (2 * baseIdx + 1) * 2 ^ (k - d)
            · rw [if_pos hside]
              have h43 := houtR d (by omega) i hi_bd (by intro ⟨_, hlo, _⟩; omega)
              have h31 := hst2_outside d i (by omega) hi_bd (by omega)
              have h1 := hsubL d (by omega) i (by rw [hpow_split] at hi1; nlinarith) hside
              exact ⟨hm.1.trans (h54.1.trans (h43.1.trans (h31.1.trans h1.1))),
                     hm.2.1.trans (h54.2.1.trans (h43.2.1.trans (h31.2.1.trans h1.2.1))),
                     hm.2.2.trans (h54.2.2.trans (h43.2.2.trans (h31.2.2.trans h1.2.2)))⟩
            · rw [if_neg hside]
              have h4 := hsubR d (by omega) i (by omega) (by rw [hpow_split] at hi2; nlinarith)
              exact ⟨hm.1.trans (h54.1.trans h4.1), hm.2.1.trans (h54.2.1.trans h4.2.1), hm.2.2.trans (h54.2.2.trans h4.2.2)⟩
        · -- `T3SubInMerkle (k + 1) baseIdx`
          intro d hd i hi1 hi2
          by_cases htop : d = k + 1
          · subst htop; simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hi1 hi2
            have : i = baseIdx := by omega
            subst this; simp [merkleNodeOf_lt_merkleRadix]
          · have hpow_split : 2 ^ (k + 1 - d) = 2 * 2 ^ (k - d) := by
              rw [show k + 1 - d = (k - d) + 1 by omega, Nat.pow_succ]; ring
            simp only [htop, false_and, ↓reduceIte, show d ≤ k by omega, true_and]
            by_cases hside : i < (2 * baseIdx + 1) * 2 ^ (k - d)
            · rw [if_pos hside]; exact hmkL d (by omega) i (by rw [hpow_split] at hi1; nlinarith) hside
            · rw [if_neg hside]; exact hmkR d (by omega) i (by omega) (by rw [hpow_split] at hi2; nlinarith)
        · -- `T3EqOutside (k + 1) baseIdx`
          intro d hd i hi hnot
          have hm := ht3_eq_m d i hd hi
          have h54 := hst5_outside d i hd hi (by
            rintro ⟨hdk, rfl⟩; subst d; apply hnot; refine ⟨by omega, ?_, ?_⟩ <;> (rw [show k + 1 - k = 1 by omega]; omega))
          have h43 := houtR d hd i hi (by
            rintro ⟨hdk, hlo, hhi⟩; apply hnot
            have hpow_split : 2 ^ (k + 1 - d) = 2 * 2 ^ (k - d) := by
              rw [show k + 1 - d = (k - d) + 1 by omega, Nat.pow_succ]; ring
            exact ⟨by omega, by rw [hpow_split]; nlinarith, by rw [hpow_split]; nlinarith⟩)
          have h31 := hst2_outside d i hd hi (by
            rintro ⟨hdk, rfl⟩; subst d; apply hnot; refine ⟨by omega, ?_, ?_⟩ <;> (rw [show k + 1 - k = 1 by omega]; omega))
          have h10 := houtL d hd i hi (by
            rintro ⟨hdk, hlo, hhi⟩; apply hnot
            have hpow_split : 2 ^ (k + 1 - d) = 2 * 2 ^ (k - d) := by
              rw [show k + 1 - d = (k - d) + 1 by omega, Nat.pow_succ]; ring
            exact ⟨by omega, by rw [hpow_split]; nlinarith, by rw [hpow_split]; nlinarith⟩)
          exact ⟨hm.1.trans (h54.1.trans (h43.1.trans (h31.1.trans h10.1))),
                 hm.2.1.trans (h54.2.1.trans (h43.2.1.trans (h31.2.1.trans h10.2.1))),
                 hm.2.2.trans (h54.2.2.trans (h43.2.2.trans (h31.2.2.trans h10.2.2)))⟩
        · -- `TStackEqGe (k + 1)`
          intro d hdk hd8
          have hm : t.getMem (tstackSlot d) = s5.getMem (tstackSlot d) ∧
              t.getMem (tstackSlot d + 8#64) = s5.getMem (tstackSlot d + 8#64) ∧
              t.getMem (tstackSlot d + 16#64) = s5.getMem (tstackSlot d + 16#64) :=
            ⟨hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [show tstackSlot d = tstackSlot d + BitVec.ofNat 64 0 by simp, tstackSlot_toNat d 0 hd8 (by decide)]; omega)),
             hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [tstackSlot_toNat d 8 hd8 (by decide)]; omega)),
             hmemM _ (fun r hr => by simp at hr; rcases hr with rfl|rfl <;> (right; rw [tstackSlot_toNat d 16 hd8 (by decide)]; omega))⟩
          have hne_ts5 : ∀ c, c < 32 → ∀ e, e < 32 → tstackSlot d + BitVec.ofNat 64 c ≠ t3Slot k (2 * baseIdx + 1) + BitVec.ofNat 64 e := fun c hc e he heq => by
            have := congrArg BitVec.toNat heq; rw [tstackSlot_toNat d c hd8 hc, t3Slot_toNat32 k (2 * baseIdx + 1) (by omega) hidxR e he] at this; omega
          have hne_ts2 : ∀ c, c < 32 → ∀ e, e < 32 → tstackSlot d + BitVec.ofNat 64 c ≠ t3Slot k (2 * baseIdx) + BitVec.ofNat 64 e := fun c hc e he heq => by
            have := congrArg BitVec.toNat heq; rw [tstackSlot_toNat d c hd8 hc, t3Slot_toNat32 k (2 * baseIdx) (by omega) hidxL e he] at this; omega
          have h54 : s5.getMem (tstackSlot d) = s4.getMem (tstackSlot d) ∧
              s5.getMem (tstackSlot d + 8#64) = s4.getMem (tstackSlot d + 8#64) ∧
              s5.getMem (tstackSlot d + 16#64) = s4.getMem (tstackSlot d + 16#64) :=
            ⟨hstRoth _ (by simpa using hne_ts5 0 (by decide) 0 (by decide)) (by simpa using hne_ts5 0 (by decide) 8 (by decide)) (by simpa using hne_ts5 0 (by decide) 16 (by decide)),
             hstRoth _ (by simpa using hne_ts5 8 (by decide) 0 (by decide)) (by simpa using hne_ts5 8 (by decide) 8 (by decide)) (by simpa using hne_ts5 8 (by decide) 16 (by decide)),
             hstRoth _ (by simpa using hne_ts5 16 (by decide) 0 (by decide)) (by simpa using hne_ts5 16 (by decide) 8 (by decide)) (by simpa using hne_ts5 16 (by decide) 16 (by decide))⟩
          have h43 := htsR d (by omega) hd8
          have h32 : s3.getMem (tstackSlot d) = s2.getMem (tstackSlot d) ∧
              s3.getMem (tstackSlot d + 8#64) = s2.getMem (tstackSlot d + 8#64) ∧
              s3.getMem (tstackSlot d + 16#64) = s2.getMem (tstackSlot d + 16#64) :=
            ⟨hpuOth _ (by simpa using tstackSlot_ne d 0 k 0 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 0 k 8 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 0 k 16 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))),
             hpuOth _ (by simpa using tstackSlot_ne d 8 k 0 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 8 k 8 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 8 k 16 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))),
             hpuOth _ (by simpa using tstackSlot_ne d 16 k 0 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 16 k 8 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega))) (by simpa using tstackSlot_ne d 16 k 16 hd8 (by decide) (by omega) (by decide) (Or.inl (by omega)))⟩
          have h21 : s2.getMem (tstackSlot d) = s1.getMem (tstackSlot d) ∧
              s2.getMem (tstackSlot d + 8#64) = s1.getMem (tstackSlot d + 8#64) ∧
              s2.getMem (tstackSlot d + 16#64) = s1.getMem (tstackSlot d + 16#64) :=
            ⟨hstLoth _ (by simpa using hne_ts2 0 (by decide) 0 (by decide)) (by simpa using hne_ts2 0 (by decide) 8 (by decide)) (by simpa using hne_ts2 0 (by decide) 16 (by decide)),
             hstLoth _ (by simpa using hne_ts2 8 (by decide) 0 (by decide)) (by simpa using hne_ts2 8 (by decide) 8 (by decide)) (by simpa using hne_ts2 8 (by decide) 16 (by decide)),
             hstLoth _ (by simpa using hne_ts2 16 (by decide) 0 (by decide)) (by simpa using hne_ts2 16 (by decide) 8 (by decide)) (by simpa using hne_ts2 16 (by decide) 16 (by decide))⟩
          have h10 := htsL d (by omega) hd8
          exact ⟨hm.1.trans (h54.1.trans (h43.1.trans (h32.1.trans (h21.1.trans h10.1)))),
                 hm.2.1.trans (h54.2.1.trans (h43.2.1.trans (h32.2.1.trans (h21.2.1.trans h10.2.1)))),
                 hm.2.2.trans (h54.2.2.trans (h43.2.2.trans (h32.2.2.trans (h21.2.2.trans h10.2.2))))⟩
      · rintro t res c ⟨c0, ⟨s4, rRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
          ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hst2, hcy2⟩, _, hc12⟩, _, hcc⟩ _
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          by rw [hcc, hc12]; simp only [ExecCost.add]; omega, by rw [hcc, hc12]; simp only [ExecCost.add]; omega⟩
    · rintro t res c ⟨s1, lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hst2, hcy2⟩, _, rfl⟩ _
      have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl; rw [hO] at hcy2
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        by simp only [ExecCost.add]; rw [h2k_eq]; omega,
        by simp only [ExecCost.add]; rw [h2k_eq]; omega⟩

/-! ### 5. `pt3_mod_loop` (`w[135..152)`, 208 iterations) -/

private theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (w : BitVec 32)
    (hal : a.toNat % 4 = 0) :
    (s.setWord32 a w).getWord32 a = w := by
  unfold MachineState.getWord32 MachineState.setWord32
  rw [MachineState.getMem_setMem_eq]
  have hbo : byteOffset a / 4 < 2 := by rw [byteOffset_eq]; omega
  exact extractWord32_replaceWord32_eq _ _ w hbo

private theorem getWord32_setWord32_ne (s : MachineState) (a b : Word) (w : BitVec 32)
    (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) (hne : a ≠ b) :
    (s.setWord32 a w).getWord32 b = s.getWord32 b := by
  unfold MachineState.getWord32 MachineState.setWord32
  by_cases hdw : alignToDword b = alignToDword a
  · rw [hdw, MachineState.getMem_setMem_eq]
    have hpos : byteOffset a / 4 ≠ byteOffset b / 4 := by
      intro heq; apply hne; apply BitVec.eq_of_toNat_eq
      have hd := congrArg BitVec.toNat hdw
      rw [alignToDword_toNat, alignToDword_toNat] at hd
      rw [byteOffset_eq, byteOffset_eq] at heq; omega
    exact extractWord32_replaceWord32_ne _ _ _ w (by rw [byteOffset_eq]; omega) (by rw [byteOffset_eq]; omega) hpos
  · rw [MachineState.getMem_setMem_ne hdw]

private theorem pt3ModStep_spec (t3 : Nat → Nat → Node) (j : Nat)
    (hj : j < 208) (ht3m : T3InMerkle t3)
    (s : MachineState) (hpc : s.pc = pt3B + BitVec.ofNat 64 (4 * 137))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 j)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 208)
    (ht3 : T3TableAt t3 s) :
    ∃ t, Steps signImage s (8 + 1 + DIVMOD128_STEPS + 3 + 1 + 2) (8 + 1 + DIVMOD128_CYCLES + 3 + 1 + 2) t ∧
      t.pc = (if j + 1 < 208 then pt3B + BitVec.ofNat 64 (4 * 137) else pt3B + BitVec.ofNat 64 (4 * 152)) ∧
      t.getReg .x8 = BitVec.ofNat 64 (j + 1) ∧
      (t.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j))).toNat = (t3 1 (j ^^^ 1)).toNat % Q_MSG ∧
      (∀ k < 208, k ≠ j → t.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k)) =
        s.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k))) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x14, .x15, .x16, .x28, .x29] s t ∧
      MemEqOutside [(0x50000, 0x50340)] s t := by
  have hsubPre : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 137)) pt3BlkModPre := CodeAt.sub codeAt_pt3 137 8 (by decide)
  have hsubAddr : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 146)) pt3BlkModAddr := CodeAt.sub codeAt_pt3 146 3 (by decide)
  have hsubNx : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 150)) pt3BlkModNx := CodeAt.sub codeAt_pt3 150 2 (by decide)
  have hxor : j ^^^ 1 < 2 ^ (9 - 1) := Nat.xor_lt_two_pow (n := 8) (by omega) (by decide)
  have hslot_eq : ((BitVec.ofNat 64 j ^^^ 1#64) <<< ((5#64 : Word).toNat % 64)) + 0x24000#64 = t3Slot 1 (j ^^^ 1) := by
    have hxorbv : BitVec.ofNat 64 j ^^^ 1#64 = BitVec.ofNat 64 (j ^^^ 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hxorbv, show (5#64 : Word).toNat % 64 = 5 from rfl, bv_ofNat_shl,
        show (0x24000#64 : Word) = BitVec.ofNat 64 0x24000 from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; unfold t3Slot ADDR_T3; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hslot_eq8 : ((BitVec.ofNat 64 j ^^^ 1#64) <<< ((5#64 : Word).toNat % 64)) + 147464#64 = t3Slot 1 (j ^^^ 1) + 8#64 := by
    rw [← hslot_eq]; bv_omega
  have hobl1 : pt3SymModPre.res.obligs s := by
    simp only [Result.obligs, pt3SymModPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs0, BitVec.add_zero]
    rw [hslot_eq, hslot_eq8]
    exact ⟨t3Slot_valid 1 (j ^^^ 1) (by decide) hxor 8 (by decide) (by decide),
           by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using t3Slot_valid 1 (j ^^^ 1) (by decide) hxor 0 (by decide) (by decide)⟩
  have hst1 := symRun_reloc pt3SymModPre pt3IndepModPre hsubPre s hpc hobl1
  set s1 := pt3SymModPre.res.st.toState s (pt3SymModPre.res.pc.eval s + (pt3B + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
  have hreg1 : RegsPreserved [.x5, .x6, .x10, .x14, .x15] s s1 := SymState.regsPreserved pt3PresModPre s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil pt3MemModPre s _
  have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 145) := by
    simp only [s1, SymState.toState_pc, pt3SymModPre.res, E.eval]; exact bv_reloc_idx pt3B 137 8
  obtain ⟨ht0, ht8, _⟩ := ht3 1 (by decide) (j ^^^ 1) hxor
  have hjal := Steps.of_jal_ra_code codeAt_pt3 145 0xb59ff0ef#32 (-1192#21) pt3_call_dm.1 pt3_call_dm.2.1
    (pt3B + BitVec.ofNat 64 (4 * 146)) AutoLayout.SG_PC_divmod_128_by_u32 (by decide) pt3_call_dm.2.2 s1 hpc1
  set s2 := (s1.setReg .x1 (pt3B + BitVec.ofNat 64 (4 * 146))).setPC AutoLayout.SG_PC_divmod_128_by_u32
  have hpc2 : s2.pc = AutoLayout.SG_PC_divmod_128_by_u32 := rfl
  have hs2_14 : s2.getReg .x14 = nodeLo0 (t3 1 (j ^^^ 1)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, pt3SymModPre.res, RegFile.get, E.eval, BinOp.eval, hs0, BitVec.add_zero]
    rw [hslot_eq]; exact ht0
  have hs2_15 : s2.getReg .x15 = nodeLo1 (t3 1 (j ^^^ 1)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, pt3SymModPre.res, RegFile.get, E.eval, BinOp.eval, hs0]
    rw [hslot_eq8]; exact ht8
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 Q_MSG := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s1, SymState.toState_getReg, pt3SymModPre.res, RegFile.get, E.eval, BinOp.eval]; decide
  obtain ⟨s3, hstDm, hpc3_raw, hs3_10, _, _, _, hregDm, hmemDm⟩ :=
    divmod128ByU32_node AutoLayout.codeAt_SG_divmod_128_by_u32 (t3 1 (j ^^^ 1)) (ht3m.lt_two_pow (by decide) hxor)
      Q_MSG (by unfold Q_MSG; decide) (by unfold Q_MSG; decide) s2 hpc2 hs2_14 hs2_15 hs2_10
  have hpc3 : s3.pc = pt3B + BitVec.ofNat 64 (4 * 146) := by
    rw [hpc3_raw]; change (pt3B + BitVec.ofNat 64 (4 * 146)) &&& ~~~1#64 = _; decide
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 j := by
    rw [hregDm .x8 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x8 (by decide), hs0]
  have hstAddr := symRun_reloc pt3SymModAddr pt3IndepModAddr hsubAddr s3 hpc3 trivial
  set s4 := pt3SymModAddr.res.st.toState s3 (pt3SymModAddr.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 146) - 0x1000#64))
  have hreg4 : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved pt3PresModAddr s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil pt3MemModAddr s3 _
  have hpc4 : s4.pc = pt3B + BitVec.ofNat 64 (4 * 149) := by
    simp only [s4, SymState.toState_pc, pt3SymModAddr.res, E.eval]; exact bv_reloc_idx pt3B 146 3
  have hs4_5 : s4.getReg .x5 = ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j) := by
    simp only [s4, SymState.toState_getReg, pt3SymModAddr.res, RegFile.get, E.eval, BinOp.eval, hs3_8]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, bv_ofNat_shl,
        show (0x50000#64 : Word) = ADDR_L3_AUTH1_MOD from rfl, BitVec.add_comm]; congr 2; ring
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 ((t3 1 (j ^^^ 1)).toNat % Q_MSG) := (hreg4 .x10 (by decide)).trans hs3_10
  have hfSw : fetch signImage s4 = some (.base (.SW .x5 .x10 0#12)) := by
    rw [CodeAt.fetch_at codeAt_pt3 149 0x00a2a023#32 rfl s4 hpc4]; rfl
  have haddr_nat : (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)).toNat = 0x50000 + 4 * j := by
    simp only [ADDR_L3_AUTH1_MOD, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hvSw : accessValid (s4.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hs4_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact accessValid_of_nat _ 4 (by rw [haddr_nat]; unfold MEMORY_BYTES; omega) (by rw [haddr_nat]; omega)
  have hstSw := Steps.of_sw hfSw hvSw
  set s5 := (s4.setWord32 (s4.getReg .x5 + signExtend12 0#12) ((s4.getReg .x10).truncate 32)).setPC (s4.pc + 4#64)
  have hpc5 : s5.pc = pt3B + BitVec.ofNat 64 (4 * 150) := by change s4.pc + 4#64 = _; rw [hpc4]; bv_omega
  have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 j := by
    rw [MachineState.getReg_setPC, setWord32_regsPreserved [] _ _ _ .x8 (by decide), hreg4 .x8 (by decide), hs3_8]
  have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 208 := by
    rw [MachineState.getReg_setPC, setWord32_regsPreserved [] _ _ _ .x9 (by decide), hreg4 .x9 (by decide),
        hregDm .x9 (by decide), MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hreg1 .x9 (by decide), hs1]
  have hstNx := symRun_reloc pt3SymModNx pt3IndepModNx hsubNx s5 hpc5 trivial
  set s6 := pt3SymModNx.res.st.toState s5 (pt3SymModNx.res.pc.eval s5 + (pt3B + BitVec.ofNat 64 (4 * 150) - 0x1000#64))
  have hreg6 : RegsPreserved [.x8] s5 s6 := SymState.regsPreserved pt3PresModNx s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil pt3MemModNx s5 _
  have hpc6 : s6.pc = (if j + 1 < 208 then pt3B + BitVec.ofNat 64 (4 * 137) else pt3B + BitVec.ofNat 64 (4 * 152)) := by
    simp only [s6, SymState.toState_pc, pt3SymModNx.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8, hs5_9]
    have hlt : BitVec.slt (BitVec.ofNat 64 j + 1#64) (BitVec.ofNat 64 208) = decide (j + 1 < 208) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact bv_ofNat_slt_small (by omega) (by decide)
    rw [hlt]; by_cases hj' : j + 1 < 208 <;> simp only [hj', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> (unfold pt3B; decide)
  have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 (j + 1) := by
    simp only [s6, SymState.toState_getReg, pt3SymModNx.res, RegFile.get, E.eval, BinOp.eval, hs5_8]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hmem04 : ∀ a, s4.getMem a = s.getMem a := fun a => by
    rw [hmem4, hmemDm, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hsw_a : s4.getReg .x5 + signExtend12 0#12 = ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j) := by
    rw [hs4_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hst1_eq : pt3SymModPre.res.steps = 8 := rfl
  have hcy1_eq : pt3SymModPre.res.cycles = 8 := rfl
  have hstA_eq : pt3SymModAddr.res.steps = 3 := rfl
  have hcyA_eq : pt3SymModAddr.res.cycles = 3 := rfl
  have hstN_eq : pt3SymModNx.res.steps = 2 := rfl
  have hcyN_eq : pt3SymModNx.res.cycles = 2 := rfl
  refine ⟨s6, Steps.of_eq (((((hst1.trans hjal).trans hstDm).trans hstAddr).trans hstSw).trans hstNx)
      (by rw [hst1_eq, hstA_eq, hstN_eq]) (by rw [hcy1_eq, hcyA_eq, hcyN_eq]),
    hpc6, hs6_8, ?_, ?_, ?_, ?_⟩
  · have hg : s6.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)) =
        (s4.setWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)) ((s4.getReg .x10).truncate 32)).getWord32
          (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)) := by
      unfold MachineState.getWord32; rw [hmem6]; dsimp only [s5]; rw [MachineState.getMem_setPC, hsw_a]
    rw [hg, getWord32_setWord32_eq _ _ _ (by omega), hs4_10]
    have hltq : (t3 1 (j ^^^ 1)).toNat % Q_MSG < Q_MSG := Nat.mod_lt _ (by unfold Q_MSG; decide)
    rw [BitVec.toNat_setWidth, bv_ofNat_toNat_small (by unfold Q_MSG at hltq ⊢; omega)]
    exact Nat.mod_eq_of_lt (by unfold Q_MSG at hltq ⊢; omega)
  · intro k hk hne
    have hg : s6.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k)) =
        (s4.setWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)) ((s4.getReg .x10).truncate 32)).getWord32
          (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k)) := by
      unfold MachineState.getWord32; rw [hmem6]; dsimp only [s5]; rw [MachineState.getMem_setPC, hsw_a]
    have hak : (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k)).toNat = 0x50000 + 4 * k := by
      simp only [ADDR_L3_AUTH1_MOD, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hg, getWord32_setWord32_ne _ _ _ _ (by omega) (by omega) (fun h => hne (by have := congrArg BitVec.toNat h; rw [haddr_nat, hak] at this; omega))]
    unfold MachineState.getWord32; rw [hmem04]
  · intro r hr
    have h8 : r ≠ .x8 := fun h => hr (by subst h; decide)
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [hreg6 r (by simp [h8]), MachineState.getReg_setPC, setWord32_regsPreserved [] _ _ _ r (by simp),
        hreg4 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl <;> decide),
        hregDm r (by intro h; apply hr; simp [divmod128Clob] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
        MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1),
        hreg1 r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide)]
  · intro a ha
    have h1 := ha (0x50000, 0x50340) (by simp)
    rw [hmem6]; dsimp only [s5]; rw [MachineState.getMem_setPC, hsw_a]
    unfold MachineState.setWord32
    have hne_a : a ≠ alignToDword (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * j)) := by
      intro heq; have := congrArg BitVec.toNat heq; rw [alignToDword_toNat, haddr_nat] at this; omega
    rw [MachineState.getMem_setMem_ne hne_a, hmem04]

private theorem pt3ModLoop_spec (t3 : Nat → Nat → Node) (ht3m : T3InMerkle t3) :
    ∀ rem j (s : MachineState), rem + j = 208 →
    s.pc = (if rem = 0 then pt3B + BitVec.ofNat 64 (4 * 152) else pt3B + BitVec.ofNat 64 (4 * 137)) →
    s.getReg .x8 = BitVec.ofNat 64 j →
    s.getReg .x9 = BitVec.ofNat 64 208 →
    T3TableAt t3 s →
    (∀ k < j, (s.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k))).toNat = (t3 1 (k ^^^ 1)).toNat % Q_MSG) →
    ∃ t, Steps signImage s (rem * (15 + DIVMOD128_STEPS)) (rem * (15 + DIVMOD128_CYCLES)) t ∧
      t.pc = pt3B + BitVec.ofNat 64 (4 * 152) ∧
      L3Auth1ModTableAt (l3Auth1ModOf t3) t ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x14, .x15, .x16, .x28, .x29] s t ∧
      MemEqOutside [(0x50000, 0x50340)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j s hsum hpc _ _ _ hdone
    rw [if_pos rfl] at hpc
    refine ⟨s, Steps.refl s, hpc, fun leaf3 hlf3 => ⟨hdone (leaf3 / 2) (by omega), Nat.mod_lt _ (by unfold Q_MSG; decide)⟩,
      RegsPreserved.refl _ s, MemEqOutside.refl _ s⟩
  | succ rem ih =>
    intro j s hsum hpc hs0 hs1 ht3 hdone
    rw [if_neg (by omega)] at hpc
    obtain ⟨s1, hst1, hpc1, hs1_8, hwj, hwoth, hreg1, hmem1⟩ := pt3ModStep_spec t3 j (by omega) ht3m s hpc hs0 hs1 ht3
    have hpc1' : s1.pc = (if rem = 0 then pt3B + BitVec.ofNat 64 (4 * 152) else pt3B + BitVec.ofNat 64 (4 * 137)) := by
      rw [hpc1]; by_cases hrem : rem = 0 <;> simp [hrem, show j + 1 < 208 ↔ rem ≠ 0 by omega]
    have ht3_1 : T3TableAt t3 s1 := ht3.of_memEqOutside hmem1 (by decide)
    have hdone1 : ∀ k < j + 1, (s1.getWord32 (ADDR_L3_AUTH1_MOD + BitVec.ofNat 64 (4 * k))).toNat = (t3 1 (k ^^^ 1)).toNat % Q_MSG := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; exact hwj
      · rw [hwoth k (by omega) hkj]; exact hdone k (by omega)
    obtain ⟨t, hst2, hpct, htab, hreg2, hmem2⟩ :=
      ih (j + 1) s1 (by omega) hpc1' hs1_8 ((hreg1 .x9 (by decide)).trans hs1) ht3_1 hdone1
    exact ⟨t, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpct, htab,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2⟩

/-! ### 6. Prologue, Epilogue, and Full `precomputeT3_spec` -/

private theorem pt3Pro_spec (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_precompute_t3)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x50340 ≤ (s.getReg .x2).toNat - 144)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ s1, Steps signImage s 11 11 s1 ∧
      s1.pc = pt3B + BitVec.ofNat 64 (4 * 11) ∧
      s1.getReg .x2 = s.getReg .x2 - 64#64 ∧
      s1.getReg .x8 = BitVec.ofNat 64 0 ∧
      s1.getReg .x9 = BitVec.ofNat 64 512 ∧
      s1.getReg .x18 = BitVec.ofNat 64 416 ∧
      s1.getMem (s.getReg .x2 - 64#64) = s.getReg .x1 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 8#64) = s.getReg .x8 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 16#64) = s.getReg .x9 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 24#64) = s.getReg .x18 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 32#64) = s.getReg .x19 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 40#64) = s.getReg .x20 ∧
      s1.getMem (s.getReg .x2 - 64#64 + 48#64) = s.getReg .x21 ∧
      RegsPreserved [.x2, .x8, .x9, .x18] s s1 ∧
      MemEqOutside [((s.getReg .x2).toNat - 64, (s.getReg .x2).toNat)] s s1 := by
  set sp := s.getReg .x2 with hspdef
  have hsp_sub_nat : ∀ k ≤ 64, (sp - 64#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 64 + k := fun k hk => by
    have h64 : (sp - 64#64).toNat = sp.toNat - 64 := by
      rw [BitVec.toNat_sub, show (64#64 : Word).toNat = 64 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h64, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hm64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := by bv_omega
  have hm56 : sp + 0xffffffffffffffc8#64 = sp - 64#64 + 8#64 := by bv_omega
  have hm48 : sp + 0xffffffffffffffd0#64 = sp - 64#64 + 16#64 := by bv_omega
  have hm40 : sp + 0xffffffffffffffd8#64 = sp - 64#64 + 24#64 := by bv_omega
  have hm32 : sp + 0xffffffffffffffe0#64 = sp - 64#64 + 32#64 := by bv_omega
  have hm24 : sp + 0xffffffffffffffe8#64 = sp - 64#64 + 40#64 := by bv_omega
  have hm16 : sp + 0xfffffffffffffff0#64 = sp - 64#64 + 48#64 := by bv_omega
  have hsubPro : CodeAt signImage pt3B pt3BlkPro := by
    have := CodeAt.sub codeAt_pt3 0 11 (by decide); simpa [pt3BlkPro, pt3Slice] using this
  have hoblPro : pt3SymPro.res.obligs s := by
    simp only [Result.obligs, pt3SymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ← hspdef,
      hm16, hm24, hm32, hm40, hm48, hm56, hm64]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstPro := symRun_reloc pt3SymPro pt3IndepPro hsubPro s hpc hoblPro
  set s1 := pt3SymPro.res.st.toState s (pt3SymPro.res.pc.eval s + (pt3B - 0x1000#64))
  have hregPro : RegsPreserved [.x2, .x8, .x9, .x18] s s1 := SymState.regsPreserved pt3PresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 64, sp.toNat) (by simp)
    simp only [pt3SymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval, ← hspdef, hm16, hm24, hm32, hm40, hm48, hm56, hm64]; intro heq)
    · rw [heq, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, hsp_sub_nat 48 (by omega)] at h1; omega
    · rw [heq, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, hsp_sub_nat 40 (by omega)] at h1; omega
    · rw [heq, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)] at h1; omega
    · rw [heq, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)] at h1; omega
    · rw [heq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)] at h1; omega
    · rw [heq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)] at h1; omega
    · have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
      rw [heq, h0] at h1; omega
  have hne : ∀ a b : Nat, a ≤ 48 → b ≤ 48 → a ≠ b → sp - 64#64 + BitVec.ofNat 64 a ≠ sp - 64#64 + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
    have := congrArg BitVec.toNat heq; rw [hsp_sub_nat a (by omega), hsp_sub_nat b (by omega)] at this; omega
  have hsn0 : ∀ (c : Word) (b : Nat), 0 < b → b ≤ 48 → s.getReg .x2 + c = sp - 64#64 + BitVec.ofNat 64 b →
      sp - 64#64 ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun c b hb1 hb2 hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; have h := hne 0 b (by omega) hb2 (by omega)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  have hsn : ∀ (a : Nat) (c : Word) (b : Nat), a ≤ 48 → b ≤ 48 → a ≠ b →
      s.getReg .x2 + c = sp - 64#64 + BitVec.ofNat 64 b →
      sp - 64#64 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c b ha hb hab hc => by
    dsimp only [Addr.eval, E.eval]; rw [hc]; exact hne a b ha hb hab
  have hse0 : sp - 64#64 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffc0#64⟩ := by dsimp only [Addr.eval, E.eval]; exact hm64.symm
  have hse : ∀ (a : Nat) (c : Word), s.getReg .x2 + c = sp - 64#64 + BitVec.ofNat 64 a →
      sp - 64#64 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c hc => by dsimp only [Addr.eval, E.eval]; exact hc.symm
  have hpc1 : s1.pc = pt3B + BitVec.ofNat 64 (4 * 11) := by
    have hpc0 : pt3SymPro.res.pc = .c 0x102c#64 := rfl
    dsimp only [s1]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx pt3B 0 11
  refine ⟨s1, Steps.of_eq hstPro rfl rfl, hpc1,
    by simp only [s1, SymState.toState_getReg, pt3SymPro.res, RegFile.get, E.eval, BinOp.eval, ← hspdef, hm64],
    by simp [s1, pt3SymPro.res, RegFile.get, E.eval],
    by simp [s1, pt3SymPro.res, RegFile.get, E.eval],
    by simp [s1, pt3SymPro.res, RegFile.get, E.eval],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hregPro, hmemPro⟩
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn0 _ 48 (by omega) (by omega) hm16), if_neg (hsn0 _ 40 (by omega) (by omega) hm24),
        if_neg (hsn0 _ 32 (by omega) (by omega) hm32), if_neg (hsn0 _ 24 (by omega) (by omega) hm40),
        if_neg (hsn0 _ 16 (by omega) (by omega) hm48), if_neg (hsn0 _ 8 (by omega) (by omega) hm56), if_pos hse0]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn 8 _ 48 (by omega) (by omega) (by omega) hm16), if_neg (hsn 8 _ 40 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 8 _ 32 (by omega) (by omega) (by omega) hm32), if_neg (hsn 8 _ 24 (by omega) (by omega) (by omega) hm40),
        if_neg (hsn 8 _ 16 (by omega) (by omega) (by omega) hm48), if_pos (hse 8 _ hm56)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn 16 _ 48 (by omega) (by omega) (by omega) hm16), if_neg (hsn 16 _ 40 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 16 _ 32 (by omega) (by omega) (by omega) hm32), if_neg (hsn 16 _ 24 (by omega) (by omega) (by omega) hm40),
        if_pos (hse 16 _ hm48)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn 24 _ 48 (by omega) (by omega) (by omega) hm16), if_neg (hsn 24 _ 40 (by omega) (by omega) (by omega) hm24),
        if_neg (hsn 24 _ 32 (by omega) (by omega) (by omega) hm32), if_pos (hse 24 _ hm40)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn 32 _ 48 (by omega) (by omega) (by omega) hm16), if_neg (hsn 32 _ 40 (by omega) (by omega) (by omega) hm24),
        if_pos (hse 32 _ hm32)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_neg (hsn 40 _ 48 (by omega) (by omega) (by omega) hm16), if_pos (hse 40 _ hm24)]; rfl
  · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [pt3SymPro.res, memEval]
    rw [if_pos (hse 48 _ hm16)]; rfl

private def pt3EpiState (s3 : MachineState) : MachineState :=
  let s4 := pt3SymEpi.res.st.toState s3 (pt3SymEpi.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 152) - 0x1000#64))
  s4.setPC (s4.getReg .x1 &&& ~~~1#64)

private theorem pt3Epi_spec (sp : Word)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x50340 ≤ sp.toNat - 144) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s3 : MachineState) (hpc3 : s3.pc = pt3B + BitVec.ofNat 64 (4 * 152))
    (hs3_2 : s3.getReg .x2 = sp - 64#64) :
    Steps signImage s3 9 9 (pt3EpiState s3) ∧
    (pt3EpiState s3).pc = s3.getMem (sp - 64#64) &&& ~~~1#64 ∧
    (pt3EpiState s3).getReg .x2 = sp ∧
    (pt3EpiState s3).getReg .x8 = s3.getMem (sp - 64#64 + 8#64) ∧
    (pt3EpiState s3).getReg .x9 = s3.getMem (sp - 64#64 + 16#64) ∧
    (pt3EpiState s3).getReg .x18 = s3.getMem (sp - 64#64 + 24#64) ∧
    (pt3EpiState s3).getReg .x19 = s3.getMem (sp - 64#64 + 32#64) ∧
    (pt3EpiState s3).getReg .x20 = s3.getMem (sp - 64#64 + 40#64) ∧
    (pt3EpiState s3).getReg .x21 = s3.getMem (sp - 64#64 + 48#64) ∧
    RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s3 (pt3EpiState s3) ∧
    (∀ a, (pt3EpiState s3).getMem a = s3.getMem a) := by
  have hsp_sub_nat : ∀ k ≤ 64, (sp - 64#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 64 + k := fun k hk => by
    have h64 : (sp - 64#64).toNat = sp.toNat - 64 := by
      rw [BitVec.toNat_sub, show (64#64 : Word).toNat = 64 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h64, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsubEpi : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 152)) pt3BlkEpi := CodeAt.sub codeAt_pt3 152 8 (by decide)
  have hoblEpi : pt3SymEpi.res.obligs s3 := by
    simp only [Result.obligs, pt3SymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ 8
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
        (by first | (have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
                  | (rw [show (_ : Word) = BitVec.ofNat 64 _ from rfl, hsp_sub_nat _ (by omega)]; omega))
  have hstEpi := symRun_reloc pt3SymEpi pt3IndepEpi hsubEpi s3 hpc3 hoblEpi
  set s4 := pt3SymEpi.res.st.toState s3 (pt3SymEpi.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 152) - 0x1000#64))
  have hpc4 : s4.pc = pt3B + BitVec.ofNat 64 (4 * 160) := by
    have hpc0 : pt3SymEpi.res.pc = .c 0x1020#64 := rfl
    dsimp only [s4]; rw [SymState.toState_pc, hpc0]; exact bv_reloc_idx pt3B 152 8
  have hregEpi : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] s3 s4 :=
    SymState.regsPreserved pt3PresEpi s3 _
  have hmemEpi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil pt3MemEpi s3 _
  have hs4_ra : s4.getReg .x1 = s3.getMem (sp - 64#64) := by
    simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, hs3_2, BitVec.add_zero]
  have hcs : pt3EpiState s3 = s4.setPC (s4.getReg .x1 &&& ~~~1#64) := rfl
  rw [hcs]
  refine ⟨Steps.of_eq (hstEpi.trans (Steps.of_ret codeAt_pt3 160 rfl s4 hpc4)) rfl rfl,
    by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_ra],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2]; bv_omega,
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    by rw [MachineState.getReg_setPC]; simp only [s4, SymState.toState_getReg, pt3SymEpi.res, RegFile.get, E.eval, BinOp.eval, hs3_2],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregEpi r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmemEpi a⟩

private theorem precomputeT3M_eq (skSeed : BitVec 128) :
    precomputeT3M skSeed =
      (treehashTblM skSeed 3 0 8 0 >>= fun lRes =>
       treehashTblM skSeed 3 0 8 1 >>= fun rRes =>
       pure (fun d i => if i < 2 ^ (8 - d) then lRes.2 d i else rRes.2 d i)) := by
  unfold precomputeT3M; simp only [htHeight]

private theorem precomp_steps_le :
    11 + (2 ^ 8 * 56500 - 200 + (12 + (2 ^ 8 * 56500 - 200) + (14 + 208 * (15 + DIVMOD128_STEPS) + 9))) ≤
      PRECOMP_STEPS := by
  unfold PRECOMP_STEPS DIVMOD128_STEPS; decide

/-- Full RV64IM specification of `precompute_t3` (`SG_PC_precompute_t3 = 0x2f64`):
    lockstep-simulates `Scheme.precomputeT3M skSeed`, establishing `T3TableAt t3`,
    `T3InMerkle t3`, and `L3Auth1ModTableAt (l3Auth1ModOf t3)`. -/
theorem precomputeT3_spec (skSeed : BitVec 128)
    (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_precompute_t3)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x50340 ≤ (s.getReg .x2).toNat - 144)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (precomputeT3M skSeed) PRECOMP_STEPS
      (fun t t3 cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        T3TableAt t3 t ∧
        T3InMerkle t3 ∧
        L3Auth1ModTableAt (l3Auth1ModOf t3) t ∧
        RegsPreserved pt3Clob s t ∧
        MemEqOutside (pt3Mem (s.getReg .x2)) s t ∧
        cost.steps ≤ PRECOMP_STEPS ∧ cost.cycles ≤ PRECOMP_CYCLES) := by
  set sp := s.getReg .x2 with hspdef
  have hsp_sub_nat : ∀ k ≤ 64, (sp - 64#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 64 + k := fun k hk => by
    have h64 : (sp - 64#64).toNat = sp.toNat - 64 := by
      rw [BitVec.toNat_sub, show (64#64 : Word).toNat = 64 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h64, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  obtain ⟨s1, hstPro, hpc1, hs1_2, hs1_8, hs1_9, hs1_18, hsav0, hsav8, hsav16, hsav24, hsav32, hsav40, hsav48, hregPro, hmemPro⟩ :=
    pt3Pro_spec s hpc hsp_al hsp_lo hsp_hi
  have hsubNx : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 133)) pt3BlkNextLeaf := CodeAt.sub codeAt_pt3 133 2 (by decide)
  have hsubMI : CodeAt signImage (pt3B + BitVec.ofNat 64 (4 * 135)) pt3BlkModInit := CodeAt.sub codeAt_pt3 135 2 (by decide)
  have hleft := pt3Subtree_spec skSeed sp hsp_al hsp_lo hsp_hi 8 0 s1 (by decide) (by decide) hpc1 hs1_2
    (by simpa using hs1_8) hs1_9 hs1_18
    (by rw [hmemPro 16#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk0])
    (by rw [hmemPro 24#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk1])
  rw [precomputeT3M_eq]
  refine (SimRun.steps_then hstPro
    (SimRun.bind (m₂ := 12 + (2 ^ 8 * 56500 - 200) + (14 + 208 * (15 + DIVMOD128_STEPS) + 9))
      (P₂ := fun _ _ _ t t3 c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧ T3TableAt t3 t ∧ T3InMerkle t3 ∧
        L3Auth1ModTableAt (l3Auth1ModOf t3) t ∧ RegsPreserved pt3Clob s t ∧
        MemEqOutside (pt3Mem sp) s t ∧
        c.steps ≤ 12 + (2 ^ 8 * 56500 - 200) + (14 + 208 * (15 + DIVMOD128_STEPS) + 9) ∧
        c.cycles ≤ 12 + (2 ^ 8 * 316500 - 500) + (14 + 208 * (15 + DIVMOD128_CYCLES) + 9))
      hleft (fun s2 lRes _ hP1 _ => ?_))).conseq (m₂ := PRECOMP_STEPS) precomp_steps_le ?_
  · obtain ⟨hs2_pc, hs2_8, hs2_19, hs2_20, hs2_14, hs2_15, hs2_16, hlSelf, hsubL, hmkL, _, _, hregL, hmemL, _, _⟩ := hP1
    -- Store `T_3[8][0]` (`d = 8` → branches straight to `pt3_next_leaf` `w[133]`)
    obtain ⟨s3, hstStL, hs3_pc_raw, hstL0, hstL8, hstL16, hstLoth, hregStL⟩ :=
      pt3StoreT3_spec 8 0 (merkleNodeOf lRes.1) (by decide) (by decide) s2 hs2_pc hs2_19 hs2_20 hs2_14 hs2_15 hs2_16
    have hs3_pc : s3.pc = pt3B + BitVec.ofNat 64 (4 * 133) := by simpa using hs3_pc_raw
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 255 := by rw [hregStL .x8 (by decide), hs2_8]; rfl
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 512 := (hregStL .x9 (by decide)).trans ((hregL .x9 (by decide)).trans hs1_9)
    have hstNx1 := symRun_reloc pt3SymNextLeaf pt3IndepNextLeaf hsubNx s3 hs3_pc trivial
    set s4 := pt3SymNextLeaf.res.st.toState s3 (pt3SymNextLeaf.res.pc.eval s3 + (pt3B + BitVec.ofNat 64 (4 * 133) - 0x1000#64))
    have hregNx1 : RegsPreserved [.x8] s3 s4 := SymState.regsPreserved pt3PresNextLeaf s3 _
    have hmemNx1 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil pt3MemNextLeaf s3 _
    have hpc4 : s4.pc = pt3B + BitVec.ofNat 64 (4 * 11) := by
      simp only [s4, SymState.toState_pc, pt3SymNextLeaf.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_9]
      have hlt : BitVec.slt (BitVec.ofNat 64 255 + 1#64) (BitVec.ofNat 64 512) = true := by decide
      rw [hlt]; simp only [↓reduceIte]; unfold pt3B; decide
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (1 * 2 ^ 8) := by
      simp only [s4, SymState.toState_getReg, pt3SymNextLeaf.res, RegFile.get, E.eval, BinOp.eval, hs3_8]; decide
    have hmem24 : MemEqOutside (pt3SubMem sp) s2 s4 := fun a ha => by
      have ht3r := ha (0x20000, 0x44000) (by simp [pt3SubMem])
      rw [hmemNx1, hstLoth a (by intro h; rw [h, show t3Slot 8 0 = t3Slot 8 0 + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 8 0 (by decide) (by decide) 0 (by decide)] at ht3r; omega)
                             (by intro h; rw [h, t3Slot_toNat32 8 0 (by decide) (by decide) 8 (by decide)] at ht3r; omega)
                             (by intro h; rw [h, t3Slot_toNat32 8 0 (by decide) (by decide) 16 (by decide)] at ht3r; omega)]
    have hreg14 : RegsPreserved pt3BodyClob s1 s4 :=
      (hregL.trans hregStL (fun _ h => h) (by decide)).trans hregNx1 (fun _ h => h) (by decide)
    have hmem14 : MemEqOutside (pt3SubMem sp) s1 s4 := hmemL.trans hmem24
    have hright := pt3Subtree_spec skSeed sp hsp_al hsp_lo hsp_hi 8 1 s4 (by decide) (by decide) hpc4
      ((hreg14 .x2 (by decide)).trans hs1_2) hs4_8 ((hreg14 .x9 (by decide)).trans hs1_9) ((hreg14 .x18 (by decide)).trans hs1_18)
      (by rw [hmem14 16#64 (fun r hr => by simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (left; first | decide | (simp; omega))),
              hmemPro 16#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk0])
      (by rw [hmem14 24#64 (fun r hr => by simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (left; first | decide | (simp; omega))),
              hmemPro 24#64 (fun r hr => by simp at hr; rw [hr, ← hspdef]; left; simp; omega), hsk1])
    refine (SimRun.steps_then (Steps.of_eq (hstStL.trans hstNx1) rfl rfl : Steps signImage s2 12 12 s4)
      (SimRun.bind (m₂ := 14 + 208 * (15 + DIVMOD128_STEPS) + 9)
        (P₂ := fun _ _ _ t t3 c =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧ T3TableAt t3 t ∧ T3InMerkle t3 ∧
          L3Auth1ModTableAt (l3Auth1ModOf t3) t ∧ RegsPreserved pt3Clob s t ∧
          MemEqOutside (pt3Mem sp) s t ∧
          c.steps ≤ 14 + 208 * (15 + DIVMOD128_STEPS) + 9 ∧
          c.cycles ≤ 14 + 208 * (15 + DIVMOD128_CYCLES) + 9)
        hright (fun s5 rRes _ hP2 _ => ?_))).conseq (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) ?_
    · obtain ⟨hs5_pc, hs5_8, hs5_19, hs5_20, hs5_14, hs5_15, hs5_16, hrSelf, hsubR, hmkR, houtR, _, hregR, hmemR, _, _⟩ := hP2
      -- Store `T_3[8][1]`, `pt3_next_leaf` (511 → 512, falls through to `w[135]`), `pt3ModLoop_spec`, epilogue!
      obtain ⟨s6, hstStR, hs6_pc_raw, hstR0, hstR8, hstR16, hstRoth, hregStR⟩ :=
        pt3StoreT3_spec 8 1 (merkleNodeOf rRes.1) (by decide) (by decide) s5 hs5_pc hs5_19 hs5_20 hs5_14 hs5_15 hs5_16
      have hs6_pc : s6.pc = pt3B + BitVec.ofNat 64 (4 * 133) := by simpa using hs6_pc_raw
      have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 511 := by rw [hregStR .x8 (by decide), hs5_8]; rfl
      have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 512 := (hregStR .x9 (by decide)).trans ((hregR .x9 (by decide)).trans ((hreg14 .x9 (by decide)).trans hs1_9))
      have hstNx2 := symRun_reloc pt3SymNextLeaf pt3IndepNextLeaf hsubNx s6 hs6_pc trivial
      set s7 := pt3SymNextLeaf.res.st.toState s6 (pt3SymNextLeaf.res.pc.eval s6 + (pt3B + BitVec.ofNat 64 (4 * 133) - 0x1000#64))
      have hregNx2 : RegsPreserved [.x8] s6 s7 := SymState.regsPreserved pt3PresNextLeaf s6 _
      have hmemNx2 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil pt3MemNextLeaf s6 _
      have hpc7 : s7.pc = pt3B + BitVec.ofNat 64 (4 * 135) := by
        simp only [s7, SymState.toState_pc, pt3SymNextLeaf.res, E.eval, BinOp.eval, CmpOp.eval, hs6_8, hs6_9]
        have hlt : BitVec.slt (BitVec.ofNat 64 511 + 1#64) (BitVec.ofNat 64 512) = false := by decide
        rw [hlt]; simp only [Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_idx pt3B 133 2
      have hstMI := symRun_reloc pt3SymModInit pt3IndepModInit hsubMI s7 hpc7 trivial
      set s8 := pt3SymModInit.res.st.toState s7 (pt3SymModInit.res.pc.eval s7 + (pt3B + BitVec.ofNat 64 (4 * 135) - 0x1000#64))
      have hregMI : RegsPreserved [.x8, .x9] s7 s8 := SymState.regsPreserved pt3PresModInit s7 _
      have hmemMI : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil pt3MemModInit s7 _
      have hpc8 : s8.pc = pt3B + BitVec.ofNat 64 (4 * 137) := by
        simp only [s8, SymState.toState_pc, pt3SymModInit.res, E.eval]; exact bv_reloc_idx pt3B 135 2
      set t3 : Nat → Nat → Node := fun d i => if i < 2 ^ (8 - d) then lRes.2 d i else rRes.2 d i
      have ht3m : T3InMerkle t3 := by
        intro d hd i hi
        have hpow : 2 ^ (9 - d) = 2 * 2 ^ (8 - d) := by rw [show 9 - d = (8 - d) + 1 by omega, Nat.pow_succ]; ring
        dsimp only [t3]
        by_cases hside : i < 2 ^ (8 - d)
        · rw [if_pos hside]; exact hmkL d (by omega) i (by omega) (by simpa using hside)
        · rw [if_neg hside]; exact hmkR d (by omega) i (by omega) (by rw [hpow] at hi; omega)
      have ht3_s8 : T3TableAt t3 s8 := by
        intro d hd i hi
        have hpow : 2 ^ (9 - d) = 2 * 2 ^ (8 - d) := by rw [show 9 - d = (8 - d) + 1 by omega, Nat.pow_succ]; ring
        have h86 : s8.getMem (t3Slot d i) = s6.getMem (t3Slot d i) ∧
            s8.getMem (t3Slot d i + 8#64) = s6.getMem (t3Slot d i + 8#64) ∧
            s8.getMem (t3Slot d i + 16#64) = s6.getMem (t3Slot d i + 16#64) :=
          ⟨(hmemMI _).trans (hmemNx2 _), (hmemMI _).trans (hmemNx2 _), (hmemMI _).trans (hmemNx2 _)⟩
        dsimp only [t3]
        by_cases hd8 : d = 8
        · subst hd8; simp only [Nat.sub_self, Nat.pow_zero] at hi ⊢
          by_cases hi0 : i = 0
          · subst hi0; rw [if_pos (by decide), hlSelf]
            have h65 := hst_t3Slot_other (d₁ := 8) (i₁ := 0) (d₂ := 8) (i₂ := 1) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide)) hstRoth
            have h54 := houtR 8 (by decide) 0 (by decide) (by omega)
            exact ⟨h86.1.trans (h65.1.trans (h54.1.trans ((hmemNx1 _).trans hstL0))),
                   h86.2.1.trans (h65.2.1.trans (h54.2.1.trans ((hmemNx1 _).trans hstL8))),
                   h86.2.2.trans (h65.2.2.trans (h54.2.2.trans ((hmemNx1 _).trans hstL16)))⟩
          · have hi1 : i = 1 := by omega
            subst hi1; rw [if_neg (by decide), hrSelf]
            exact ⟨h86.1.trans hstR0, h86.2.1.trans hstR8, h86.2.2.trans hstR16⟩
        · have h65 := hst_t3Slot_other hd hi (by decide) (by decide) (Or.inl hd8) hstRoth
          by_cases hside : i < 2 ^ (8 - d)
          · rw [if_pos hside]
            have h54 := houtR d hd i hi (by intro ⟨_, hlo, _⟩; simp at hlo; omega)
            have h32 := hst_t3Slot_other hd hi (by decide) (by decide) (Or.inl hd8) hstLoth
            have h42 : s4.getMem (t3Slot d i) = s2.getMem (t3Slot d i) ∧
                s4.getMem (t3Slot d i + 8#64) = s2.getMem (t3Slot d i + 8#64) ∧
                s4.getMem (t3Slot d i + 16#64) = s2.getMem (t3Slot d i + 16#64) :=
              ⟨(hmemNx1 _).trans h32.1, (hmemNx1 _).trans h32.2.1, (hmemNx1 _).trans h32.2.2⟩
            have h2 := hsubL d (by omega) i (by omega) (by simpa using hside)
            exact ⟨h86.1.trans (h65.1.trans (h54.1.trans (h42.1.trans h2.1))),
                   h86.2.1.trans (h65.2.1.trans (h54.2.1.trans (h42.2.1.trans h2.2.1))),
                   h86.2.2.trans (h65.2.2.trans (h54.2.2.trans (h42.2.2.trans h2.2.2)))⟩
          · rw [if_neg hside]
            have h5 := hsubR d (by omega) i (by simpa using (show 2 ^ (8 - d) ≤ i by omega)) (by rw [hpow] at hi; omega)
            exact ⟨h86.1.trans (h65.1.trans h5.1), h86.2.1.trans (h65.2.1.trans h5.2.1), h86.2.2.trans (h65.2.2.trans h5.2.2)⟩
      obtain ⟨s9, hstMod, hs9_pc, htab9, hregMod, hmemMod⟩ :=
        pt3ModLoop_spec t3 ht3m 208 0 s8 rfl (by simpa using hpc8)
          (by simp [s8, pt3SymModInit.res, RegFile.get, E.eval])
          (by simp [s8, pt3SymModInit.res, RegFile.get, E.eval]) ht3_s8 (fun k hk => by omega)
      have hs9_2 : s9.getReg .x2 = sp - 64#64 :=
        (hregMod .x2 (by decide)).trans ((hregMI .x2 (by decide)).trans ((hregNx2 .x2 (by decide)).trans
          ((hregStR .x2 (by decide)).trans ((hregR .x2 (by decide)).trans ((hreg14 .x2 (by decide)).trans hs1_2)))))
      obtain ⟨hstEpi, hepc, he2, he8, he9, he18, he19, he20, he21, hregEpi, hmemEpi⟩ :=
        pt3Epi_spec sp hsp_al hsp_lo hsp_hi s9 hs9_pc hs9_2
      have hmem58 : MemEqOutside (pt3SubMem sp) s5 s8 := fun a ha => by
        have ht3r := ha (0x20000, 0x44000) (by simp [pt3SubMem])
        rw [hmemMI, hmemNx2, hstRoth a (by intro h; rw [h, show t3Slot 8 1 = t3Slot 8 1 + BitVec.ofNat 64 0 by simp, t3Slot_toNat32 8 1 (by decide) (by decide) 0 (by decide)] at ht3r; omega)
                                       (by intro h; rw [h, t3Slot_toNat32 8 1 (by decide) (by decide) 8 (by decide)] at ht3r; omega)
                                       (by intro h; rw [h, t3Slot_toNat32 8 1 (by decide) (by decide) 16 (by decide)] at ht3r; omega)]
      have hmem18 : MemEqOutside (pt3SubMem sp) s1 s8 := (hmem14.trans hmemR).trans hmem58
      have hstk : ∀ k ≤ 48, s9.getMem (sp - 64#64 + BitVec.ofNat 64 k) = s1.getMem (sp - 64#64 + BitVec.ofNat 64 k) := fun k hk => by
        rw [hmemMod _ (fun r hr => by simp at hr; rw [hr]; right; rw [hsp_sub_nat k (by omega)]; omega),
            hmem18 _ (fun r hr => by simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (right; rw [hsp_sub_nat k (by omega)]; omega))]
      have hstk0 : s9.getMem (sp - 64#64) = s1.getMem (sp - 64#64) := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hstk 0 (by omega)
      have hmem_s_t : MemEqOutside (pt3Mem sp) s (pt3EpiState s9) := fun a ha => by
        rw [hmemEpi, hmemMod a (fun r hr => by simp at hr; rw [hr]; exact ha (0x50000, 0x50340) (by simp [pt3Mem])),
            hmem18 a (fun r hr => by
              simp [pt3SubMem] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact ha (0x1000, 0x11c0) (by simp [pt3Mem])
              · exact ha (0x1200, 0x1220) (by simp [pt3Mem])
              · exact ha (0x1600, 0x1700) (by simp [pt3Mem])
              · exact ha (0x2800, 0x2980) (by simp [pt3Mem])
              · exact ha (0x2a00, 0x2a10) (by simp [pt3Mem])
              · exact ha (0x20000, 0x44000) (by simp [pt3Mem])
              · have := ha (sp.toNat - 144, sp.toNat) (by simp [pt3Mem]); omega),
            hmemPro a (fun r hr => by simp at hr; rw [hr, ← hspdef]; have := ha (sp.toNat - 144, sp.toNat) (by simp [pt3Mem]); omega)]
      have hstNx_eq : pt3SymNextLeaf.res.steps = 2 := rfl
      have hcyNx_eq : pt3SymNextLeaf.res.cycles = 2 := rfl
      have hstMI_eq : pt3SymModInit.res.steps = 2 := rfl
      have hcyMI_eq : pt3SymModInit.res.cycles = 2 := rfl
      have hst5_end : Steps signImage s5 (14 + 208 * (15 + DIVMOD128_STEPS) + 9) (14 + 208 * (15 + DIVMOD128_CYCLES) + 9) (pt3EpiState s9) :=
        Steps.of_eq ((((hstStR.trans hstNx2).trans hstMI).trans hstMod).trans hstEpi)
          (by rw [hstNx_eq, hstMI_eq]) (by rw [hcyNx_eq, hcyMI_eq])
      refine (SimRun.of_steps_val t3 hst5_end).conseq
        (m₂ := 14 + 208 * (15 + DIVMOD128_STEPS) + 9) le_rfl ?_
      rintro u res c ⟨hu, hres, hc⟩ _
      subst hu hres hc
      have ht3_s9 : T3TableAt t3 s9 := ht3_s8.of_memEqOutside hmemMod (by decide)
      have hreg_end : RegsPreserved pt3Clob s (pt3EpiState s9) := by
        intro r hr
        by_cases h2 : r = .x2;   · subst h2; exact he2.trans hspdef
        by_cases h8 : r = .x8;   · subst h8; rw [he8, hstk 8 (by omega), hsav8]
        by_cases h9 : r = .x9;   · subst h9; rw [he9, hstk 16 (by omega), hsav16]
        by_cases h18 : r = .x18; · subst h18; rw [he18, hstk 24 (by omega), hsav24]
        by_cases h19 : r = .x19; · subst h19; rw [he19, hstk 32 (by omega), hsav32]
        by_cases h20 : r = .x20; · subst h20; rw [he20, hstk 40 (by omega), hsav40]
        by_cases h21 : r = .x21; · subst h21; rw [he21, hstk 48 (by omega), hsav48]
        have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
        have hnb : r ∉ pt3BodyClob := by
          intro h; apply hr; simp [pt3BodyClob] at h
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
        rw [hregEpi r (by simp [h1, h2, h8, h9, h18, h19, h20, h21]),
            hregMod r (by intro h; apply hr; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide),
            hregMI r (by simp [h8, h9]), hregNx2 r (by simp [h8]),
            hregStR r (by intro h; apply hr; simp at h; rcases h with rfl|rfl <;> decide),
            hregR r hnb, hreg14 r hnb, hregPro r (by simp [h2, h8, h9, h18])]
      exact ⟨by rw [hepc, hstk0, hsav0],
        fun d hd i hi => by
          have h := ht3_s9 d hd i hi
          exact ⟨(hmemEpi _).trans h.1, (hmemEpi _).trans h.2.1, (hmemEpi _).trans h.2.2⟩,
        ht3m,
        fun l3 hl3 => by
          have h := htab9 l3 hl3
          exact ⟨by rw [show (pt3EpiState s9).getWord32 _ = s9.getWord32 _ by unfold MachineState.getWord32; rw [hmemEpi]]; exact h.1, h.2⟩,
        hreg_end, hmem_s_t, le_rfl, le_rfl⟩
    · rintro t t3 c ⟨c0, ⟨s5, rRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
        ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, hc12⟩, _, hcc⟩ _
      exact ⟨h1, h2, h3, h4, h5, h6, by rw [hcc, hc12]; simp only [ExecCost.add]; omega, by rw [hcc, hc12]; simp only [ExecCost.add]; omega⟩
  · rintro t t3 c ⟨c0, ⟨s2, lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
      ⟨h1, h2, h3, h4, h5, h6, hst2, hcy2⟩, _, hc12⟩, _, hcc⟩ _
    have hdmS : DIVMOD128_STEPS ≤ 200 := by unfold DIVMOD128_STEPS; decide
    have hdmC : DIVMOD128_CYCLES ≤ 200 := by unfold DIVMOD128_CYCLES; decide
    exact ⟨h1, h2, h3, h4, h5, h6,
      by rw [hcc, hc12]; unfold PRECOMP_STEPS at *; simp only [ExecCost.add]; omega,
      by rw [hcc, hc12]; unfold PRECOMP_CYCLES at *; simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignPrecomp
