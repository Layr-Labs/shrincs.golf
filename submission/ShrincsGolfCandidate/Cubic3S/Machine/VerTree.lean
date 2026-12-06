import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Images
import ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
import ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-!
# `Cubic3S` Hypertree Layer Verifier Machine Refinement (`VerTree.lean`)

Exact RV64IM-to-oracle-spec refinement for `ht_ver_tree` (`VR_CODE_ht_ver_tree`,
`152` instructions at `VR_PC_ht_ver_tree = 0x1cd4#64`) for any layer `l : Fin 4`:
- `htVerLeaf_spec`: WOTS+C chain loop (`hvt_ch`) + `6`-block `H_wots_pk` (`ECALL`
  matching `Wire.wireWotsPk` bit-for-bit, followed by `hout_red` merkle reduction),
  refining `verifyLeafMLocal` (`rfl`-equal to `Scheme.verifyLeafM`).
- `htVerAuth_spec`: Merkle auth path climb (`hvt_auth`), calling `read_narr`,
  `hash_pair` (`Wire.wireHtNode`), and `hout_red` on internal levels, and finishing
  with `store_child` (`ChildAt`) for `l < 3` or raw `ADDR_HOUT` (`HoutRawAt`) for `l = 3`,
  refining `verifyAuthGoLocal` (`rfl`-equal to `Scheme.verifyAuthGo`).
- `htVerTree_spec`: Full `ht_ver_tree` refinement with:
  - exact block count `c.blocks = htV l.val + 6 + (if l.val < 3 then htHeight l.val - 1 else htHeight l.val)`
  - exact call count `c.calls = htV l.val + 1 + (if l.val < 3 then htHeight l.val - 1 else htHeight l.val)`
  - tight parametric cycle and step bounds
  - `RegsPreserved htVerClob s t` (preserving `.x0..x4, .x8, .x9, .x18..x24, .x27`)
  - `MemEqOutside (htMemRanges sp) s t`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.VerTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-! ============================================================================
    1. Pure `BitVec`, Memory Frame, & `RODATA` Helpers
    ============================================================================ -/

private theorem spSub64_off_toNat {sp : Word} (hsp : 0x10000 + 64 ≤ sp.toNat)
    (off : Nat) (hoff : off ≤ 56) :
    ((sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off).toNat = sp.toNat - 64 + off := by
  have h1 : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp + 0xffffffffffffffc0#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_add]
    have hval : (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 := rfl
    rw [hval]
    omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]

private theorem sp_sub64_add64 {sp : Word} :
    (sp + 0xffffffffffffffc0#64) + 64#64 = sp := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add]
  rw [show (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 from rfl,
      show (64#64 : Word).toNat = 64 from rfl]
  have := sp.isLt
  omega

private theorem bv_and1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 1#64 = if n % 2 = 0 then 0#64 else 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h : n % 2 = 0
  · simp [h]
  · have h1 : n % 2 = 1 := by omega
    simp [h1]

private theorem bv_zeroExtend_byte (v : Nat) (hv : v < 256) :
    (BitVec.ofNat 8 v).zeroExtend 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  change (BitVec.setWidth 64 (BitVec.ofNat 8 v)).toNat = (BitVec.ofNat 64 v).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]

private theorem roAddr_add_eq (a b : Nat) (_hab : a + b < RODATA_LEN) :
    (RODATA_BASE + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = RODATA_BASE + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

def roByte (off : Nat) : BitVec 8  := roData.getD off 0#8
def roU16  (off : Nat) : BitVec 16 := roByte (off + 1) ++ roByte off
def roU32  (off : Nat) : BitVec 32 := roU16 (off + 2) ++ roU16 off
def roU64  (off : Nat) : BitVec 64 := roU32 (off + 4) ++ roU32 off

private theorem getLsbD_roU16 (off i : Nat) :
    (roU16 off).getLsbD i = if i < 8 then (roByte off).getLsbD i else (roByte (off + 1)).getLsbD (i - 8) := by
  unfold roU16; rw [BitVec.getLsbD_append]

private theorem getLsbD_roU32 (off i : Nat) :
    (roU32 off).getLsbD i = if i < 16 then (roU16 off).getLsbD i else (roU16 (off + 2)).getLsbD (i - 16) := by
  unfold roU32; rw [BitVec.getLsbD_append]

private theorem getLsbD_roU64 (off i : Nat) :
    (roU64 off).getLsbD i = if i < 32 then (roU32 off).getLsbD i else (roU32 (off + 4)).getLsbD (i - 32) := by
  unfold roU64; rw [BitVec.getLsbD_append]

private theorem getByte_eq_extractByte_of_aligned (s : MachineState) (a : Word) (k : Nat)
    (hal : a.toNat % 8 = 0) (hk : k < 8) (hbound : a.toNat + 8 < 2 ^ 64) :
    s.getByte (a + BitVec.ofNat 64 k) = extractByte (s.getMem a) k := by
  have h := getByte_aligned_eq s a hal 0 k hk (by omega)
  have h1 : BitVec.ofNat 64 (a.toNat + (8 * 0 + k)) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [← h1, h, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem roData_getMem {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 8 = 0) (hlt : off + 8 ≤ RODATA_LEN) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 off) = roU64 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  have ha_al : a.toNat % 8 = 0 := by rw [ha_toNat, RODATA_LO]; omega
  have ha_bd : a.toNat + 8 < 2 ^ 64 := by rw [ha_toNat, RODATA_LO, RODATA_LEN] at *; omega
  have hbyte : ∀ k < 8, extractByte (s.getMem a) k = roByte (off + k) := by
    intro k hk
    rw [← getByte_eq_extractByte_of_aligned s a k ha_al hk ha_bd]
    have haddr : a + BitVec.ofNat 64 k = RODATA_BASE + BitVec.ofNat 64 (off + k) :=
      roAddr_add_eq off k (by omega)
    rw [haddr]
    exact h (off + k) (by unfold RODATA_LEN at *; omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hbyte (i / 8) (by omega))
  rw [extractByte_getLsbD] at hb
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hmul : (i / 8) * 8 + i % 8 = i := by omega
  simp only [hlt8, decide_true, Bool.true_and, hmul] at hb
  rw [hb]
  have hdiv : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
              i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hdiv with hd | hd | hd | hd | hd | hd | hd | hd <;>
    · have hi' : 8 * (i / 8) ≤ i ∧ i < 8 * (i / 8) + 8 := by omega
      rw [hd] at hi' ⊢
      simp only [roU64, roU32, roU16, BitVec.getLsbD_append]
      split_ifs <;> first | omega | (congr 1; omega)

theorem roData_getHalfword {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 2 = 0) (hlt : off + 2 ≤ RODATA_LEN) :
    s.getHalfword (RODATA_BASE + BitVec.ofNat 64 off) = roU16 off := by
  set off8 := off - off % 8
  have h8 : off8 % 8 = 0 := by omega
  have hlt8 : off8 + 8 ≤ RODATA_LEN := by unfold RODATA_LEN at *; omega
  have hmem := roData_getMem h off8 h8 hlt8
  have ha_toNat : (RODATA_BASE + BitVec.ofNat 64 off).toNat = RODATA_LO + off :=
    roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  have ha8_toNat : (RODATA_BASE + BitVec.ofNat 64 off8).toNat = RODATA_LO + off8 :=
    roData_addr_toNat off8 (by unfold RODATA_LEN at *; omega)
  have halign : alignToDword (RODATA_BASE + BitVec.ofNat 64 off) = RODATA_BASE + BitVec.ofNat 64 off8 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha_toNat, ha8_toNat, RODATA_LO]; omega
  have hsplit : off = off8 ∨ off = off8 + 2 ∨ off = off8 + 4 ∨ off = off8 + 6 := by omega
  unfold MachineState.getHalfword
  rw [halign, hmem, byteOffset_eq, ha_toNat]
  rcases hsplit with h0 | h2 | h4 | h6
  · rw [h0]
    have hbo : (RODATA_LO + off8) % 8 / 2 = 0 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add,
      getLsbD_roU64, getLsbD_roU32, show i < 32 by omega, ↓reduceIte]
  · rw [h2]
    have hbo : (RODATA_LO + (off8 + 2)) % 8 / 2 = 1 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, Nat.one_mul, getLsbD_roU64, getLsbD_roU32,
      show 16 + i < 32 by omega, show ¬(16 + i < 16) by omega, ↓reduceIte, show 16 + i - 16 = i by omega]
  · rw [h4]
    have hbo : (RODATA_LO + (off8 + 4)) % 8 / 2 = 2 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, show 2 * 16 = 32 from rfl, getLsbD_roU64, getLsbD_roU32,
      show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega, ↓reduceIte]
  · rw [h6]
    have hbo : (RODATA_LO + (off8 + 6)) % 8 / 2 = 3 := by unfold RODATA_LO; omega
    rw [hbo]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractHalfword_getLsbD]
    simp only [hi, decide_true, Bool.true_and, show 3 * 16 = 48 from rfl, getLsbD_roU64, getLsbD_roU32,
      show ¬(48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega,
      show ¬(16 + i < 16) by omega, show 16 + i - 16 = i by omega,
      show off8 + 4 + 2 = off8 + 6 by omega, ↓reduceIte]

set_option maxRecDepth 200000 in
theorem ro_htTreeParams (l : Fin 4) :
    (roByte (400 + 64 * l.val + 0x2c)).zeroExtend 64 = BitVec.ofNat 64 (htL l.val) ∧
    (roByte (400 + 64 * l.val + 0x2d)).zeroExtend 64 = BitVec.ofNat 64 (htWLo l.val) ∧
    (roByte (400 + 64 * l.val + 0x2e)).zeroExtend 64 = BitVec.ofNat 64 (htLHi l.val) ∧
    (roU16  (400 + 64 * l.val + 0x28)).zeroExtend 64 = BitVec.ofNat 64 (htHeight l.val) ∧
    (roU16  (400 + 64 * l.val + 0x32)).zeroExtend 64 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) ∧
    (roU16  (400 + 64 * l.val + 0x34)).zeroExtend 64 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val) := by
  fin_cases l <;> decide

/-! ### Clobber Lists & Memory Work Ranges -/

def htVerClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x25, .x26, .x28, .x29, .x30, .x31]

private def hvLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x25, .x26, .x28, .x29, .x30, .x31]

private def hvAuthClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def hvChPrePostClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def hvCpClob : List Reg :=
  [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x30, .x31]

private def hvZpClob : List Reg := [.x7]

private def hvAuthBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def hvAuthRedClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16, .x28]

private def hvAuthNo22Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

def htWorkRanges : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1380, 0x13C0), (0x1400, 0x1600)]

def htMemRanges (sp : Word) : List (Nat × Nat) :=
  (sp.toNat - 64, sp.toNat) :: htWorkRanges

private theorem memEqOutside_mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (hsub : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) (h : MemEqOutside r₁ s t) :
    MemEqOutside r₂ s t := by
  intro a ha
  apply h a
  intro x hx
  obtain ⟨y, hy, hlo, hhi⟩ := hsub x hx
  have := ha y hy
  omega

private theorem roData_of_memEq {s t : MachineState} (hro : RoDataAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : RoDataAt t :=
  hro.of_memEqOutside (ranges := [(0, 0)]) (fun a _ => hm a)
    (fun rng hr => by simp at hr; subst hr; unfold RODATA_LO; omega)

private theorem word_add_eq_iff (sp c1 c2 : Word) : (sp + c1 = sp + c2) ↔ (c1 = c2) :=
  ⟨fun h => by simpa [BitVec.add_comm, BitVec.add_sub_cancel] using congrArg (· - sp) h, fun h => h ▸ rfl⟩

private theorem memEqOutside_work_to_ht {sp : Word} {s t : MachineState}
    (h : MemEqOutside htWorkRanges s t) : MemEqOutside (htMemRanges sp) s t :=
  memEqOutside_mono (fun x hx => by
    simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x1180), by simp only [htMemRanges, List.mem_cons]; right; simp [htWorkRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp only [htMemRanges, List.mem_cons]; right; simp [htWorkRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1380, 0x13C0), by simp only [htMemRanges, List.mem_cons]; right; simp [htWorkRanges], le_rfl, le_rfl⟩
    · exact ⟨(0x1400, 0x1600), by simp only [htMemRanges, List.mem_cons]; right; simp [htWorkRanges], le_rfl, le_rfl⟩) h

private theorem memEqOutside_buf_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t) : MemEqOutside htWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨(0x1000, 0x1180), by simp [htWorkRanges], le_rfl, by omega⟩
    · exact ⟨(0x1200, 0x1220), by simp [htWorkRanges], le_rfl, le_rfl⟩) h

private theorem memEqOutside_child_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1380, 0x13C0)] s t) : MemEqOutside htWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact ⟨(0x1380, 0x13C0), by simp [htWorkRanges], le_rfl, le_rfl⟩) h

private theorem memEqOutside_hout_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1200, 0x1220)] s t) : MemEqOutside htWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact ⟨(0x1200, 0x1220), by simp [htWorkRanges], le_rfl, le_rfl⟩) h

private theorem memEqOutside_hbuf384_to_work {s t : MachineState}
    (h : MemEqOutside [(0x1000, 0x1180)] s t) : MemEqOutside htWorkRanges s t :=
  memEqOutside_mono (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact ⟨(0x1000, 0x1180), by simp [htWorkRanges], le_rfl, le_rfl⟩) h

private theorem roData_of_work {s t : MachineState} (hro : RoDataAt s)
    (hm : MemEqOutside htWorkRanges s t) : RoDataAt t :=
  hro.of_memEqOutside hm (fun rng hrng => by
    simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> (unfold RODATA_LO; omega))

/-! ============================================================================
    2. Local Spec (`rfl`-aligned with `Scheme`) & Machine State Predicates
    ============================================================================ -/

abbrev WotsDigitsLocal (l : Nat) := (ci : Fin (htL l)) → Fin (htBase l ci.val)

def wotsSumLocal (l : Nat) (d : WotsDigitsLocal l) : Nat :=
  ∑ ci : Fin (htL l), (d ci).val

def htChainBaseLocal : Nat → Nat
  | 0 => 50
  | 1 => 70
  | 2 => 91
  | _ => 110

def htMerkleBaseLocal : Nat → Nat
  | 0 => 3
  | 1 => 12
  | 2 => 22
  | _ => 31

private theorem nodesHiMask_lt (xs : List Node) : nodesHiMask xs < 2 ^ xs.length := by
  unfold nodesHiMask
  suffices ∀ (k : Nat), k ≤ xs.length →
      (List.range k).foldl (fun a i => a + nodeHiBit (xs.getD i 0) * 2 ^ i) 0 < 2 ^ k from
    this xs.length le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hih := ih (by omega)
    have hhb : nodeHiBit (xs.getD k 0) < 2 := by unfold nodeHiBit; split_ifs <;> omega
    rw [Nat.pow_succ]
    have hmul : nodeHiBit (xs.getD k 0) * 2 ^ k ≤ 2 ^ k := by
      by_cases h0 : nodeHiBit (xs.getD k 0) = 0
      · rw [h0, Nat.zero_mul]; exact Nat.zero_le _
      · have h1 : nodeHiBit (xs.getD k 0) = 1 := by omega
        rw [h1, Nat.one_mul]
    omega

private theorem foldl_nodesHiMask_append (xs : List Node) (x : Node) :
    nodesHiMask (xs ++ [x]) = nodesHiMask xs + nodeHiBit x * 2 ^ xs.length := by
  unfold nodesHiMask
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hlast : (xs ++ [x]).getD xs.length 0 = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  rw [hlast]
  apply congrArg (· + nodeHiBit x * 2 ^ xs.length)
  suffices ∀ (ys : List Nat) (a0 : Nat),
      (∀ y ∈ ys, y < xs.length) →
      ys.foldl (fun a i => a + nodeHiBit ((xs ++ [x]).getD i 0) * 2 ^ i) a0 =
        ys.foldl (fun a i => a + nodeHiBit (xs.getD i 0) * 2 ^ i) a0 by
    exact this (List.range xs.length) 0 (fun y hy => List.mem_range.mp hy)
  intro ys
  induction ys with
  | nil => intro _ _; simp only [List.foldl_nil]
  | cons y ys ih =>
    intro a0 hys
    simp only [List.foldl_cons]
    have hy : y < xs.length := hys y List.mem_cons_self
    have hget : (xs ++ [x]).getD y 0 = xs.getD y 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hy]
    rw [hget]
    exact ih _ (fun z hz => hys z (List.mem_cons_of_mem y hz))

def wotsStep1IdxLocal (l : Nat) (d : WotsDigitsLocal l) : Nat :=
  (List.range (htL l)).foldl
    (fun acc ci => if h : ci < htL l then if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else acc else acc) 0

theorem wotsStep1IdxLocal_lt {l : Nat} (hl : l < D_LAYERS) (d : WotsDigitsLocal l) :
    wotsStep1IdxLocal l d < htL l := by
  have hpos : 0 < htL l := by
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  unfold wotsStep1IdxLocal
  suffices ∀ (xs : List Nat) (acc : Nat), acc < htL l →
      xs.foldl (fun a ci => if h : ci < htL l then if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else a else a) acc < htL l by
    exact this _ 0 hpos
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    split_ifs <;> omega

def slotChainNodeLocal (s1 : Node) (oths : List Node) (i1 ci : Nat) : Node :=
  if ci = i1 then s1 else if ci < i1 then oths.getD ci 0 else oths.getD (ci - 1) 0

def wotsChainRedLocal (st : Nat) (ans : BitVec 256) : Node :=
  if st = 0 then step1NodeOf ans else chainNodeOf ans

def wotsChainMLocal (l tree leaf ci : Nat) : Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← HashSpec.query (wireWotsChain l tree leaf ci start nd)
      wotsChainMLocal l tree leaf ci (start + 1) steps (wotsChainRedLocal start ans)

def verifyWotsChainsGoLocal (l tree leaf : Nat) (d : WotsDigitsLocal l) (s1 : Node) (oths : List Node)
    (i1 : Nat) : Nat → Nat → List Node → OracleComp HashSpec (List Node)
  | 0, _, acc => pure acc.reverse
  | rem + 1, ci, acc => do
      let b := htBase l ci
      let v := if h : ci < htL l then (d ⟨ci, h⟩).val else 0
      let nd := slotChainNodeLocal s1 oths i1 ci
      let top ← wotsChainMLocal l tree leaf ci ((b - 1) - v) v nd
      verifyWotsChainsGoLocal l tree leaf d s1 oths i1 rem (ci + 1) (top :: acc)

def verifyLeafMLocal (l tree leaf : Nat) (d : WotsDigitsLocal l) (s1 : Node) (oths : List Node) :
    OracleComp HashSpec Node := do
  let i1 := wotsStep1IdxLocal l d
  let eps ← verifyWotsChainsGoLocal l tree leaf d s1 oths i1 (htL l) 0 []
  let ans ← HashSpec.query (wireWotsPk l tree leaf eps)
  pure (merkleNodeOf ans)

def verifyAuthGoLocal (l tree : Nat) (p : ParsedSig) :
    Nat → Nat → Nat → Node → OracleComp HashSpec (Sum (Node × Node) (BitVec 256))
  | 0, _, _, _ => pure (Sum.inr 0)
  | rem + 1, k, idx, cur => do
      let ab := htMerkleBaseLocal l
      let sib := if h : ab + k < MERKLE_SLOTS then p.merkle ⟨ab + k, h⟩ else 0
      if l < 3 ∧ rem = 0 then
        pure (Sum.inl (if idx % 2 = 0 then (cur, sib) else (sib, cur)))
      else do
        let (lt, rt) := if idx % 2 = 0 then (cur, sib) else (sib, cur)
        let ans ← HashSpec.query (wireHtNode l tree k (idx / 2) lt rt)
        if l = 3 ∧ rem = 0 then
          pure (Sum.inr ans)
        else
          verifyAuthGoLocal l tree p rem (k + 1) (idx / 2) (merkleNodeOf ans)

def htOthersOfLocal (p : ParsedSig) (l : Nat) : List Node :=
  let ob := htChainBaseLocal l
  (List.range (htL l - 1)).map fun i => if h : ob + i < CHAIN_SLOTS then p.chains ⟨ob + i, h⟩ else 0

def htVerTreeMLocal (l tree leaf : Nat) (d : WotsDigitsLocal l) (p : ParsedSig) :
    OracleComp HashSpec (Sum (Node × Node) (BitVec 256)) := do
  let s1 := if h : l < STEP1_SLOTS then p.step1 ⟨l, h⟩ else 0
  let oths := htOthersOfLocal p l
  let leafNd ← verifyLeafMLocal l tree leaf d s1 oths
  verifyAuthGoLocal l tree p (htHeight l) 0 leaf leafNd

private theorem chainComp_eq_wotsChainM (l tree leaf ci start steps : Nat) (nd : Node) :
    chainComp (TAG_WOTS_CH + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 start steps nd =
      wotsChainMLocal l tree leaf ci start steps nd := by
  induction steps generalizing start nd with
  | zero => rfl
  | succ steps ih =>
    simp only [chainComp, wotsChainMLocal]
    refine congr (congrArg Bind.bind (congrArg (fun q => liftM (OracleSpec.query q)) ?_)) (funext fun ans => ?_)
    · unfold wireWotsChain
      change mkQuery 1 _ _ = mkQuery 1 (by decide) _
      apply mkQuery_congr; intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Nat.add_assoc]
    have hred : (if start < 1 then step1NodeOf ans else chainNodeOf ans) = wotsChainRedLocal start ans := by
      unfold wotsChainRedLocal
      exact if_congr Nat.lt_one_iff rfl rfl
    rw [hred]
    exact ih (start + 1) _

/-! ### Machine State Predicates & Frame Invariance -/

def HtDigitsAt (s : MachineState) (l : Nat) (d : WotsDigitsLocal l) : Prop :=
  ∀ ci : Fin (htL l), s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) = BitVec.ofNat 8 (d ci).val

def HtCtrsAt (s : MachineState) (l : Nat) (d : WotsDigitsLocal l) : Prop :=
  s.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (wotsStep1IdxLocal l d)

def HtNarrAt (s : MachineState) (p : ParsedSig) : Prop :=
  (∀ k : Fin STEP1_SLOTS, NarrAt s k.val (p.step1 k)) ∧
  (∀ k : Fin CHAIN_SLOTS, NarrAt s (STEP1_SLOTS + k.val) (p.chains k)) ∧
  (∀ k : Fin MERKLE_SLOTS, NarrAt s (STEP1_SLOTS + CHAIN_SLOTS + k.val) (p.merkle k))

def HoutRawAt (s : MachineState) (ans : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
  s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
  s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
  s.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64

def HtSavedFrame (s0 s : MachineState) (sp : Word) : Prop :=
  s.getReg .x2 = sp + 0xffffffffffffffc0#64 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 0#64)  = s0.getReg .x1 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 8#64)  = s0.getReg .x19 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 16#64) = s0.getReg .x20 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 24#64) = s0.getReg .x21 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 32#64) = s0.getReg .x22 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 40#64) = s0.getReg .x23 ∧
  s.getMem ((sp + 0xffffffffffffffc0#64) + 48#64) = s0.getReg .x24

def EbufAt (s : MachineState) (eps : List Node) : Prop :=
  ∀ j < eps.length,
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j)) = nodeLo0 (eps.getD j 0) ∧
    s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8)) = nodeLo1 (eps.getD j 0)

def HbufCpAt (s : MachineState) (m : Nat) (eps : List Node) : Prop :=
  ∀ j < m,
    s.getMem (0x1010#64 + BitVec.ofNat 64 (8 * j)) =
      if j % 2 = 0 then nodeLo0 (eps.getD (j / 2) 0) else nodeLo1 (eps.getD (j / 2) 0)

private theorem narrAt_of_work {s t : MachineState} {idx : Nat} {nd : Node}
    (hidx : idx < 180) (hn : NarrAt s idx nd) (hm : MemEqOutside htWorkRanges s t) : NarrAt t idx nd := by
  have ha : ∀ off : Nat, off ≤ 16 →
      t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
    intro off hoff
    apply hm
    intro rng hrng
    have hto : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      simp only [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> omega
  exact ⟨by simpa only [BitVec.add_zero] using (ha 0 (by decide)).trans (by simpa only [BitVec.add_zero] using hn.1),
         (ha 8 (by decide)).trans hn.2.1,
         (ha 16 (by decide)).trans hn.2.2⟩

private theorem htDigits_of_work {s t : MachineState} {l : Nat} {d : WotsDigitsLocal l}
    (hl : l < D_LAYERS) (hd : HtDigitsAt s l d) (hm : MemEqOutside htWorkRanges s t) :
    HtDigitsAt t l d := by
  intro ci
  have hlt : ci.val < 24 := by
    have := ci.isLt
    have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases this with rfl | rfl | rfl | rfl <;> (unfold htL at *; simp only at *; omega)
  have hget : t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) := by
    apply hm.getByte (fun rng hrng => by
      simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> decide)
    intro rng hrng
    have hto : (ADDR_DIGITS + BitVec.ofNat 64 ci.val).toNat = 0x1300 + ci.val := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (ADDR_DIGITS : Word).toNat = 0x1300 from rfl, BitVec.toNat_ofNat]
      omega
    simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> omega
  exact hget.trans (hd ci)

private theorem htNarr_of_work {s t : MachineState} {p : ParsedSig}
    (hn : HtNarrAt s p) (hm : MemEqOutside htWorkRanges s t) : HtNarrAt t p :=
  ⟨fun k => narrAt_of_work (by have := k.isLt; unfold STEP1_SLOTS at *; omega) (hn.1 k) hm,
   fun k => narrAt_of_work (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) (hn.2.1 k) hm,
   fun k => narrAt_of_work (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) (hn.2.2 k) hm⟩

private theorem htSaved_of_work {s0 s t : MachineState} {sp : Word}
    (hsp : 0x10000 + 64 ≤ sp.toNat) (hsf : HtSavedFrame s0 s sp)
    (hx2 : t.getReg .x2 = s.getReg .x2) (hm : MemEqOutside htWorkRanges s t) :
    HtSavedFrame s0 t sp := by
  have hrd : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
      t.getMem ((sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off) =
      s.getMem ((sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off) := by
    intro off hoff _
    apply hm
    intro rng hrng
    have hto := spSub64_off_toNat hsp off (by omega)
    simp only [htWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> omega
  refine ⟨hx2.trans hsf.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hrd 0  (by decide) (by decide)).trans hsf.2.1
  · exact (hrd 8  (by decide) (by decide)).trans hsf.2.2.1
  · exact (hrd 16 (by decide) (by decide)).trans hsf.2.2.2.1
  · exact (hrd 24 (by decide) (by decide)).trans hsf.2.2.2.2.1
  · exact (hrd 32 (by decide) (by decide)).trans hsf.2.2.2.2.2.1
  · exact (hrd 40 (by decide) (by decide)).trans hsf.2.2.2.2.2.2.1
  · exact (hrd 48 (by decide) (by decide)).trans hsf.2.2.2.2.2.2.2

private theorem ebuf_of_bufCall {s t : MachineState} {eps : List Node}
    (he : EbufAt s eps) (hm : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t)
    (heps : eps.length ≤ 1024) :
    EbufAt t eps := by
  intro j hj
  have ha : ∀ off : Nat, off < 2 ^ 20 →
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 off) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 off) := by
    intro off hoff
    apply hm
    intro rng hrng
    have hto : (ADDR_EBUF + BitVec.ofNat 64 off).toNat = 0x1400 + off := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have h20 : (2 : Nat) ^ 20 = 1048576 := rfl
      rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega
  have hp20 : (2 : Nat) ^ 20 = 1048576 := rfl
  exact ⟨(ha (16 * j) (by omega)).trans (he j hj).1,
         (ha (16 * j + 8) (by omega)).trans (he j hj).2⟩

private theorem htNarr_chain_slot {s : MachineState} {p : ParsedSig} {l : Fin 4}
    (hn : HtNarrAt s p) (j : Nat) (hj : j < htL l.val - 1) :
    NarrAt s (NARR_HT_OTH_BASE l.val + j) ((htOthersOfLocal p l.val).getD j 0) := by
  have hob : NARR_HT_OTH_BASE l.val = STEP1_SLOTS + htChainBaseLocal l.val := by
    fin_cases l <;> decide
  have hcb : htChainBaseLocal l.val + j < CHAIN_SLOTS := by
    rcases l with ⟨lv, hlv⟩
    rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
      (unfold htChainBaseLocal htL STEP1_SLOTS CHAIN_SLOTS at *; simp only at *; omega)
  have hlen : (htOthersOfLocal p l.val).length = htL l.val - 1 := by
    simp [htOthersOfLocal]
  have hget : (htOthersOfLocal p l.val).getD j 0 = p.chains ⟨htChainBaseLocal l.val + j, hcb⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [htOthersOfLocal, hcb]
  rw [hob, hget]
  simpa only [Nat.add_assoc] using hn.2.1 ⟨htChainBaseLocal l.val + j, hcb⟩

private theorem htNarr_auth_slot {s : MachineState} {p : ParsedSig} {l : Fin 4}
    (hn : HtNarrAt s p) (k : Nat) (hk : k < htHeight l.val) :
    ∃ hms : htMerkleBaseLocal l.val + k < MERKLE_SLOTS,
      NarrAt s (NARR_HT_AUTH_BASE l.val + k) (p.merkle ⟨htMerkleBaseLocal l.val + k, hms⟩) := by
  have hab : NARR_HT_AUTH_BASE l.val = STEP1_SLOTS + CHAIN_SLOTS + htMerkleBaseLocal l.val := by
    fin_cases l <;> decide
  have hms : htMerkleBaseLocal l.val + k < MERKLE_SLOTS := by
    rcases l with ⟨lv, hlv⟩
    rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
      (unfold htMerkleBaseLocal htHeight STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; simp only at *; omega)
  refine ⟨hms, ?_⟩
  rw [hab]
  simpa only [Nat.add_assoc] using hn.2.2 ⟨htMerkleBaseLocal l.val + k, hms⟩

/-! ### Code Slicing, Single-Instruction Steppers, & Callee Wrappers -/

private theorem hv_top_codeAt : CodeAt verifyImage VR_PC_ht_ver_tree VR_CODE_ht_ver_tree :=
  codeAt_VR_ht_ver_tree

private theorem hv_len : VR_CODE_ht_ver_tree.length = 152 := by
  simp [VR_CODE_ht_ver_tree, verifyCode_length]

private theorem hv_code_sub {lo len : Nat} (hle : lo + len ≤ 152) :
    CodeAt verifyImage (BitVec.ofNat 64 (0x1cd4 + 4 * lo))
      ((VR_CODE_ht_ver_tree.drop lo).take len) := by
  have h := CodeAt.sub hv_top_codeAt lo len (by rwa [hv_len])
  have hpc : (VR_PC_ht_ver_tree : Word) + BitVec.ofNat 64 (4 * lo) = BitVec.ofNat 64 (0x1cd4 + 4 * lo) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (VR_PC_ht_ver_tree : Word).toNat = 0x1cd4 from rfl,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simpa [hpc] using h

private theorem hv_ecall_at {idx : Nat} (hle : idx + 1 ≤ 152)
    (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [0x00000073#32])
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx)) :
    fetch verifyImage s = some (.base .ECALL) := by
  have hsub := hv_code_sub hle
  rw [hw] at hsub
  rw [CodeAt.fetch_at hsub 0 0x00000073#32 rfl s (by simpa [BitVec.add_zero] using hpc), decode_ecall]

private theorem hv_lbu_at {idx : Nat} {w : BitVec 32} {rd rs1 : Reg} {off : BitVec 12}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps verifyImage s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hsub := hv_code_sub hle
  rw [hw] at hsub
  exact Steps.of_lbu (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd]) hv

private theorem hv_lhu_at {idx : Nat} {w : BitVec 32} {rd rs1 : Reg} {off : BitVec 12}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.LHU rd rs1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps verifyImage s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hsub := hv_code_sub hle
  rw [hw] at hsub
  exact Steps.of_lhu (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd]) hv

private theorem hv_jal_at {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx)) :
    Steps verifyImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hsub := hv_code_sub hle
  rw [hw] at hsub
  exact Steps.of_jal_ra (by rw [CodeAt.fetch_at hsub 0 w rfl s (by simpa [BitVec.add_zero] using hpc), hd])

private theorem hv_ret_pc_even (idx : Nat) :
    BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) &&& ~~~1#64 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero =>
    have h1 : (1#64 : Word).getLsbD 0 = true := rfl
    have h0 : (BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero,
        BitVec.toNat_ofNat, decide_eq_false_iff_not]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      omega
    rw [h1, h0]; rfl
  | succ k =>
    have hb : (1#64 : Word).getLsbD (k + 1) = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k + 1 ≠ 0)),
        Bool.and_false]
    simp only [hb, Bool.not_false, Bool.and_true, hi, decide_true]

private theorem call_readNarr {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (0x1cd4 + 4 * idx) + signExtend21 off = VR_PC_read_narr)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (slot : Nat) (hslot : slot < 180) (nd : Node) (hn : NarrAt s slot nd)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 slot) :
    ∃ t : MachineState,
      Steps verifyImage s 8 8 t ∧
      t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved (.x1 :: readNarrClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hj := hv_jal_at hle hw hd s hpc
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hupc : u.pc = VR_PC_read_narr := by change s.pc + signExtend21 off = VR_PC_read_narr; rw [hpc, htgt]
  have hcode : CodeAt verifyImage VR_PC_read_narr readNarrCode := by
    have : VR_CODE_read_narr = readNarrCode := rfl
    rw [← this]; exact codeAt_VR_read_narr
  obtain ⟨t, hst, htpc, h14, h15, h16, hregs, hmem⟩ :=
    readNarr_spec hcode u hupc slot hslot
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
  have hu1 : u.getReg .x1 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    simp only [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htpc' : t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    rw [htpc, hu1]; exact hv_ret_pc_even idx
  refine ⟨t, Steps.of_eq (hj.trans hst) (by decide) (by decide), htpc',
    h14.trans hn.1, h15.trans hn.2.1, h16.trans hn.2.2, ?_, hmem⟩
  intro r hr
  have hr1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
  have hrc : r ∉ readNarrClob := fun h => hr (by simp [h])
  exact (hregs r hrc).trans (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ hr1.symm])

private theorem call_runChain {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (0x1cd4 + 4 * idx) + signExtend21 off = VR_PC_run_chain)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (w0Base tree start steps : Nat) (hw0 : w0Base < 2 ^ 32) (hst : start + steps < 256)
    (x : Node)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 start)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 steps)
    (ha4 : s.getReg .x14 = nodeLo0 x)
    (ha5 : s.getReg .x15 = nodeLo1 x)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit x))
    (ha7 : s.getReg .x17 = 1#64) :
    SimRun verifyImage s (chainComp w0Base tree 1 start steps x) (13 + 28 * steps)
      (fun t y c =>
        t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) ∧
        t.getReg .x14 = nodeLo0 y ∧
        t.getReg .x15 = nodeLo1 y ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
        RegsPreserved (.x1 :: runChainClob) s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        c.steps ≤ 13 + 28 * steps ∧
        c.cycles ≤ 13 + (30 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  have hj := hv_jal_at hle hw hd s hpc
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hupc : u.pc = VR_PC_run_chain := by change s.pc + signExtend21 off = VR_PC_run_chain; rw [hpc, htgt]
  have hcode : CodeAt verifyImage VR_PC_run_chain runChainCode := by
    have : VR_CODE_run_chain = runChainCode := rfl
    rw [← this]; exact codeAt_VR_run_chain
  have hrc := runChain_spec hcode u hupc w0Base tree start steps 1 hw0 hst (by decide) x
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x12 _ (by decide), ha2])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x13 _ (by decide), ha3])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), ha4])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), ha5])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), ha6])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x17 _ (by decide), ha7])
  have hu1 : u.getReg .x1 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    simp only [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine (SimRun.steps_then hj hrc).conseq (by omega) ?_
  rintro t y c ⟨c', ⟨htpc, ht14, ht15, ht16, htregs, htmem, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
  have htpc' : t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    rw [htpc, hu1]; exact hv_ret_pc_even idx
  refine ⟨htpc', ht14, ht15, ht16, ?_, htmem,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, hblk']; omega,
    by simp only [ExecCost.add, hcal']; omega⟩
  intro r hr
  have hr1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
  have hrc' : r ∉ runChainClob := fun h => hr (by simp [h])
  exact (htregs r hrc').trans (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ hr1.symm])

private theorem call_houtRed_merkle {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (0x1cd4 + 4 * idx) + signExtend21 off = VR_PC_hout_red)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx)) (a : BitVec 256)
    (hm0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64)
    (ha0 : s.getReg .x10 = 120#64) (ha1 : s.getReg .x11 = 134#64) :
    ∃ t : MachineState,
      Steps verifyImage s 16 19 t ∧
      t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf a)) ∧
      RegsPreserved (.x1 :: houtRedClob) s t ∧
      (∀ addr, t.getMem addr = s.getMem addr) := by
  have hj := hv_jal_at hle hw hd s hpc
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hupc : u.pc = VR_PC_hout_red := by change s.pc + signExtend21 off = VR_PC_hout_red; rw [hpc, htgt]
  have hcode : CodeAt verifyImage VR_PC_hout_red houtRedCode := by
    have : VR_CODE_hout_red = houtRedCode := rfl
    rw [← this]; exact codeAt_VR_hout_red
  obtain ⟨t, hst, htpc, h14, h15, h16, hregs, hmem⟩ :=
    houtRed_merkle_spec hcode u hupc a hm0 hm8 hm16
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
  have hu1 : u.getReg .x1 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    simp only [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htpc' : t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    rw [htpc, hu1]; exact hv_ret_pc_even idx
  refine ⟨t, Steps.of_eq (hj.trans hst) (by decide) (by decide), htpc', h14, h15, h16, ?_, hmem⟩
  intro r hr
  have hr1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
  have hrc : r ∉ houtRedClob := fun h => hr (by simp [h])
  exact (hregs r hrc).trans (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ hr1.symm])

private theorem call_storeChild {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (0x1cd4 + 4 * idx) + signExtend21 off = VR_PC_store_child)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (cur sib : Node) (isRight : Bool)
    (ha0 : s.getReg .x10 = if isRight then 1#64 else 0#64)
    (hc0 : s.getReg .x14 = nodeLo0 cur) (hc1 : s.getReg .x15 = nodeLo1 cur)
    (hc2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hs0 : s.getReg .x28 = nodeLo0 sib) (hs1 : s.getReg .x29 = nodeLo1 sib)
    (hs2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit sib)) :
    ∃ t : MachineState,
      Steps verifyImage s 11 11 t ∧
      t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) ∧
      ChildAt t (if isRight then sib else cur) (if isRight then cur else sib) ∧
      RegsPreserved (.x1 :: storeChildClob) s t ∧
      MemEqOutside [(0x1380, 0x13C0)] s t := by
  have hj := hv_jal_at hle hw hd s hpc
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hupc : u.pc = VR_PC_store_child := by change s.pc + signExtend21 off = VR_PC_store_child; rw [hpc, htgt]
  have hcode : CodeAt verifyImage VR_PC_store_child storeChildCode := by
    have : VR_CODE_store_child = storeChildCode := rfl
    rw [← this]; exact codeAt_VR_store_child
  obtain ⟨t, hst, htpc, hch, hregs, hmem⟩ :=
    storeChild_spec hcode u hupc cur sib isRight
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), hc0])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), hc1])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), hc2])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x28 _ (by decide), hs0])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x29 _ (by decide), hs1])
      (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x30 _ (by decide), hs2])
  have hu1 : u.getReg .x1 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    simp only [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have htpc' : t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    rw [htpc, hu1]; exact hv_ret_pc_even idx
  refine ⟨t, Steps.of_eq (hj.trans hst) (by decide) (by decide), htpc', hch, ?_, hmem⟩
  intro r hr
  have hr1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
  have hrc : r ∉ storeChildClob := fun h => hr (by simp [h])
  exact (hregs r hrc).trans (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ hr1.symm])

private theorem call_hashPair {idx : Nat} {w : BitVec 32} {off : BitVec 21}
    (hle : idx + 1 ≤ 152) (hw : (VR_CODE_ht_ver_tree.drop idx).take 1 = [w])
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (0x1cd4 + 4 * idx) + signExtend21 off = VR_PC_hash_pair)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1cd4 + 4 * idx))
    (w0Base tree : Nat) (hw0 : w0Base < 2 ^ 40) (left right : Node)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 w0Base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (hl0 : s.getReg .x14 = nodeLo0 left) (hl1 : s.getReg .x15 = nodeLo1 left)
    (hl2 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left))
    (hr0 : s.getReg .x28 = nodeLo0 right) (hr1 : s.getReg .x29 = nodeLo1 right)
    (hr2 : s.getReg .x30 = BitVec.ofNat 64 (nodeHiBit right)) :
    SimRun verifyImage s (HashSpec.query (pairQuery w0Base tree left right)) 21
      (fun t ans c =>
        t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) ∧
        HoutRawAt t ans ∧
        RegsPreserved (.x1 :: hashPairClob) s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        c = ⟨21, 20 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hj := hv_jal_at hle hw hd s hpc
  set u := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have hupc : u.pc = VR_PC_hash_pair := by change s.pc + signExtend21 off = VR_PC_hash_pair; rw [hpc, htgt]
  have hcode : CodeAt verifyImage VR_PC_hash_pair hashPairCode := by
    have : VR_CODE_hash_pair = hashPairCode := rfl
    rw [← this]; exact codeAt_VR_hash_pair
  have hhp := hashPair_spec hcode u hupc w0Base tree hw0 left right
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x10 _ (by decide), ha0])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x11 _ (by decide), ha1])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x14 _ (by decide), hl0])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x15 _ (by decide), hl1])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x16 _ (by decide), hl2])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x28 _ (by decide), hr0])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x29 _ (by decide), hr1])
    (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 .x30 _ (by decide), hr2])
  have hu1 : u.getReg .x1 = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    simp only [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x1) (by decide), hpc]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine (SimRun.steps_then hj hhp).conseq (by omega) ?_
  rintro t ans c ⟨c', ⟨htpc, hm0, hm8, hm16, hm24, hregs, hmem, rfl⟩, _, rfl⟩ _
  have htpc' : t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (idx + 1)) := by
    rw [htpc, hu1]; exact hv_ret_pc_even idx
  refine ⟨htpc', ⟨hm0, hm8, hm16, hm24⟩, ?_, hmem, ?_⟩
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
    have hrc : r ∉ hashPairClob := fun h => hr (by simp [h])
    exact (hregs r hrc).trans (by rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x1 r _ hr1.symm])
  · simp only [ExecCost.add]; congr 1

/-! ### Instruction Words & Symbolic Blocks for `VR_CODE_ht_ver_tree` -/

private def htVerTreeWords : List (BitVec 32) :=
  [0xfc010113#32, 0x00113023#32, 0x01313423#32, 0x01413823#32, 0x01513c23#32, 0x03613023#32, 0x03713423#32, 0x03813823#32, 0x00619993#32, 0x010002b7#32, 0xf0028293#32, 0x005989b3#32, 0x02c9ca03#32, 0x02d9ca83#32, 0x02e9cb03#32, 0x0329db83#32, 0x000012b7#32, 0x34028293#32, 0x0202bc03#32, 0x00000c93#32, 0x00000d13#32, 0x094cfc63#32, 0x018c8e63#32, 0x018ce863#32, 0x019b8533#32, 0xfff50513#32, 0x0100006f#32, 0x019b8533#32, 0x0080006f#32, 0x00018513#32, 0xd8cff0ef#32, 0x000012b7#32, 0x30028293#32, 0x019282b3#32, 0x0002c683#32, 0x016cb2b3#32, 0x005a82b3#32, 0xfff28293#32, 0x40d28633#32, 0x00700513#32, 0x00819293#32, 0x00556533#32, 0x00c91293#32, 0x00556533#32, 0x018c9293#32, 0x00556533#32, 0x00048593#32, 0x00100893#32, 0xc38ff0ef#32, 0x004c9293#32, 0x00001337#32, 0x40030313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x019812b3#32, 0x005d6d33#32, 0x001c8c93#32, 0xf6dff06f#32, 0x000012b7#32, 0x00800313#32, 0x00819393#32, 0x00736333#32, 0x00c91393#32, 0x00736333#32, 0x018d1393#32, 0x00736333#32, 0x0062b023#32, 0x0092b423#32, 0x00001337#32, 0x40030313#32, 0x01028393#32, 0x004a1e13#32, 0x01c38eb3#32, 0x00033f03#32, 0x01e3b023#32, 0x00830313#32, 0x00838393#32, 0xffd3e8e3#32, 0x18028e93#32, 0x01d3f863#32, 0x0003b023#32, 0x00838393#32, 0xffd3ece3#32, 0x00028513#32, 0x18000593#32, 0x00001637#32, 0x20060613#32, 0x00000293#32, 0x00000073#32, 0x07800513#32, 0x08600593#32, 0xb4cff0ef#32, 0x0289da03#32, 0x0349da83#32, 0x00000b13#32, 0x00090b93#32, 0x00070c13#32, 0x00078c93#32, 0x00080d13#32, 0x016a8533#32, 0xc70ff0ef#32, 0xfffa0293#32, 0x025b1863#32, 0x00300313#32, 0x02618463#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x001bf513#32, 0xc7cff0ef#32, 0x0740006f#32, 0x001bf293#32, 0x02029063#32, 0x00070e13#32, 0x00078e93#32, 0x00080f13#32, 0x000c0713#32, 0x000c8793#32, 0x000d0813#32, 0x0100006f#32, 0x000c0e13#32, 0x000c8e93#32, 0x000d0f13#32, 0x001bdb93#32, 0x00900513#32, 0x00819293#32, 0x00556533#32, 0x00cb1293#32, 0x00556533#32, 0x010b9293#32, 0x00556533#32, 0x00048593#32, 0xb94ff0ef#32, 0x001b0b13#32, 0x014b7a63#32, 0x07800513#32, 0x08600593#32, 0xa88ff0ef#32, 0xf4dff06f#32, 0x00013083#32, 0x00813983#32, 0x01013a03#32, 0x01813a83#32, 0x02013b03#32, 0x02813b83#32, 0x03013c03#32, 0x04010113#32, 0x00008067#32]

set_option maxRecDepth 200000 in
private theorem VR_CODE_ht_ver_tree_eq : VR_CODE_ht_ver_tree = htVerTreeWords := by decide

private theorem hv_codeAt_w : CodeAt verifyImage VR_PC_ht_ver_tree htVerTreeWords := by
  rw [← VR_CODE_ht_ver_tree_eq]; exact hv_top_codeAt

set_option maxRecDepth 200000 in
private theorem hv_len_w : htVerTreeWords.length = 152 := rfl

private theorem hv_code_sub_w {lo len : Nat} (hle : lo + len ≤ 152) :
    CodeAt verifyImage (0x1cd4#64 + BitVec.ofNat 64 (4 * lo)) ((htVerTreeWords.drop lo).take len) := by
  have hlen : lo + len ≤ htVerTreeWords.length := by rw [hv_len_w]; exact hle
  have hpc : VR_PC_ht_ver_tree = 0x1cd4#64 := rfl
  rw [← hpc]
  exact CodeAt.sub hv_codeAt_w lo len hlen

private theorem hv_w12  : (VR_CODE_ht_ver_tree.drop 12).take 1  = [0x02c9ca03#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w13  : (VR_CODE_ht_ver_tree.drop 13).take 1  = [0x02d9ca83#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w14  : (VR_CODE_ht_ver_tree.drop 14).take 1  = [0x02e9cb03#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w15  : (VR_CODE_ht_ver_tree.drop 15).take 1  = [0x0329db83#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w30  : (VR_CODE_ht_ver_tree.drop 30).take 1  = [0xd8cff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w34  : (VR_CODE_ht_ver_tree.drop 34).take 1  = [0x0002c683#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w48  : (VR_CODE_ht_ver_tree.drop 48).take 1  = [0xc38ff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w89  : (VR_CODE_ht_ver_tree.drop 89).take 1  = [0x00000073#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w92  : (VR_CODE_ht_ver_tree.drop 92).take 1  = [0xb4cff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w93  : (VR_CODE_ht_ver_tree.drop 93).take 1  = [0x0289da03#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w94  : (VR_CODE_ht_ver_tree.drop 94).take 1  = [0x0349da83#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w101 : (VR_CODE_ht_ver_tree.drop 101).take 1 = [0xc70ff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w113 : (VR_CODE_ht_ver_tree.drop 113).take 1 = [0xc7cff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w136 : (VR_CODE_ht_ver_tree.drop 136).take 1 = [0xb94ff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w141 : (VR_CODE_ht_ver_tree.drop 141).take 1 = [0xa88ff0ef#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl
private theorem hv_w151 : (VR_CODE_ht_ver_tree.drop 151).take 1 = [0x00008067#32] := by rw [VR_CODE_ht_ver_tree_eq]; rfl

private theorem hv_dec12 : decodeInstruction 0x02c9ca03#32 = some (.base (.LBU .x20 .x19 44#12)) := rfl
private theorem hv_dec13 : decodeInstruction 0x02d9ca83#32 = some (.base (.LBU .x21 .x19 45#12)) := rfl
private theorem hv_dec14 : decodeInstruction 0x02e9cb03#32 = some (.base (.LBU .x22 .x19 46#12)) := rfl
private theorem hv_dec15 : decodeInstruction 0x0329db83#32 = some (.base (.LHU .x23 .x19 50#12)) := rfl
private theorem hv_dec34 : decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12))   := rfl
private theorem hv_dec93 : decodeInstruction 0x0289da03#32 = some (.base (.LHU .x20 .x19 40#12)) := rfl
private theorem hv_dec94 : decodeInstruction 0x0349da83#32 = some (.base (.LHU .x21 .x19 52#12)) := rfl

private theorem hv_dec30  : decodeInstruction 0xd8cff0ef#32 = some (.base (.JAL .x1 (-2676#21))) := rfl
private theorem hv_dec48  : decodeInstruction 0xc38ff0ef#32 = some (.base (.JAL .x1 (-3016#21))) := rfl
private theorem hv_dec92  : decodeInstruction 0xb4cff0ef#32 = some (.base (.JAL .x1 (-3252#21))) := rfl
private theorem hv_dec101 : decodeInstruction 0xc70ff0ef#32 = some (.base (.JAL .x1 (-2960#21))) := rfl
private theorem hv_dec113 : decodeInstruction 0xc7cff0ef#32 = some (.base (.JAL .x1 (-2948#21))) := rfl
private theorem hv_dec136 : decodeInstruction 0xb94ff0ef#32 = some (.base (.JAL .x1 (-3180#21))) := rfl
private theorem hv_dec141 : decodeInstruction 0xa88ff0ef#32 = some (.base (.JAL .x1 (-3448#21))) := rfl

private def hvBlkPro0       : List (BitVec 32) := (htVerTreeWords.drop 0).take 8
private def hvBlkPro1       : List (BitVec 32) := (htVerTreeWords.drop 8).take 4
private def hvBlkPro2       : List (BitVec 32) := (htVerTreeWords.drop 16).take 5
private def hvBlkChHdr      : List (BitVec 32) := (htVerTreeWords.drop 21).take 1
private def hvBlkChBeq      : List (BitVec 32) := (htVerTreeWords.drop 22).take 1
private def hvBlkChBlt      : List (BitVec 32) := (htVerTreeWords.drop 23).take 1
private def hvBlkChGt       : List (BitVec 32) := (htVerTreeWords.drop 24).take 3
private def hvBlkChLt       : List (BitVec 32) := (htVerTreeWords.drop 27).take 2
private def hvBlkChEq       : List (BitVec 32) := (htVerTreeWords.drop 29).take 1
private def hvBlkChDigPre   : List (BitVec 32) := (htVerTreeWords.drop 31).take 3
private def hvBlkChArg      : List (BitVec 32) := (htVerTreeWords.drop 35).take 13
private def hvBlkChPost     : List (BitVec 32) := (htVerTreeWords.drop 49).take 10
private def hvBlkPkPre      : List (BitVec 32) := (htVerTreeWords.drop 59).take 15
private def hvBlkCpStep     : List (BitVec 32) := (htVerTreeWords.drop 74).take 5
private def hvBlkZpChk      : List (BitVec 32) := (htVerTreeWords.drop 79).take 2
private def hvBlkZpStep     : List (BitVec 32) := (htVerTreeWords.drop 81).take 3
private def hvBlkPkHash     : List (BitVec 32) := (htVerTreeWords.drop 84).take 5
private def hvBlkRedPre     : List (BitVec 32) := (htVerTreeWords.drop 90).take 2
private def hvBlkAuthInit   : List (BitVec 32) := (htVerTreeWords.drop 95).take 2
private def hvBlkAuthSave   : List (BitVec 32) := (htVerTreeWords.drop 97).take 4
private def hvBlkAuthChk0   : List (BitVec 32) := (htVerTreeWords.drop 102).take 2
private def hvBlkAuthChk1   : List (BitVec 32) := (htVerTreeWords.drop 104).take 2
private def hvBlkAuthChild  : List (BitVec 32) := (htVerTreeWords.drop 106).take 7
private def hvBlkAuthDoneJ  : List (BitVec 32) := (htVerTreeWords.drop 114).take 1
private def hvBlkMergeBr    : List (BitVec 32) := (htVerTreeWords.drop 115).take 2
private def hvBlkMergeEven  : List (BitVec 32) := (htVerTreeWords.drop 117).take 7
private def hvBlkMergeOdd   : List (BitVec 32) := (htVerTreeWords.drop 124).take 3
private def hvBlkHashPre    : List (BitVec 32) := (htVerTreeWords.drop 127).take 9
private def hvBlkAuthEnd    : List (BitVec 32) := (htVerTreeWords.drop 137).take 2
private def hvBlkAuthRedPre : List (BitVec 32) := (htVerTreeWords.drop 139).take 2
private def hvBlkAuthJ      : List (BitVec 32) := (htVerTreeWords.drop 142).take 1
private def hvBlkEpi        : List (BitVec 32) := (htVerTreeWords.drop 143).take 8

set_option maxRecDepth 200000 in shrincs_block hvSymPro0       := symRun {} hvBlkPro0       0x1cd4#64 12
set_option maxRecDepth 200000 in shrincs_block hvSymPro1       := symRun {} hvBlkPro1       0x1cf4#64 6
set_option maxRecDepth 200000 in shrincs_block hvSymPro2       := symRun {} hvBlkPro2       0x1d14#64 8
set_option maxRecDepth 200000 in shrincs_block hvSymChHdr      := symRun {} hvBlkChHdr      0x1d28#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymChBeq      := symRun {} hvBlkChBeq      0x1d2c#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymChBlt      := symRun {} hvBlkChBlt      0x1d30#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymChGt       := symRun {} hvBlkChGt       0x1d34#64 5
set_option maxRecDepth 200000 in shrincs_block hvSymChLt       := symRun {} hvBlkChLt       0x1d40#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymChEq       := symRun {} hvBlkChEq       0x1d48#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymChDigPre   := symRun {} hvBlkChDigPre   0x1d50#64 5
set_option maxRecDepth 200000 in shrincs_block hvSymChArg      := symRun {} hvBlkChArg      0x1d60#64 16
set_option maxRecDepth 200000 in shrincs_block hvSymChPost     := symRun {} hvBlkChPost     0x1d98#64 13
set_option maxRecDepth 200000 in shrincs_block hvSymPkPre      := symRun {} hvBlkPkPre      0x1dc0#64 18
set_option maxRecDepth 200000 in shrincs_block hvSymCpStep     := symRun {} hvBlkCpStep     0x1dfc#64 8
set_option maxRecDepth 200000 in shrincs_block hvSymZpChk      := symRun {} hvBlkZpChk      0x1e10#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymZpStep     := symRun {} hvBlkZpStep     0x1e18#64 5
set_option maxRecDepth 200000 in shrincs_block hvSymPkHash     := symRun {} hvBlkPkHash     0x1e24#64 8
set_option maxRecDepth 200000 in shrincs_block hvSymRedPre     := symRun {} hvBlkRedPre     0x1e3c#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthInit   := symRun {} hvBlkAuthInit   0x1e50#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthSave   := symRun {} hvBlkAuthSave   0x1e58#64 6
set_option maxRecDepth 200000 in shrincs_block hvSymAuthChk0   := symRun {} hvBlkAuthChk0   0x1e6c#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthChk1   := symRun {} hvBlkAuthChk1   0x1e74#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthChild  := symRun {} hvBlkAuthChild  0x1e7c#64 10
set_option maxRecDepth 200000 in shrincs_block hvSymAuthDoneJ  := symRun {} hvBlkAuthDoneJ  0x1e9c#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymMergeBr    := symRun {} hvBlkMergeBr    0x1ea0#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymMergeEven  := symRun {} hvBlkMergeEven  0x1ea8#64 10
set_option maxRecDepth 200000 in shrincs_block hvSymMergeOdd   := symRun {} hvBlkMergeOdd   0x1ec4#64 5
set_option maxRecDepth 200000 in shrincs_block hvSymHashPre    := symRun {} hvBlkHashPre    0x1ed0#64 12
set_option maxRecDepth 200000 in shrincs_block hvSymAuthEnd    := symRun {} hvBlkAuthEnd    0x1ef8#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthRedPre := symRun {} hvBlkAuthRedPre 0x1f00#64 4
set_option maxRecDepth 200000 in shrincs_block hvSymAuthJ      := symRun {} hvBlkAuthJ      0x1f0c#64 3
set_option maxRecDepth 200000 in shrincs_block hvSymEpi        := symRun {} hvBlkEpi        0x1f10#64 10

private theorem hvPresPro0       : regFilePreserved [.x2] hvSymPro0.res.st.regs = true := rfl
private theorem hvPresPro1       : regFilePreserved [.x5, .x19] hvSymPro1.res.st.regs = true := rfl
private theorem hvPresPro2       : regFilePreserved [.x5, .x24, .x25, .x26] hvSymPro2.res.st.regs = true := rfl
private theorem hvPresChHdr      : regFilePreserved ([] : List Reg) hvSymChHdr.res.st.regs = true := rfl
private theorem hvPresChBeq      : regFilePreserved ([] : List Reg) hvSymChBeq.res.st.regs = true := rfl
private theorem hvPresChBlt      : regFilePreserved ([] : List Reg) hvSymChBlt.res.st.regs = true := rfl
private theorem hvPresChGt       : regFilePreserved [.x5, .x10] hvSymChGt.res.st.regs = true := rfl
private theorem hvPresChLt       : regFilePreserved [.x10] hvSymChLt.res.st.regs = true := rfl
private theorem hvPresChEq       : regFilePreserved [.x10] hvSymChEq.res.st.regs = true := rfl
private theorem hvPresChDigPre   : regFilePreserved [.x5, .x6] hvSymChDigPre.res.st.regs = true := rfl
private theorem hvPresChArg      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x17] hvSymChArg.res.st.regs = true := rfl
private theorem hvPresChPost     : regFilePreserved hvLeafClob hvSymChPost.res.st.regs = true := rfl
private theorem hvPresPkPre      : regFilePreserved hvLeafClob hvSymPkPre.res.st.regs = true := rfl
private theorem hvPresCpStep     : regFilePreserved hvCpClob hvSymCpStep.res.st.regs = true := rfl
private theorem hvPresZpChk      : regFilePreserved [.x29] hvSymZpChk.res.st.regs = true := rfl
private theorem hvPresZpStep     : regFilePreserved hvZpClob hvSymZpStep.res.st.regs = true := rfl
private theorem hvPresPkHash     : regFilePreserved hvLeafClob hvSymPkHash.res.st.regs = true := rfl
private theorem hvPresRedPre     : regFilePreserved hvLeafClob hvSymRedPre.res.st.regs = true := rfl
private theorem hvPresAuthInit   : regFilePreserved [.x22, .x23] hvSymAuthInit.res.st.regs = true := rfl
private theorem hvPresAuthSave   : regFilePreserved [.x5, .x6, .x10, .x24, .x25, .x26] hvSymAuthSave.res.st.regs = true := rfl
private theorem hvPresAuthChk0   : regFilePreserved [.x5] hvSymAuthChk0.res.st.regs = true := rfl
private theorem hvPresAuthChk1   : regFilePreserved [.x6] hvSymAuthChk1.res.st.regs = true := rfl
private theorem hvPresAuthChild  : regFilePreserved [.x10, .x14, .x15, .x16, .x28, .x29, .x30] hvSymAuthChild.res.st.regs = true := rfl
private theorem hvPresAuthDoneJ  : regFilePreserved ([] : List Reg) hvSymAuthDoneJ.res.st.regs = true := rfl
private theorem hvPresMergeBr    : regFilePreserved [.x5] hvSymMergeBr.res.st.regs = true := rfl
private theorem hvPresMergeEven  : regFilePreserved [.x14, .x15, .x16, .x28, .x29, .x30] hvSymMergeEven.res.st.regs = true := rfl
private theorem hvPresMergeOdd   : regFilePreserved [.x28, .x29, .x30] hvSymMergeOdd.res.st.regs = true := rfl
private theorem hvPresHashPre    : regFilePreserved [.x5, .x10, .x11, .x23] hvSymHashPre.res.st.regs = true := rfl
private theorem hvPresAuthEnd    : regFilePreserved [.x22] hvSymAuthEnd.res.st.regs = true := rfl
private theorem hvPresAuthRedPre : regFilePreserved [.x10, .x11] hvSymAuthRedPre.res.st.regs = true := rfl
private theorem hvPresAuthJ      : regFilePreserved ([] : List Reg) hvSymAuthJ.res.st.regs = true := rfl
private theorem hvPresEpi        : regFilePreserved [.x1, .x2, .x19, .x20, .x21, .x22, .x23, .x24] hvSymEpi.res.st.regs = true := rfl

private theorem hvMemPro1       : hvSymPro1.res.st.mem = [] := rfl
private theorem hvMemPro2       : hvSymPro2.res.st.mem = [] := rfl
private theorem hvMemChHdr      : hvSymChHdr.res.st.mem = [] := rfl
private theorem hvMemChBeq      : hvSymChBeq.res.st.mem = [] := rfl
private theorem hvMemChBlt      : hvSymChBlt.res.st.mem = [] := rfl
private theorem hvMemChGt       : hvSymChGt.res.st.mem = [] := rfl
private theorem hvMemChLt       : hvSymChLt.res.st.mem = [] := rfl
private theorem hvMemChEq       : hvSymChEq.res.st.mem = [] := rfl
private theorem hvMemChDigPre   : hvSymChDigPre.res.st.mem = [] := rfl
private theorem hvMemChArg      : hvSymChArg.res.st.mem = [] := rfl
private theorem hvMemZpChk      : hvSymZpChk.res.st.mem = [] := rfl
private theorem hvMemPkHash     : hvSymPkHash.res.st.mem = [] := rfl
private theorem hvMemRedPre     : hvSymRedPre.res.st.mem = [] := rfl
private theorem hvMemAuthInit   : hvSymAuthInit.res.st.mem = [] := rfl
private theorem hvMemAuthSave   : hvSymAuthSave.res.st.mem = [] := rfl
private theorem hvMemAuthChk0   : hvSymAuthChk0.res.st.mem = [] := rfl
private theorem hvMemAuthChk1   : hvSymAuthChk1.res.st.mem = [] := rfl
private theorem hvMemAuthChild  : hvSymAuthChild.res.st.mem = [] := rfl
private theorem hvMemAuthDoneJ  : hvSymAuthDoneJ.res.st.mem = [] := rfl
private theorem hvMemMergeBr    : hvSymMergeBr.res.st.mem = [] := rfl
private theorem hvMemMergeEven  : hvSymMergeEven.res.st.mem = [] := rfl
private theorem hvMemMergeOdd   : hvSymMergeOdd.res.st.mem = [] := rfl
private theorem hvMemHashPre    : hvSymHashPre.res.st.mem = [] := rfl
private theorem hvMemAuthEnd    : hvSymAuthEnd.res.st.mem = [] := rfl
private theorem hvMemAuthRedPre : hvSymAuthRedPre.res.st.mem = [] := rfl
private theorem hvMemAuthJ      : hvSymAuthJ.res.st.mem = [] := rfl
private theorem hvMemEpi        : hvSymEpi.res.st.mem = [] := rfl

/-! ============================================================================
    3. Prologue `[0..21)` (`0x1cd4 .. 0x1d28`)
    ============================================================================ -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem hvPrologue_steps (l : Fin 4) (d : WotsDigitsLocal l.val) (sp : Word)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = VR_PC_ht_ver_tree)
    (hxs2 : s.getReg .x2 = sp) (hxs3 : s.getReg .x3 = BitVec.ofNat 64 l.val)
    (hro : RoDataAt s) (hctrs : HtCtrsAt s l.val d) :
    ∃ t : MachineState,
      Steps verifyImage s 21 21 t ∧
      t.pc = 0x1d28#64 ∧
      t.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) ∧
      t.getReg .x20 = BitVec.ofNat 64 (htL l.val) ∧
      t.getReg .x21 = BitVec.ofNat 64 (htWLo l.val) ∧
      t.getReg .x22 = BitVec.ofNat 64 (htLHi l.val) ∧
      t.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) ∧
      t.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d) ∧
      t.getReg .x25 = 0#64 ∧
      t.getReg .x26 = 0#64 ∧
      HtSavedFrame s t sp ∧
      RegsPreserved [.x2, .x5, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26] s t ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s t := by
  have hsp_c_val : ∀ c : Word, 18446744073709551552 ≤ c.toNat → c.toNat ≤ 18446744073709551600 →
      c.toNat % 8 = 0 → accessValid (sp + c) 8 = true := by
    intro c hc1 hc2 hc3
    have hsum : (sp + c).toNat = sp.toNat + c.toNat - 18446744073709551616 := by
      have hsp1 := hsp.1; have hlt := sp.isLt; have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, h64,
        Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ sp.toNat + c.toNat),
        Nat.mod_eq_of_lt (by omega : sp.toNat + c.toNat - 18446744073709551616 < 18446744073709551616)]
    apply accessValid_of_nat _ 8
    · have hsp1 := hsp.1; have hsp2 := hsp.2.1
      rw [hsum]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · have hsp1 := hsp.1; have hsp3 := hsp.2.2
      rw [hsum]; omega
  have hobl0 : hvSymPro0.res.obligs s := by
    simp only [Result.obligs, hvSymPro0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hxs2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hsp_c_val _ (by decide) (by decide) (by decide)
  have hst0 := symRun_sound hvSymPro0 (hv_code_sub_w (lo := 0) (len := 8) (by decide)) s hpc hobl0
  set u1 := hvSymPro0.res.st.toState s (hvSymPro0.res.pc.eval s) with hu1
  have hu1pc : u1.pc = 0x1cf4#64 := by simp only [hu1, SymState.toState_pc, hvSymPro0.res, E.eval]
  have hreg0 : RegsPreserved [.x2] s u1 := SymState.regsPreserved hvPresPro0 s _
  have hu1_2 : u1.getReg .x2 = sp + 0xffffffffffffffc0#64 := by
    simp only [hu1, SymState.toState_getReg, hvSymPro0.res, RegFile.get, E.eval, BinOp.eval, hxs2]
  have hneq : ∀ off₁ off₂ : Nat, off₁ ≤ 48 → off₂ ≤ 48 → off₁ ≠ off₂ →
      (sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off₁ ≠
      (sp + 0xffffffffffffffc0#64) + BitVec.ofNat 64 off₂ := by
    intro o1 o2 ho1 ho2 hne heq
    have := congrArg BitVec.toNat heq
    rw [spSub64_off_toNat hsp.1 o1 (by omega), spSub64_off_toNat hsp.1 o2 (by omega)] at this
    omega
  have hsf1 : HtSavedFrame s u1 sp := by
    have hne : ∀ (a b : Word), (a == b) = false → sp + a ≠ sp + b := fun a b h heq => by
      have h1 : a = b := (word_add_eq_iff sp a b).mp heq
      subst h1; simp at h
    have hstep : ∀ (off : Word), u1.getMem (sp + off) =
        if sp + off = sp + 0xfffffffffffffff0#64 then s.getReg .x24
        else if sp + off = sp + 0xffffffffffffffe8#64 then s.getReg .x23
        else if sp + off = sp + 0xffffffffffffffe0#64 then s.getReg .x22
        else if sp + off = sp + 0xffffffffffffffd8#64 then s.getReg .x21
        else if sp + off = sp + 0xffffffffffffffd0#64 then s.getReg .x20
        else if sp + off = sp + 0xffffffffffffffc8#64 then s.getReg .x19
        else if sp + off = sp + 0xffffffffffffffc0#64 then s.getReg .x1
        else s.getMem (sp + off) := fun off => by
      rw [hu1, SymState.toState_getMem]
      simp only [hvSymPro0.res, memEval, Addr.eval, E.eval, hxs2]
    refine ⟨hu1_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [BitVec.add_zero, hstep]; repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 8#64 : Word) = 0xffffffffffffffc8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 16#64 : Word) = 0xffffffffffffffd0#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 24#64 : Word) = 0xffffffffffffffd8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 32#64 : Word) = 0xffffffffffffffe0#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 40#64 : Word) = 0xffffffffffffffe8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 48#64 : Word) = 0xfffffffffffffff0#64 from rfl, hstep]
      rw [if_pos rfl]
  have hmem0 : MemEqOutside [(sp.toNat - 64, sp.toNat)] s u1 := by
    intro a ha
    have hna : ∀ c : Nat, 18446744073709551552 ≤ c → c ≤ 18446744073709551600 →
        a ≠ sp + BitVec.ofNat 64 c := by
      intro c hc1 hc2 heq
      have hto := congrArg BitVec.toNat heq
      have hsp1 := hsp.1
      have hlt := sp.isLt
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64,
        Nat.mod_eq_of_lt (by omega : c < 18446744073709551616),
        Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ sp.toNat + c),
        Nat.mod_eq_of_lt (by omega : sp.toNat + c - 18446744073709551616 < 18446744073709551616)] at hto
      have := ha (sp.toNat - 64, sp.toNat) (by simp)
      omega
    simp only [hu1, SymState.toState_getMem, hvSymPro0.res, memEval, Addr.eval, E.eval, hxs2]
    rw [if_neg (hna 18446744073709551600 (by decide) (by decide)),
        if_neg (hna 18446744073709551592 (by decide) (by decide)),
        if_neg (hna 18446744073709551584 (by decide) (by decide)),
        if_neg (hna 18446744073709551576 (by decide) (by decide)),
        if_neg (hna 18446744073709551568 (by decide) (by decide)),
        if_neg (hna 18446744073709551560 (by decide) (by decide)),
        if_neg (hna 18446744073709551552 (by decide) (by decide))]
  have hro1 : RoDataAt u1 :=
    hro.of_memEqOutside hmem0 (fun rng hrng => by simp at hrng; subst hrng; exact hsp.2.1)
  have hctrs1 : HtCtrsAt u1 l.val d :=
    (hmem0 (ADDR_CTRS + 32#64) (fun rng hrng => by
      simp at hrng; subst hrng
      have : (ADDR_CTRS + 32#64).toNat = 0x1360 := rfl; omega)).trans hctrs
  -- [8..12)
  have hst1 := symRun_sound hvSymPro1 (hv_code_sub_w (lo := 8) (len := 4) (by decide)) u1 hu1pc trivial
  set u2 := hvSymPro1.res.st.toState u1 (hvSymPro1.res.pc.eval u1) with hu2
  have hu2pc : u2.pc = 0x1d04#64 := by simp only [hu2, SymState.toState_pc, hvSymPro1.res, E.eval]
  have hreg1 : RegsPreserved [.x5, .x19] u1 u2 := SymState.regsPreserved hvPresPro1 u1 _
  have hmem1 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil hvMemPro1 u1 _
  have hu2_19 : u2.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := by
    have hu1_3 : u1.getReg .x3 = BitVec.ofNat 64 l.val := (hreg0 .x3 (by decide)).trans hxs3
    simp only [hu2, SymState.toState_getReg, hvSymPro1.res, RegFile.get, E.eval, BinOp.eval, hu1_3]
    fin_cases l <;> rfl
  have hro2 : RoDataAt u2 := roData_of_memEq hro1 hmem1
  have hpar := ro_htTreeParams l
  -- 12: LBU x20, 44(x19)
  have h12 := hv_lbu_at (idx := 12) (by decide) hv_w12 hv_dec12 u2 hu2pc (by
    apply accessValid_of_nat _ 1 _ (by omega)
    rw [hu2_19, show signExtend12 44#12 = BitVec.ofNat 64 44 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 44 (by have := l.isLt; unfold RODATA_LEN; omega),
      roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
    have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega)
  set u3 := (u2.setReg .x20 ((u2.getByte (u2.getReg .x19 + signExtend12 44#12)).zeroExtend 64)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = 0x1d08#64 := by change u2.pc + 4#64 = 0x1d08#64; rw [hu2pc]; rfl
  have hu3_19 : u3.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x20 .x19 _ (by decide), hu2_19]
  have hu3_20 : u3.getReg .x20 = BitVec.ofNat 64 (htL l.val) := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x20) (by decide), hu2_19,
      show signExtend12 44#12 = BitVec.ofNat 64 44 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 44 (by have := l.isLt; unfold RODATA_LEN; omega),
      hro2 (400 + 64 * l.val + 44) (by have := l.isLt; unfold RODATA_LEN; omega)]
    exact hpar.1
  -- 13: LBU x21, 45(x19)
  have h13 := hv_lbu_at (idx := 13) (by decide) hv_w13 hv_dec13 u3 hu3pc (by
    apply accessValid_of_nat _ 1 _ (by omega)
    rw [hu3_19, show signExtend12 45#12 = BitVec.ofNat 64 45 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 45 (by have := l.isLt; unfold RODATA_LEN; omega),
      roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
    have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega)
  set u4 := (u3.setReg .x21 ((u3.getByte (u3.getReg .x19 + signExtend12 45#12)).zeroExtend 64)).setPC (u3.pc + 4#64) with hu4
  have hu4pc : u4.pc = 0x1d0c#64 := by change u3.pc + 4#64 = 0x1d0c#64; rw [hu3pc]; rfl
  have hu4_19 : u4.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x21 .x19 _ (by decide), hu3_19]
  have hu4_20 : u4.getReg .x20 = BitVec.ofNat 64 (htL l.val) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x21 .x20 _ (by decide), hu3_20]
  have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (htWLo l.val) := by
    have hro3 : RoDataAt u3 := roData_of_memEq hro2 (fun a => by simp [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg])
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x21) (by decide), hu3_19,
      show signExtend12 45#12 = BitVec.ofNat 64 45 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 45 (by have := l.isLt; unfold RODATA_LEN; omega),
      hro3 (400 + 64 * l.val + 45) (by have := l.isLt; unfold RODATA_LEN; omega)]
    exact hpar.2.1
  -- 14: LBU x22, 46(x19)
  have h14 := hv_lbu_at (idx := 14) (by decide) hv_w14 hv_dec14 u4 hu4pc (by
    apply accessValid_of_nat _ 1 _ (by omega)
    rw [hu4_19, show signExtend12 46#12 = BitVec.ofNat 64 46 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 46 (by have := l.isLt; unfold RODATA_LEN; omega),
      roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
    have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega)
  set u5 := (u4.setReg .x22 ((u4.getByte (u4.getReg .x19 + signExtend12 46#12)).zeroExtend 64)).setPC (u4.pc + 4#64) with hu5
  have hu5pc : u5.pc = 0x1d10#64 := by change u4.pc + 4#64 = 0x1d10#64; rw [hu4pc]; rfl
  have hu5_19 : u5.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x22 .x19 _ (by decide), hu4_19]
  have hu5_20 : u5.getReg .x20 = BitVec.ofNat 64 (htL l.val) := by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x22 .x20 _ (by decide), hu4_20]
  have hu5_21 : u5.getReg .x21 = BitVec.ofNat 64 (htWLo l.val) := by
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x22 .x21 _ (by decide), hu4_21]
  have hu5_22 : u5.getReg .x22 = BitVec.ofNat 64 (htLHi l.val) := by
    have hro4 : RoDataAt u4 := roData_of_memEq hro2 (fun a => by
      simp [hu4, hu3, MachineState.getMem_setPC, MachineState.getMem_setReg])
    rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x22) (by decide), hu4_19,
      show signExtend12 46#12 = BitVec.ofNat 64 46 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 46 (by have := l.isLt; unfold RODATA_LEN; omega),
      hro4 (400 + 64 * l.val + 46) (by have := l.isLt; unfold RODATA_LEN; omega)]
    exact hpar.2.2.1
  -- 15: LHU x23, 50(x19)
  have h15 := hv_lhu_at (idx := 15) (by decide) hv_w15 hv_dec15 u5 hu5pc (by
    apply accessValid_of_nat _ 2
    · rw [hu5_19, show signExtend12 50#12 = BitVec.ofNat 64 50 from rfl,
        roAddr_add_eq (400 + 64 * l.val) 50 (by have := l.isLt; unfold RODATA_LEN; omega),
        roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
      have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega
    · rw [hu5_19, show signExtend12 50#12 = BitVec.ofNat 64 50 from rfl,
        roAddr_add_eq (400 + 64 * l.val) 50 (by have := l.isLt; unfold RODATA_LEN; omega),
        roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
      unfold RODATA_LO; omega)
  set u6 := (u5.setReg .x23 ((u5.getHalfword (u5.getReg .x19 + signExtend12 50#12)).zeroExtend 64)).setPC (u5.pc + 4#64) with hu6
  have hu6pc : u6.pc = 0x1d14#64 := by change u5.pc + 4#64 = 0x1d14#64; rw [hu5pc]; rfl
  have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) := by
    have hro5 : RoDataAt u5 := roData_of_memEq hro2 (fun a => by
      simp [hu5, hu4, hu3, MachineState.getMem_setPC, MachineState.getMem_setReg])
    rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x23) (by decide), hu5_19,
      show signExtend12 50#12 = BitVec.ofNat 64 50 from rfl,
      roAddr_add_eq (400 + 64 * l.val) 50 (by have := l.isLt; unfold RODATA_LEN; omega),
      roData_getHalfword hro5 (400 + 64 * l.val + 50) (by omega) (by have := l.isLt; unfold RODATA_LEN; omega)]
    exact hpar.2.2.2.2.1
  -- [16..21)
  have hobl2 : hvSymPro2.res.obligs u6 := by
    simp only [Result.obligs, hvSymPro2.res, Oblig.all]
  have hst2 := symRun_sound hvSymPro2 (hv_code_sub_w (lo := 16) (len := 5) (by decide)) u6 hu6pc hobl2
  set u7 := hvSymPro2.res.st.toState u6 (hvSymPro2.res.pc.eval u6) with hu7
  have hu7pc : u7.pc = 0x1d28#64 := by simp only [hu7, SymState.toState_pc, hvSymPro2.res, E.eval]
  have hreg2 : RegsPreserved [.x5, .x24, .x25, .x26] u6 u7 := SymState.regsPreserved hvPresPro2 u6 _
  have hmem2 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil hvMemPro2 u6 _
  have hmem_1_7 : ∀ a, u7.getMem a = u1.getMem a := fun a => by
    rw [hmem2 a]; simp only [hu6, hu5, hu4, hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]
    exact hmem1 a
  have htot : Steps verifyImage s 21 21 u7 :=
    Steps.of_eq ((((((hst0.trans hst1).trans h12).trans h13).trans h14).trans h15).trans hst2)
      (by simp only [hvSymPro0.res, hvSymPro1.res, hvSymPro2.res])
      (by simp only [hvSymPro0.res, hvSymPro1.res, hvSymPro2.res])
  have hpres_all : RegsPreserved [.x2, .x5, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26] s u7 := by
    intro r hr
    rw [hreg2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp))]
    have hr20 : r ≠ .x20 := fun h => hr (h ▸ by simp)
    have hr21 : r ≠ .x21 := fun h => hr (h ▸ by simp)
    have hr22 : r ≠ .x22 := fun h => hr (h ▸ by simp)
    have hr23 : r ≠ .x23 := fun h => hr (h ▸ by simp)
    simp only [hu6, hu5, hu4, hu3, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hr23.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hr22.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hr21.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hr20.symm]
    exact (hreg1 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp))).trans
      (hreg0 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; subst h; simp)))
  refine ⟨u7, htot, hu7pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpres_all, ?_⟩
  · rw [hreg2 .x19 (by decide), hu6, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ .x23 .x19 _ (by decide), hu5_19]
  · rw [hreg2 .x20 (by decide), hu6, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ .x23 .x20 _ (by decide), hu5_20]
  · rw [hreg2 .x21 (by decide), hu6, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ .x23 .x21 _ (by decide), hu5_21]
  · rw [hreg2 .x22 (by decide), hu6, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ .x23 .x22 _ (by decide), hu5_22]
  · rw [hreg2 .x23 (by decide)]; exact hu6_23
  · simp only [hu7, SymState.toState_getReg, hvSymPro2.res, RegFile.get, E.eval]
    have hctrs6 : u6.getMem (0x1000#64 + 832#64 + 32#64) = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d) := by
      have ha_eq : (0x1000#64 + 832#64 + 32#64 : Word) = ADDR_CTRS + 32#64 := rfl
      rw [ha_eq]
      simp only [hu6, hu5, hu4, hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]
      exact (hmem1 _).trans hctrs1
    exact hctrs6
  · simp only [hu7, SymState.toState_getReg, hvSymPro2.res, RegFile.get, E.eval]
  · simp only [hu7, SymState.toState_getReg, hvSymPro2.res, RegFile.get, E.eval]
  · have hu7_2 : u7.getReg .x2 = sp + 0xffffffffffffffc0#64 := by
      rw [hreg2 .x2 (by decide)]
      simp only [hu6, hu5, hu4, hu3, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ .x23 .x2 _ (by decide),
        MachineState.getReg_setReg_ne _ .x22 .x2 _ (by decide),
        MachineState.getReg_setReg_ne _ .x21 .x2 _ (by decide),
        MachineState.getReg_setReg_ne _ .x20 .x2 _ (by decide)]
      exact (hreg1 .x2 (by decide)).trans hsf1.1
    refine ⟨hu7_2,
      (hmem_1_7 _).trans hsf1.2.1, (hmem_1_7 _).trans hsf1.2.2.1,
      (hmem_1_7 _).trans hsf1.2.2.2.1, (hmem_1_7 _).trans hsf1.2.2.2.2.1,
      (hmem_1_7 _).trans hsf1.2.2.2.2.2.1, (hmem_1_7 _).trans hsf1.2.2.2.2.2.2.1,
      (hmem_1_7 _).trans hsf1.2.2.2.2.2.2.2⟩
  · intro a ha; rw [hmem_1_7 a]; exact hmem0 a ha

/-! ============================================================================
    4. WOTS+C Chain Loop & `6`-Block `H_wots_pk` (`htVerLeaf_spec`)
    ============================================================================ -/

private theorem hvChainIter_spec (l : Fin 4) (tree leaf ci : Nat)
    (d : WotsDigitsLocal l.val) (s1 : Node) (oths : List Node)
    (hleaf : leaf < 2 ^ 12) (hci : ci < htL l.val) (acc : List Node) (hlen : acc.length = ci)
    (u : MachineState) (hpc : u.pc = 0x1d28#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l.val)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 tree)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 leaf)
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 (htL l.val))
    (hx21 : u.getReg .x21 = BitVec.ofNat 64 (htWLo l.val))
    (hx22 : u.getReg .x22 = BitVec.ofNat 64 (htLHi l.val))
    (hx23 : u.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val))
    (hx24 : u.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d))
    (hx25 : u.getReg .x25 = BitVec.ofNat 64 ci)
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (nodesHiMask acc.reverse))
    (hdig : HtDigitsAt u l.val d) (heb : EbufAt u acc.reverse)
    (hs1n : NarrAt u l.val s1)
    (hoth : ∀ j < htL l.val - 1, NarrAt u (NARR_HT_OTH_BASE l.val + j) (oths.getD j 0)) :
    let b := htBase l.val ci
    let v := (d ⟨ci, hci⟩).val
    let nd := slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci
    SimRun verifyImage u (wotsChainMLocal l.val tree leaf ci ((b - 1) - v) v nd) (56 + 28 * v)
      (fun t top c =>
        t.pc = 0x1d28#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x26 = BitVec.ofNat 64 (nodesHiMask (top :: acc).reverse) ∧
        EbufAt t (top :: acc).reverse ∧
        RegsPreserved hvLeafClob u t ∧
        MemEqOutside htWorkRanges u t ∧
        c.steps ≤ 56 + 28 * v ∧
        c.cycles ≤ 60 + (30 + ORACLE_QUERY_RISCV_CYCLES) * v ∧
        c.blocks = v ∧
        c.calls = v) := by
  have hhtL : htL l.val ≤ 23 := by fin_cases l <;> decide
  have hi1_lt : wotsStep1IdxLocal l.val d < htL l.val := wotsStep1IdxLocal_lt l.isLt d
  -- Step 21: bgeu x25, x20 -> 0x1dc0 (not taken since ci < htL l)
  have hst21 := symRun_sound hvSymChHdr (hv_code_sub_w (lo := 21) (len := 1) (by decide)) u hpc trivial
  set u1 := hvSymChHdr.res.st.toState u (hvSymChHdr.res.pc.eval u) with hu1
  have hu1_25 : u1.getReg .x25 = BitVec.ofNat 64 ci := by rw [SymState.regsPreserved hvPresChHdr u _ .x25 (by simp)]; exact hx25
  have hu1_24 : u1.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d) := by rw [SymState.regsPreserved hvPresChHdr u _ .x24 (by simp)]; exact hx24
  have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) := by rw [SymState.regsPreserved hvPresChHdr u _ .x23 (by simp)]; exact hx23
  have hu1_3  : u1.getReg .x3  = BitVec.ofNat 64 l.val := by rw [SymState.regsPreserved hvPresChHdr u _ .x3 (by simp)]; exact hx3
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hvMemChHdr u _
  have hu1pc : u1.pc = 0x1d2c#64 := by
    have hult : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htL l.val)) = true := by
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
      exact hci
    simp only [hu1, SymState.toState_pc, hvSymChHdr.res, E.eval, CmpOp.eval, hx25, hx20, hult]
    rfl
  -- Dispatch [22..30) -> 0x1d4c
  have hdispatch :
      ∃ (u2 : MachineState) (st_d cyc_d slot : Nat),
        Steps verifyImage u1 st_d cyc_d u2 ∧
        st_d ≤ 6 ∧ cyc_d ≤ 8 ∧
        u2.pc = 0x1d4c#64 ∧
        slot < 180 ∧
        NarrAt u2 slot (slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci) ∧
        u2.getReg .x10 = BitVec.ofNat 64 slot ∧
        RegsPreserved [.x5, .x10] u1 u2 ∧
        (∀ a, u2.getMem a = u1.getMem a) := by
    have hst22 := symRun_sound hvSymChBeq (hv_code_sub_w (lo := 22) (len := 1) (by decide)) u1 hu1pc trivial
    set v2 := hvSymChBeq.res.st.toState u1 (hvSymChBeq.res.pc.eval u1) with hv2
    have hreg22 : RegsPreserved ([] : List Reg) u1 v2 := SymState.regsPreserved hvPresChBeq u1 _
    have hmem22 : ∀ a, v2.getMem a = u1.getMem a := SymState.memEq_of_nil hvMemChBeq u1 _
    by_cases heq : ci = wotsStep1IdxLocal l.val d
    · have hv2pc : v2.pc = 0x1d48#64 := by
        simp only [hv2, SymState.toState_pc, hvSymChBeq.res, E.eval, CmpOp.eval, hu1_25, hu1_24, heq,
          beq_self_eq_true, ↓reduceIte]
      have hst29 := symRun_sound hvSymChEq (hv_code_sub_w (lo := 29) (len := 1) (by decide)) v2 hv2pc trivial
      set v3 := hvSymChEq.res.st.toState v2 (hvSymChEq.res.pc.eval v2) with hv3
      have hv3pc : v3.pc = 0x1d4c#64 := by simp only [hv3, SymState.toState_pc, hvSymChEq.res, E.eval]
      have hreg29 : RegsPreserved [.x10] v2 v3 := SymState.regsPreserved hvPresChEq v2 _
      have hmem29 : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil hvMemChEq v2 _
      have hv3_10 : v3.getReg .x10 = BitVec.ofNat 64 l.val := by
        simp only [hv3, SymState.toState_getReg, hvSymChEq.res, RegFile.get, E.eval]
        rw [hreg22 .x3 (by simp), hu1_3]
      have hna3 : NarrAt v3 l.val (slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci) := by
        simp only [slotChainNodeLocal, heq, ↓reduceIte]
        exact ⟨(hmem29 _).trans ((hmem22 _).trans ((hmem1 _).trans hs1n.1)),
               (hmem29 _).trans ((hmem22 _).trans ((hmem1 _).trans hs1n.2.1)),
               (hmem29 _).trans ((hmem22 _).trans ((hmem1 _).trans hs1n.2.2))⟩
      refine ⟨v3, _, _, l.val, hst22.trans hst29,
        by simp [hvSymChBeq.res, hvSymChEq.res],
        by simp [hvSymChBeq.res, hvSymChEq.res],
        hv3pc, by have := l.isLt; omega, hna3, hv3_10,
        (hreg22.mono (by simp)).trans (hreg29.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => (hmem29 a).trans (hmem22 a)⟩
    · have hv2pc : v2.pc = 0x1d30#64 := by
        have hne : (BitVec.ofNat 64 ci == BitVec.ofNat 64 (wotsStep1IdxLocal l.val d)) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          exact heq this
        simp only [hv2, SymState.toState_pc, hvSymChBeq.res, E.eval, CmpOp.eval, hu1_25, hu1_24, hne,
          Bool.false_eq_true, ↓reduceIte]
      have hst23 := symRun_sound hvSymChBlt (hv_code_sub_w (lo := 23) (len := 1) (by decide)) v2 hv2pc trivial
      set v3 := hvSymChBlt.res.st.toState v2 (hvSymChBlt.res.pc.eval v2) with hv3
      have hreg23 : RegsPreserved ([] : List Reg) v2 v3 := SymState.regsPreserved hvPresChBlt v2 _
      have hmem23 : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil hvMemChBlt v2 _
      have hv3_25 : v3.getReg .x25 = BitVec.ofNat 64 ci := (hreg23 .x25 (by simp)).trans ((hreg22 .x25 (by simp)).trans hu1_25)
      have hv3_24 : v3.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d) :=
        (hreg23 .x24 (by simp)).trans ((hreg22 .x24 (by simp)).trans hu1_24)
      have hv3_23 : v3.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) :=
        (hreg23 .x23 (by simp)).trans ((hreg22 .x23 (by simp)).trans hu1_23)
      by_cases hlt : ci < wotsStep1IdxLocal l.val d
      · have hv3pc : v3.pc = 0x1d40#64 := by
          have hult2 : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (wotsStep1IdxLocal l.val d)) = true := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
            exact hlt
          simp only [hv3, SymState.toState_pc, hvSymChBlt.res, E.eval, CmpOp.eval,
            (hreg22 .x25 (by simp)).trans hu1_25, (hreg22 .x24 (by simp)).trans hu1_24, hult2, ↓reduceIte]
        have hst27 := symRun_sound hvSymChLt (hv_code_sub_w (lo := 27) (len := 2) (by decide)) v3 hv3pc trivial
        set v4 := hvSymChLt.res.st.toState v3 (hvSymChLt.res.pc.eval v3) with hv4
        have hv4pc : v4.pc = 0x1d4c#64 := by simp only [hv4, SymState.toState_pc, hvSymChLt.res, E.eval]
        have hreg27 : RegsPreserved [.x10] v3 v4 := SymState.regsPreserved hvPresChLt v3 _
        have hmem27 : ∀ a, v4.getMem a = v3.getMem a := SymState.memEq_of_nil hvMemChLt v3 _
        have hv4_10 : v4.getReg .x10 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val + ci) := by
          simp only [hv4, SymState.toState_getReg, hvSymChLt.res, RegFile.get, E.eval, BinOp.eval, hv3_23, hv3_25]
          exact bv_ofNat_add _ _
        have hoth_bd : NARR_HT_OTH_BASE l.val + ci < 180 := by
          rcases l with ⟨lv, hlv⟩
          rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
            (unfold NARR_HT_OTH_BASE htL at *; simp only at *; omega)
        have hna4 : NarrAt v4 (NARR_HT_OTH_BASE l.val + ci)
            (slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci) := by
          simp only [slotChainNodeLocal, heq, ↓reduceIte, hlt]
          have h := hoth ci (by omega)
          exact ⟨(hmem27 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.1))),
                 (hmem27 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.2.1))),
                 (hmem27 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.2.2)))⟩
        refine ⟨v4, _, _, NARR_HT_OTH_BASE l.val + ci, (hst22.trans hst23).trans hst27,
          by simp [hvSymChBeq.res, hvSymChBlt.res, hvSymChLt.res],
          by simp [hvSymChBeq.res, hvSymChBlt.res, hvSymChLt.res],
          hv4pc, hoth_bd, hna4, hv4_10,
          ((hreg22.trans hreg23 (fun _ h => h) (fun _ h => h)).mono (by simp)).trans (hreg27.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => (hmem27 a).trans ((hmem23 a).trans (hmem22 a))⟩
      · have hv3pc : v3.pc = 0x1d34#64 := by
          have hult2 : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (wotsStep1IdxLocal l.val d)) = false := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false_iff_not]
            exact hlt
          simp only [hv3, SymState.toState_pc, hvSymChBlt.res, E.eval, CmpOp.eval,
            (hreg22 .x25 (by simp)).trans hu1_25, (hreg22 .x24 (by simp)).trans hu1_24, hult2, Bool.false_eq_true, ↓reduceIte]
        have hst24 := symRun_sound hvSymChGt (hv_code_sub_w (lo := 24) (len := 3) (by decide)) v3 hv3pc trivial
        set v4 := hvSymChGt.res.st.toState v3 (hvSymChGt.res.pc.eval v3) with hv4
        have hv4pc : v4.pc = 0x1d4c#64 := by simp only [hv4, SymState.toState_pc, hvSymChGt.res, E.eval]
        have hreg24 : RegsPreserved [.x5, .x10] v3 v4 := SymState.regsPreserved hvPresChGt v3 _
        have hmem24 : ∀ a, v4.getMem a = v3.getMem a := SymState.memEq_of_nil hvMemChGt v3 _
        have hgt : 1 ≤ NARR_HT_OTH_BASE l.val + ci := by
          rcases l with ⟨lv, hlv⟩
          rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
            (unfold NARR_HT_OTH_BASE at *; simp only at *; omega)
        have hci_ge1 : 1 ≤ ci := by omega
        have hv4_10 : v4.getReg .x10 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val + (ci - 1)) := by
          simp only [hv4, SymState.toState_getReg, hvSymChGt.res, RegFile.get, E.eval, BinOp.eval, hv3_23, hv3_25]
          apply BitVec.eq_of_toNat_eq
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 from rfl, BitVec.toNat_ofNat]
          omega
        have hoth_bd : NARR_HT_OTH_BASE l.val + (ci - 1) < 180 := by
          rcases l with ⟨lv, hlv⟩
          rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
            (unfold NARR_HT_OTH_BASE htL at *; simp only at *; omega)
        have hna4 : NarrAt v4 (NARR_HT_OTH_BASE l.val + (ci - 1))
            (slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci) := by
          simp only [slotChainNodeLocal, heq, ↓reduceIte, hlt]
          have h := hoth (ci - 1) (by omega)
          exact ⟨(hmem24 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.1))),
                 (hmem24 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.2.1))),
                 (hmem24 _).trans ((hmem23 _).trans ((hmem22 _).trans ((hmem1 _).trans h.2.2)))⟩
        refine ⟨v4, _, _, NARR_HT_OTH_BASE l.val + (ci - 1), (hst22.trans hst23).trans hst24,
          by simp [hvSymChBeq.res, hvSymChBlt.res, hvSymChGt.res],
          by simp [hvSymChBeq.res, hvSymChBlt.res, hvSymChGt.res],
          hv4pc, hoth_bd, hna4, hv4_10,
          ((hreg22.trans hreg23 (fun _ h => h) (fun _ h => h)).mono (by simp)).trans hreg24 (fun _ h => h) (fun _ h => h),
          fun a => (hmem24 a).trans ((hmem23 a).trans (hmem22 a))⟩
  obtain ⟨u2, st_d, cyc_d, slot, hst_d, hst_d_le, hcyc_d_le, hu2pc, hslot, hna2, hu2_10, hreg_1_2, hmem_1_2⟩ := hdispatch
  -- Call read_narr at idx 30
  obtain ⟨u3, hst30, hu3pc, hu3_14, hu3_15, hu3_16, hreg30, hmem30⟩ :=
    call_readNarr (idx := 30) (by decide) hv_w30 hv_dec30 rfl u2 hu2pc slot hslot _ hna2 hu2_10
  -- [31..34): dig pre
  have hst31 := symRun_sound hvSymChDigPre (hv_code_sub_w (lo := 31) (len := 3) (by decide)) u3 hu3pc trivial
  set u4 := hvSymChDigPre.res.st.toState u3 (hvSymChDigPre.res.pc.eval u3) with hu4
  have hu4pc : u4.pc = 0x1d5c#64 := by simp only [hu4, SymState.toState_pc, hvSymChDigPre.res, E.eval]
  have hreg31 : RegsPreserved [.x5, .x6] u3 u4 := SymState.regsPreserved hvPresChDigPre u3 _
  have hmem31 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemChDigPre u3 _
  have hreg_u_4 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] u u4 :=
    (((SymState.regsPreserved hvPresChHdr u _).mono (by simp)).trans (hreg_1_2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hreg30.mono (by decide)) (fun _ h => h) (fun _ h => h) |>.trans (hreg31.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu3_25 : u3.getReg .x25 = BitVec.ofNat 64 ci :=
    (hreg30 .x25 (by decide)).trans ((hreg_1_2 .x25 (by decide)).trans hu1_25)
  have hu4_5 : u4.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [hu4, SymState.toState_getReg, hvSymChDigPre.res, RegFile.get, E.eval, BinOp.eval, hu3_25, ADDR_DIGITS]
    exact BitVec.add_comm _ _
  -- 34: LBU x13, 0(x5)
  have hst34 := hv_lbu_at (idx := 34) (by decide) hv_w34 hv_dec34 u4 hu4pc (by
    apply accessValid_of_nat _ 1 _ (by omega)
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [hu4_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_add, show (ADDR_DIGITS : Word).toNat = 0x1300 from rfl, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES; omega)
  set u5 := (u4.setReg .x13 ((u4.getByte (u4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u4.pc + 4#64) with hu5
  have hu5pc : u5.pc = 0x1d60#64 := by change u4.pc + 4#64 = 0x1d60#64; rw [hu4pc]; rfl
  have hbase_lt : htBase l.val ci ≤ 66 := by
    fin_cases l <;> (unfold htBase; split_ifs <;> decide)
  have hd_lt : (d ⟨ci, hci⟩).val < htBase l.val ci := (d ⟨ci, hci⟩).isLt
  have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 (d ⟨ci, hci⟩).val := by
    simp only [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x13) (by decide), hu4_5,
      show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hget_u4 : u4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      simp only [MachineState.getByte, hmem31, hmem30, hmem_1_2, hmem1]
    rw [hget_u4, hdig ⟨ci, hci⟩]
    exact bv_zeroExtend_byte _ (by omega)
  have hreg_u_5 : RegsPreserved [.x1, .x5, .x6, .x10, .x13, .x14, .x15, .x16] u u5 :=
    (hreg_u_4.mono (by decide)).trans (fun r hr => by
      have h13 : r ≠ .x13 := fun h => hr (h ▸ by simp)
      simp [hu5, MachineState.getReg_setReg_ne _ _ _ _ h13.symm]) (fun _ h => h) (fun _ h => h)
  -- [35..48): chain args
  have hst35 := symRun_sound hvSymChArg (hv_code_sub_w (lo := 35) (len := 13) (by decide)) u5 hu5pc trivial
  set u6 := hvSymChArg.res.st.toState u5 (hvSymChArg.res.pc.eval u5) with hu6
  have hu6pc : u6.pc = 0x1d94#64 := by simp only [hu6, SymState.toState_pc, hvSymChArg.res, E.eval]
  have hreg35 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x17] u5 u6 := SymState.regsPreserved hvPresChArg u5 _
  have hmem35 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemChArg u5 _
  have hreg_u_6 : RegsPreserved hvChPrePostClob u u6 :=
    (hreg_u_5.mono (by decide)).trans (hreg35.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu5_3  : u5.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_u_5 .x3 (by decide)).trans hx3
  have hu5_9  : u5.getReg .x9  = BitVec.ofNat 64 tree  := (hreg_u_5 .x9 (by decide)).trans hx9
  have hu5_18 : u5.getReg .x18 = BitVec.ofNat 64 leaf  := (hreg_u_5 .x18 (by decide)).trans hx18
  have hu5_21 : u5.getReg .x21 = BitVec.ofNat 64 (htWLo l.val) := (hreg_u_5 .x21 (by decide)).trans hx21
  have hu5_22 : u5.getReg .x22 = BitVec.ofNat 64 (htLHi l.val) := (hreg_u_5 .x22 (by decide)).trans hx22
  have hu5_25 : u5.getReg .x25 = BitVec.ofNat 64 ci := (hreg_u_5 .x25 (by decide)).trans hx25
  let nd := slotChainNodeLocal s1 oths (wotsStep1IdxLocal l.val d) ci
  have hu6_14 : u6.getReg .x14 = nodeLo0 nd := by
    rw [hreg35 .x14 (by decide)]
    simp only [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x13 .x14 _ (by decide)]
    rw [hreg31 .x14 (by decide)]; exact hu3_14
  have hu6_15 : u6.getReg .x15 = nodeLo1 nd := by
    rw [hreg35 .x15 (by decide)]
    simp only [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x13 .x15 _ (by decide)]
    rw [hreg31 .x15 (by decide)]; exact hu3_15
  have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by
    rw [hreg35 .x16 (by decide)]
    simp only [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x13 .x16 _ (by decide)]
    rw [hreg31 .x16 (by decide)]; exact hu3_16
  let w0Base := TAG_WOTS_CH + l.val * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24
  have hp8 : (2 : Nat) ^ 8 = 256 := rfl
  have hp12 : (2 : Nat) ^ 12 = 4096 := rfl
  have hp24 : (2 : Nat) ^ 24 = 16777216 := rfl
  have hp32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hw0_lt : w0Base < 2 ^ 32 := by
    have : TAG_WOTS_CH = 7 := rfl
    have := l.isLt; dsimp only [w0Base]; omega
  have hu6_10 : u6.getReg .x10 = BitVec.ofNat 64 w0Base := by
    simp only [hu6, SymState.toState_getReg, hvSymChArg.res, RegFile.get, E.eval, BinOp.eval,
      hu5_3, hu5_18, hu5_25]
    have h8  : ((8#64 : Word).toNat % 64) = 8 := rfl
    have h12 : ((12#64 : Word).toNat % 64) = 12 := rfl
    have h24 : ((24#64 : Word).toNat % 64) = 24 := rfl
    rw [h8, h12, h24]
    rw [bv_or_shift_eq_add (a := 7) (b := l.val) (k := 8) (by decide) (by decide) (by have := l.isLt; omega)]
    rw [bv_or_shift_eq_add (a := 7 + l.val * 2 ^ 8) (b := leaf) (k := 12) (by have := l.isLt; omega) (by decide) (by omega)]
    rw [bv_or_shift_eq_add (a := 7 + l.val * 2 ^ 8 + leaf * 2 ^ 12) (b := ci) (k := 24) (by have := l.isLt; omega) (by decide) (by omega)]
    dsimp only [w0Base]; unfold TAG_WOTS_CH; simp only [Nat.add_assoc]
  have hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 tree := by
    simp only [hu6, SymState.toState_getReg, hvSymChArg.res, RegFile.get, E.eval, hu5_9]
  have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 ((htBase l.val ci - 1) - (d ⟨ci, hci⟩).val) := by
    simp only [hu6, SymState.toState_getReg, hvSymChArg.res, RegFile.get, E.eval, BinOp.eval,
      hu5_21, hu5_22, hu5_25, hu5_13]
    apply BitVec.eq_of_toNat_eq
    have hlt_sltu : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l.val)) = decide (ci < htLHi l.val) := by
      have hLHi_lt : htLHi l.val < 2 ^ 64 := by
        rcases l with ⟨lv, hlv⟩
        rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
          (unfold htLHi; simp only; omega)
      rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hLHi_lt]
    generalize hd_val : (d ⟨ci, hci⟩).val = dv at hd_lt ⊢
    unfold htBase
    by_cases hci_hi : ci < htLHi l.val
    · have hult_t : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l.val)) = true := by
        rw [hlt_sltu, decide_eq_true_eq]; exact hci_hi
      rw [hult_t, if_pos hci_hi]
      have hWLo_bd : 1 ≤ htWLo l.val ∧ htWLo l.val ≤ 66 := by fin_cases l <;> decide
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have hsub1 : (BitVec.ofNat 64 (htWLo l.val) + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htWLo l.val) := by
        rw [BitVec.add_assoc, show ((1 : Word) + 0xffffffffffffffff#64 : Word) = 0#64 from rfl, BitVec.add_zero]
      have hd' : dv < htWLo l.val + 1 := by simpa [htBase, hci_hi] using hd_lt
      simp only [↓reduceIte]
      rw [hsub1, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
          Nat.mod_eq_of_lt (by omega : dv < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : htWLo l.val < 18446744073709551616)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
        Nat.mod_eq_of_lt (by omega : htWLo l.val < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : dv < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : htWLo l.val + 1 - 1 - dv < 18446744073709551616)]
      omega
    · have hult_f : BitVec.ult (BitVec.ofNat 64 ci) (BitVec.ofNat 64 (htLHi l.val)) = false := by
        rw [hlt_sltu, decide_eq_false_iff_not]; exact hci_hi
      rw [hult_f, if_neg hci_hi]
      have hWLo_bd : 1 ≤ htWLo l.val ∧ htWLo l.val ≤ 66 := by fin_cases l <;> decide
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have hsub1 : (BitVec.ofNat 64 (htWLo l.val) + 0) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htWLo l.val - 1) := by
        rw [show (0 : Word) = 0#64 from rfl, BitVec.add_zero]
        apply BitVec.eq_of_toNat_eq
        have hneg : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
        rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
          Nat.mod_eq_of_lt (by omega : htWLo l.val < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : htWLo l.val - 1 < 18446744073709551616),
          Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ htWLo l.val + 18446744073709551615),
          Nat.mod_eq_of_lt (by omega : htWLo l.val + 18446744073709551615 - 18446744073709551616 < 18446744073709551616)]
        omega
      have hd' : dv < htWLo l.val := by simpa [htBase, hci_hi] using hd_lt
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsub1, BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
          Nat.mod_eq_of_lt (by omega : dv < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : htWLo l.val - 1 < 18446744073709551616)]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
        Nat.mod_eq_of_lt (by omega : htWLo l.val - 1 < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : dv < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : htWLo l.val + 0 - 1 - dv < 18446744073709551616)]
      omega
  have hu6_13 : u6.getReg .x13 = BitVec.ofNat 64 (d ⟨ci, hci⟩).val := by
    rw [hreg35 .x13 (by decide)]; exact hu5_13
  have hu6_17 : u6.getReg .x17 = 1#64 := by
    simp only [hu6, SymState.toState_getReg, hvSymChArg.res, RegFile.get, E.eval]
  have hpreSteps : Steps verifyImage u (1 + st_d + 8 + 3 + 1 + 13) (1 + cyc_d + 8 + 3 + 1 + 13) u6 :=
    Steps.of_eq (((((hst21.trans hst_d).trans hst30).trans hst31).trans hst34).trans hst35)
      (by simp [hvSymChHdr.res, hvSymChDigPre.res, hvSymChArg.res])
      (by simp [hvSymChHdr.res, hvSymChDigPre.res, hvSymChArg.res])
  have hmem_u_6 : ∀ a, u6.getMem a = u.getMem a := fun a => by
    rw [hmem35 a]; simp only [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
    rw [hmem31 a, hmem30 a, hmem_1_2 a, hmem1 a]
  have hrc := call_runChain (idx := 48) (by decide) hv_w48 hv_dec48 rfl u6 hu6pc
    w0Base tree ((htBase l.val ci - 1) - (d ⟨ci, hci⟩).val) (d ⟨ci, hci⟩).val (by have : TAG_WOTS_CH = 7 := rfl; dsimp only [w0Base]; have := l.isLt; omega) (by omega) nd
    hu6_10 hu6_11 hu6_12 hu6_13 hu6_14 hu6_15 hu6_16 hu6_17
  have hsim_rc : SimRun verifyImage u
      (chainComp w0Base tree 1 ((htBase l.val ci - 1) - (d ⟨ci, hci⟩).val) (d ⟨ci, hci⟩).val nd)
      (46 + 28 * (d ⟨ci, hci⟩).val)
      (fun t y c =>
        t.pc = BitVec.ofNat 64 (0x1cd4 + 4 * (48 + 1)) ∧
        t.getReg .x14 = nodeLo0 y ∧
        t.getReg .x15 = nodeLo1 y ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit y) ∧
        RegsPreserved (.x1 :: runChainClob) u6 t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u6 t ∧
        c.steps ≤ 46 + 28 * (d ⟨ci, hci⟩).val ∧
        c.cycles ≤ 49 + (30 + ORACLE_QUERY_RISCV_CYCLES) * (d ⟨ci, hci⟩).val ∧
        c.blocks = (d ⟨ci, hci⟩).val ∧
        c.calls = (d ⟨ci, hci⟩).val) := by
    refine (SimRun.steps_then hpreSteps hrc).conseq (by omega) ?_
    rintro t top c ⟨c', ⟨htpc, h14, h15, h16, hregs, hmem, hst, hcyc, hblk, hcal⟩, _, rfl⟩ _
    exact ⟨htpc, h14, h15, h16, hregs, hmem,
      by simp [ExecCost.add]; omega,
      by simp [ExecCost.add]; omega,
      by simp [ExecCost.add, hblk],
      by simp [ExecCost.add, hcal]⟩
  dsimp only
  rw [← chainComp_eq_wotsChainM]
  refine (hsim_rc.then_steps (f := fun u7 => hvSymChPost.res.st.toState u7 (hvSymChPost.res.pc.eval u7))
    (k := 10) (cyc := 10) ?_).conseq (by omega) ?_
  · rintro u7 top c ⟨hu7pc, _, _, _, hreg_6_7, _, _, _, _, _⟩ _
    have hreg_u_7 : RegsPreserved hvChPrePostClob u u7 :=
      hreg_u_6.trans (hreg_6_7.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu7_25 : u7.getReg .x25 = BitVec.ofNat 64 ci := (hreg_u_7 .x25 (by decide)).trans hx25
    have hobl_post : hvSymChPost.res.obligs u7 := by
      simp only [Result.obligs, hvSymChPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu7_25]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have h4  : (2 : Nat) ^ 4 = 16 := rfl
      have hshl4 : BitVec.ofNat 64 ci <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 ci <<< 4 := rfl
      have h0 : (BitVec.ofNat 64 ci <<< ((4#64 : Word).toNat % 64) + 5120#64).toNat = 0x1400 + 16 * ci := by
        rw [hshl4, BitVec.toNat_add, BitVec.toNat_shiftLeft,
          BitVec.toNat_ofNat, Nat.shiftLeft_eq, h4,
          show (5120#64 : Word).toNat = 0x1400 from rfl]; omega
      have h8 : (BitVec.ofNat 64 ci <<< ((4#64 : Word).toNat % 64) + 5128#64).toNat = 0x1400 + 16 * ci + 8 := by
        rw [hshl4, BitVec.toNat_add, BitVec.toNat_shiftLeft,
          BitVec.toNat_ofNat, Nat.shiftLeft_eq, h4,
          show (5128#64 : Word).toNat = 0x1400 + 8 from rfl]; omega
      refine ⟨accessValid_of_nat _ 8 (by rw [h8]; unfold MEMORY_BYTES; omega) (by rw [h8]; omega),
              accessValid_of_nat _ 8 (by rw [h0]; unfold MEMORY_BYTES; omega) (by rw [h0]; omega)⟩
    have hst49 := symRun_sound hvSymChPost (hv_code_sub_w (lo := 49) (len := 10) (by decide)) u7 hu7pc hobl_post
    exact Steps.of_eq hst49 (by simp [hvSymChPost.res]) (by simp [hvSymChPost.res])
  · rintro t top c ⟨u7, c₁, ⟨hu7pc, hu7_14, hu7_15, hu7_16, hreg_6_7, hmem_6_7, hst1, hcyc1, hblk1, hcal1⟩,
      _, ht_eq, rfl⟩ _
    have hreg_u_7 : RegsPreserved hvChPrePostClob u u7 :=
      hreg_u_6.trans (hreg_6_7.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hreg_7_t : RegsPreserved hvLeafClob u7 t := by rw [ht_eq]; exact SymState.regsPreserved hvPresChPost u7 _
    have hreg_u_t : RegsPreserved hvLeafClob u t := (hreg_u_7.mono (by decide)).trans hreg_7_t (fun _ h => h) (fun _ h => h)
    have hu7_25 : u7.getReg .x25 = BitVec.ofNat 64 ci := (hreg_u_7 .x25 (by decide)).trans hx25
    have hu7_26 : u7.getReg .x26 = BitVec.ofNat 64 (nodesHiMask acc.reverse) := (hreg_u_7 .x26 (by decide)).trans hx26
    have haddr0 : ((u7.getReg .x25 <<< 4#64) + (0x1000#64 + 1024#64)) = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
      rw [hu7_25]; apply BitVec.eq_of_toNat_eq
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [show BitVec.ofNat 64 ci <<< 4#64 = BitVec.ofNat 64 ci <<< 4 from rfl,
        BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        show (0x1000#64 + 1024#64 : Word).toNat = 0x1400 from rfl,
        BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat]; omega
    have haddr8 : (((u7.getReg .x25 <<< 4#64) + (0x1000#64 + 1024#64)) + 8#64) = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      rw [haddr0, BitVec.add_assoc]; apply congrArg (ADDR_EBUF + ·)
      exact bv_ofNat_add (16 * ci) 8
    have htpc : t.pc = 0x1d28#64 := by rw [ht_eq]; simp only [SymState.toState_pc, hvSymChPost.res, E.eval]
    have ht25 : t.getReg .x25 = BitVec.ofNat 64 (ci + 1) := by
      rw [ht_eq]; simp only [SymState.toState_getReg, hvSymChPost.res, RegFile.get, E.eval, BinOp.eval, hu7_25]
      exact bv_ofNat_add ci 1
    have hmask_lt : nodesHiMask acc.reverse < 2 ^ ci := by
      have := nodesHiMask_lt acc.reverse; rwa [List.length_reverse, hlen] at this
    have hmask_upd : nodesHiMask (top :: acc).reverse = nodesHiMask acc.reverse + nodeHiBit top * 2 ^ ci := by
      rw [List.reverse_cons, foldl_nodesHiMask_append, List.length_reverse, hlen]
    have ht26 : t.getReg .x26 = BitVec.ofNat 64 (nodesHiMask (top :: acc).reverse) := by
      rw [ht_eq]; simp only [SymState.toState_getReg, hvSymChPost.res, RegFile.get, E.eval, BinOp.eval,
        hu7_25, hu7_26, hu7_16, hmask_upd]
      have hci_le : ci ≤ 64 := by omega
      have hhb : nodeHiBit top < 2 := by unfold nodeHiBit; split_ifs <;> omega
      have hci_mod : (BitVec.ofNat 64 ci).toNat % 64 = ci := by
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        rw [BitVec.toNat_ofNat]; omega
      rw [hci_mod]
      exact bv_or_shift_eq_add hmask_lt hci_le (by
        have : 2 ^ ci ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
        calc nodeHiBit top * 2 ^ ci ≤ 1 * 2 ^ 23 := Nat.mul_le_mul (by omega) this
          _ < 2 ^ 64 := by decide)
    have haddr0' : u7.getReg .x25 <<< ((4#64 : Word).toNat % 64) + 5120#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) :=
      haddr0
    have haddr8' : u7.getReg .x25 <<< ((4#64 : Word).toNat % 64) + 5128#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) :=
      (BitVec.add_assoc (u7.getReg .x25 <<< ((4#64 : Word).toNat % 64)) 5120#64 8#64).symm.trans haddr8
    have hmem_t_work : MemEqOutside htWorkRanges u t := by
      have hmem_u_6' : MemEqOutside htWorkRanges u u6 := fun a _ => hmem_u_6 a
      have hmem_u_7 : MemEqOutside htWorkRanges u u7 := hmem_u_6'.trans (memEqOutside_buf_to_work hmem_6_7)
      have hmem_7_t : MemEqOutside htWorkRanges u7 t := by
        intro addr had
        have ha_ebuf : addr ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ∧
                       addr ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
          have hdisj := had (0x1400, 0x1600) (by simp [htWorkRanges])
          constructor <;> intro heq <;> have hto := congrArg BitVec.toNat heq <;>
            (have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
             rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat] at hto; omega)
        rw [ht_eq]; simp only [SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval, haddr0', haddr8']
        simp only [ha_ebuf.2, ha_ebuf.1, ↓reduceIte]
      exact hmem_u_7.trans hmem_7_t
    have heb_t : EbufAt t (top :: acc).reverse := by
      have heb6 : EbufAt u6 acc.reverse := fun j hj => ⟨(hmem_u_6 _).trans (heb j hj).1, (hmem_u_6 _).trans (heb j hj).2⟩
      have heb7 : EbufAt u7 acc.reverse := ebuf_of_bufCall heb6 hmem_6_7 (by simp [hlen]; omega)
      intro j hj
      simp only [List.length_reverse, List.length_cons, hlen] at hj
      by_cases hjc : j = ci
      · subst hjc
        have hget : (top :: acc).reverse.getD j 0 = top := by
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen]),
            show j - acc.reverse.length = 0 by simp [hlen]]; rfl
        rw [hget]
        have hne_0_8 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hto; omega
        rw [ht_eq]; simp only [SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval, haddr0', haddr8']
        exact ⟨by simp only [hne_0_8, ↓reduceIte]; exact hu7_14, by simp only [↓reduceIte]; exact hu7_15⟩
      · have hjlt : j < ci := by omega
        have hget : (top :: acc).reverse.getD j 0 = acc.reverse.getD j 0 := by
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hlen]; exact hjlt)]
        rw [hget]
        have hprev := heb7 j (by simp [hlen]; exact hjlt)
        have hne1 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hto; omega
        have hne2 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hto; omega
        have hne3 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hto; omega
        have hne4 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hto; omega
        rw [ht_eq]; simp only [SymState.toState_getMem, hvSymChPost.res, memEval, Addr.eval, E.eval, BinOp.eval, haddr0', haddr8']
        exact ⟨by simp only [hne2, hne1, ↓reduceIte]; exact hprev.1,
               by simp only [hne4, hne3, ↓reduceIte]; exact hprev.2⟩
    refine ⟨htpc, ht25, ht26, heb_t, hreg_u_t, hmem_t_work,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, hblk1]; omega,
      by simp only [ExecCost.add, hcal1]; omega⟩

private def wotsRemSum (l : Nat) (d : WotsDigitsLocal l) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, ci =>
      (if h : ci < htL l then (d ⟨ci, h⟩).val else 0) + wotsRemSum l d rem (ci + 1)

private theorem wotsRemSum_full (l : Nat) (d : WotsDigitsLocal l) :
    wotsRemSum l d (htL l) 0 = wotsSumLocal l d := by
  suffices ∀ rem ci, ci + rem = htL l →
      wotsRemSum l d rem ci = ∑ j ∈ Finset.range rem,
        if h : ci + j < htL l then (d ⟨ci + j, h⟩).val else 0 by
    have h0 := this (htL l) 0 (Nat.zero_add _)
    rw [h0]
    unfold wotsSumLocal
    have hsum_eq : (∑ ci : Fin (htL l), (d ci).val) = ∑ j ∈ Finset.range (htL l),
        if h : j < htL l then (d ⟨j, h⟩).val else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0)]
      exact Finset.sum_congr rfl (fun ci _ => by simp)
    rw [hsum_eq]
    apply Finset.sum_congr rfl; intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hj0 : 0 + j < htL l := by omega
    simp only [hjlt, hj0, ↓reduceDIte]
    exact congrArg (fun idx : Fin (htL l) => (d idx).val) (Fin.ext (Nat.zero_add j))
  intro rem
  induction rem with
  | zero => intro ci _; simp [wotsRemSum]
  | succ rem ih =>
    intro ci hsum
    simp only [wotsRemSum, Finset.sum_range_succ']
    rw [ih (ci + 1) (by omega)]
    have hcongr : ∑ x ∈ Finset.range rem, (if h : ci + 1 + x < htL l then (d ⟨ci + 1 + x, h⟩).val else 0) =
        ∑ x ∈ Finset.range rem, (if h : ci + (x + 1) < htL l then (d ⟨ci + (x + 1), h⟩).val else 0) := by
      apply Finset.sum_congr rfl; intro k _
      have heq : ci + 1 + k = ci + (k + 1) := by omega
      exact congrArg (fun x => if h : x < htL l then (d ⟨x, h⟩).val else 0) heq
    rw [hcongr, Nat.add_comm]; simp only [Nat.add_zero]

private theorem hvChainsLoop_spec (l : Fin 4) (tree leaf : Nat)
    (d : WotsDigitsLocal l.val) (s1 : Node) (oths : List Node)
    (hleaf : leaf < 2 ^ 12) :
    ∀ (rem ci : Nat) (acc : List Node), ci + rem = htL l.val → acc.length = ci →
      ∀ (u : MachineState),
        u.pc = 0x1d28#64 →
        u.getReg .x3  = BitVec.ofNat 64 l.val →
        u.getReg .x9  = BitVec.ofNat 64 tree →
        u.getReg .x18 = BitVec.ofNat 64 leaf →
        u.getReg .x20 = BitVec.ofNat 64 (htL l.val) →
        u.getReg .x21 = BitVec.ofNat 64 (htWLo l.val) →
        u.getReg .x22 = BitVec.ofNat 64 (htLHi l.val) →
        u.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val) →
        u.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d) →
        u.getReg .x25 = BitVec.ofNat 64 ci →
        u.getReg .x26 = BitVec.ofNat 64 (nodesHiMask acc.reverse) →
        HtDigitsAt u l.val d → EbufAt u acc.reverse →
        NarrAt u l.val s1 →
        (∀ j < htL l.val - 1, NarrAt u (NARR_HT_OTH_BASE l.val + j) (oths.getD j 0)) →
        let i1 := wotsStep1IdxLocal l.val d
        let vs := wotsRemSum l.val d rem ci
        SimRun verifyImage u (verifyWotsChainsGoLocal l.val tree leaf d s1 oths i1 rem ci acc)
          (56 * rem + 28 * vs + 1)
          (fun t eps c =>
            t.pc = 0x1dc0#64 ∧
            eps.length = htL l.val ∧
            t.getReg .x26 = BitVec.ofNat 64 (nodesHiMask eps) ∧
            EbufAt t eps ∧
            RegsPreserved hvLeafClob u t ∧
            MemEqOutside htWorkRanges u t ∧
            c.steps ≤ 56 * rem + 28 * vs + 1 ∧
            c.cycles ≤ 60 * rem + (30 + ORACLE_QUERY_RISCV_CYCLES) * vs + 2 ∧
            c.blocks = vs ∧
            c.calls = vs) := by
  have hhtL : htL l.val ≤ 23 := by fin_cases l <;> decide
  intro rem
  induction rem with
  | zero =>
    intro ci acc hsum hlen u hpc hx3 hx9 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26 _ heb _ _
    have hci : ci = htL l.val := by omega
    subst hci
    have hst := symRun_sound hvSymChHdr (hv_code_sub_w (lo := 21) (len := 1) (by decide)) u hpc trivial
    set u1 := hvSymChHdr.res.st.toState u (hvSymChHdr.res.pc.eval u) with hu1
    have hu1pc : u1.pc = 0x1dc0#64 := by
      have hult : BitVec.ult (BitVec.ofNat 64 (htL l.val)) (BitVec.ofNat 64 (htL l.val)) = false := by
        rw [BitVec.ult, decide_eq_false_iff_not]; exact lt_irrefl _
      simp only [hu1, SymState.toState_pc, hvSymChHdr.res, E.eval, CmpOp.eval, hx25, hx20, hult]
      rfl
    have hreg_hdr : RegsPreserved ([] : List Reg) u u1 := SymState.regsPreserved hvPresChHdr u _
    have hmem : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hvMemChHdr u _
    have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 (nodesHiMask acc.reverse) := (hreg_hdr .x26 (by simp)).trans hx26
    refine (SimRun.of_steps_val acc.reverse hst).conseq (by simp [hvSymChHdr.res]) ?_
    rintro t eps c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hu1pc, by simpa [List.length_reverse] using hlen, hu1_26,
      fun j hj => ⟨(hmem _).trans (heb j hj).1, (hmem _).trans (heb j hj).2⟩,
      hreg_hdr.mono (by simp), fun a _ => hmem a, by simp [hvSymChHdr.res], by simp [hvSymChHdr.res, wotsRemSum], rfl, rfl⟩
  | succ rem ih =>
    intro ci acc hsum hlen u hpc hx3 hx9 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hdig heb hs1n hoth
    have hci : ci < htL l.val := by omega
    have hstep := hvChainIter_spec l tree leaf ci d s1 oths hleaf hci acc hlen u
      hpc hx3 hx9 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hdig heb hs1n hoth
    simp only [verifyWotsChainsGoLocal, dif_pos hci]
    refine (hstep.bind
      (ideal₂ := fun top => verifyWotsChainsGoLocal l.val tree leaf d s1 oths (wotsStep1IdxLocal l.val d) rem (ci + 1) (top :: acc))
      (m₂ := 56 * rem + 28 * wotsRemSum l.val d rem (ci + 1) + 1)
      (P₂ := fun u1 _ _ t eps c =>
        t.pc = 0x1dc0#64 ∧
        eps.length = htL l.val ∧
        t.getReg .x26 = BitVec.ofNat 64 (nodesHiMask eps) ∧
        EbufAt t eps ∧
        RegsPreserved hvLeafClob u t ∧
        MemEqOutside htWorkRanges u t ∧
        c.steps ≤ 56 * rem + 28 * wotsRemSum l.val d rem (ci + 1) + 1 ∧
        c.cycles ≤ 60 * rem + (30 + ORACLE_QUERY_RISCV_CYCLES) * wotsRemSum l.val d rem (ci + 1) + 2 ∧
        c.blocks = wotsRemSum l.val d rem (ci + 1) ∧
        c.calls = wotsRemSum l.val d rem (ci + 1)) ?_).conseq (by
          simp only [wotsRemSum, dif_pos hci]; omega) ?_
    · rintro u1 top _ ⟨h1pc, h1_25, h1_26, heb1, hreg1, hmem1, _, _, _, _⟩ _
      have hih := ih (ci + 1) (top :: acc) (by omega) (by simp [hlen]) u1 h1pc
        ((hreg1 .x3  (by decide)).trans hx3)
        ((hreg1 .x9  (by decide)).trans hx9)
        ((hreg1 .x18 (by decide)).trans hx18)
        ((hreg1 .x20 (by decide)).trans hx20)
        ((hreg1 .x21 (by decide)).trans hx21)
        ((hreg1 .x22 (by decide)).trans hx22)
        ((hreg1 .x23 (by decide)).trans hx23)
        ((hreg1 .x24 (by decide)).trans hx24)
        h1_25 h1_26
        (htDigits_of_work l.isLt hdig hmem1) heb1
        (narrAt_of_work (by have := l.isLt; omega) hs1n hmem1)
        (fun j hj => narrAt_of_work (by
          rcases l with ⟨lv, hlv⟩
          rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
            (unfold NARR_HT_OTH_BASE htL at *; simp only at *; omega)) (hoth j hj) hmem1)
      refine hih.conseq le_rfl ?_
      rintro t eps c ⟨htpc, hlen', ht26, hebt, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      exact ⟨htpc, hlen', ht26, hebt, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
        hst2, hcyc2, hblk2, hcal2⟩
    · rintro t eps _ ⟨u1, top, c1, c2, ⟨_, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _,
        ⟨htpc, hlen', ht26, hebt, hreg_ut, hmem_ut, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
      simp only [wotsRemSum, dif_pos hci]
      refine ⟨htpc, hlen', ht26, hebt, hreg_ut, hmem_ut,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, Nat.mul_add]; omega,
        by simp only [ExecCost.add, hblk1, hblk2],
        by simp only [ExecCost.add, hcal1, hcal2]⟩

private theorem hvPkCpLoop_spec (l : Fin 4) (eps : List Node) (hlen : eps.length = htL l.val) :
    ∀ (rem m : Nat), m + rem = 2 * htL l.val → 1 ≤ rem →
      ∀ (u : MachineState),
        u.pc = 0x1dfc#64 →
        u.getReg .x5 = ADDR_HBUF →
        u.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * m) →
        u.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) →
        u.getReg .x29 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val) →
        EbufAt u eps →
        HbufCpAt u m eps →
        (u.getMem ADDR_HBUF = u.getMem ADDR_HBUF) →
        ∃ t : MachineState,
          Steps verifyImage u (5 * rem) (5 * rem) t ∧
          t.pc = 0x1e10#64 ∧
          t.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val) ∧
          HbufCpAt t (2 * htL l.val) eps ∧
          RegsPreserved hvCpClob u t ∧
          MemEqOutside [(0x1010, 0x1180)] u t := by
  have hhtL : htL l.val ≤ 23 := by fin_cases l <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro m hsum _ u hpc hx5 hx6 hx7 hx29 heb hcp _
    have hm : m < 2 * htL l.val := by omega
    have hx6_nat : u.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * m) := hx6
    have hx7_nat : u.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := hx7
    have hobl : hvSymCpStep.res.obligs u := by
      simp only [Result.obligs, hvSymCpStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx6, hx7, BitVec.add_zero]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have h6_to : (ADDR_EBUF + BitVec.ofNat 64 (8 * m)).toNat = 0x1400 + 8 * m := by
        rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat]; omega
      have h7_to : ((ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m)).toNat = 0x1010 + 8 * m := by
        rw [BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
      exact ⟨accessValid_of_nat _ 8 (by rw [h7_to]; unfold MEMORY_BYTES; omega) (by rw [h7_to]; omega),
             accessValid_of_nat _ 8 (by rw [h6_to]; unfold MEMORY_BYTES; omega) (by rw [h6_to]; omega)⟩
    have hst := symRun_sound hvSymCpStep (hv_code_sub_w (lo := 74) (len := 5) (by decide)) u hpc hobl
    set u1 := hvSymCpStep.res.st.toState u (hvSymCpStep.res.pc.eval u) with hu1
    have hreg : RegsPreserved hvCpClob u u1 := SymState.regsPreserved hvPresCpStep u _
    have hmem_one : MemEqOutside [(0x1010, 0x1180)] u u1 := by
      intro addr had
      have hneq : addr ≠ (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := by
        intro heq; have hto := congrArg BitVec.toNat heq
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        rw [BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat] at hto
        have := had (0x1010, 0x1180) (by simp); omega
      simp only [hu1, SymState.toState_getMem, hvSymCpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
      rw [if_neg hneq]
    have hval_read : u.getMem (u.getReg .x6) =
        if m % 2 = 0 then nodeLo0 (eps.getD (m / 2) 0) else nodeLo1 (eps.getD (m / 2) 0) := by
      have hm2 : m / 2 < eps.length := by omega
      have heb_m := heb (m / 2) hm2
      rw [hx6]
      by_cases hpar : m % 2 = 0
      · have haddr : ADDR_EBUF + BitVec.ofNat 64 (8 * m) = ADDR_EBUF + BitVec.ofNat 64 (16 * (m / 2)) := by
          congr 2; omega
        rw [haddr, if_pos hpar]; exact heb_m.1
      · have haddr : ADDR_EBUF + BitVec.ofNat 64 (8 * m) = ADDR_EBUF + BitVec.ofNat 64 (16 * (m / 2) + 8) := by
          congr 2; omega
        rw [haddr, if_neg hpar]; exact heb_m.2
    have hcp1 : HbufCpAt u1 (m + 1) eps := by
      intro j hj
      by_cases hjm : j = m
      · subst hjm
        simp only [hu1, SymState.toState_getMem, hvSymCpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
        rw [show (0x1010#64 + BitVec.ofNat 64 (8 * j)) = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * j) from by rfl,
          if_pos rfl, hval_read]
      · have hjlt : j < m := by omega
        have hneq : (0x1010#64 + BitVec.ofNat 64 (8 * j)) ≠ (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := by
          intro heq; have hto := congrArg BitVec.toNat heq
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (0x1010#64 : Word).toNat = 0x1010 from rfl,
            show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl] at hto; omega
        simp only [hu1, SymState.toState_getMem, hvSymCpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
        rw [if_neg hneq]
        exact hcp j hjlt
    have hu1_7 : u1.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (m + 1)) := by
      simp only [hu1, SymState.toState_getReg, hvSymCpStep.res, RegFile.get, E.eval, BinOp.eval, hx7, BitVec.add_assoc]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hu1_6 : u1.getReg .x6 = ADDR_EBUF + BitVec.ofNat 64 (8 * (m + 1)) := by
      simp only [hu1, SymState.toState_getReg, hvSymCpStep.res, RegFile.get, E.eval, BinOp.eval, hx6, BitVec.add_assoc]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hu1_5 : u1.getReg .x5 = ADDR_HBUF := (hreg .x5 (by decide)).trans hx5
    have hu1_29 : u1.getReg .x29 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val) :=
      (hreg .x29 (by decide)).trans hx29
    have hu1_7_to : ((ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (m + 1))).toNat = 0x1010 + 8 * (m + 1) := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
    have hu1_29_to : ((ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val)).toNat = 0x1010 + 16 * htL l.val := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
    cases rem with
    | zero =>
      have hm1 : m + 1 = 2 * htL l.val := by omega
      have hult : BitVec.ult (u.getReg .x7 + 8#64) (u.getReg .x29) = false := by
        have hx7_eq : u.getReg .x7 + 8#64 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (m + 1)) := by
          rw [hx7, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hx7_eq, hx29, BitVec.ult, hu1_7_to, hu1_29_to, decide_eq_false_iff_not]; omega
      have hu1pc : u1.pc = 0x1e10#64 := by
        simp only [hu1, SymState.toState_pc, hvSymCpStep.res, E.eval, CmpOp.eval, BinOp.eval, hult]
        rfl
      have hcp_full : HbufCpAt u1 (2 * htL l.val) eps := hm1 ▸ hcp1
      have hu1_7' : u1.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val) := by
        rw [hu1_7]; congr 2; omega
      exact ⟨u1, Steps.of_eq hst (by simp [hvSymCpStep.res]) (by simp [hvSymCpStep.res]),
        hu1pc, hu1_7', hcp_full, hreg, hmem_one⟩
    | succ rem' =>
      have hult : BitVec.ult (u.getReg .x7 + 8#64) (u.getReg .x29) = true := by
        have hx7_eq : u.getReg .x7 + 8#64 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (m + 1)) := by
          rw [hx7, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hx7_eq, hx29, BitVec.ult, hu1_7_to, hu1_29_to, decide_eq_true_eq]; omega
      have hu1pc : u1.pc = 0x1dfc#64 := by
        simp only [hu1, SymState.toState_pc, hvSymCpStep.res, E.eval, CmpOp.eval, BinOp.eval, hult]
        rfl
      have heb1 : EbufAt u1 eps := by
        intro j hj
        have h1 := heb j hj
        have hne0 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat,
            BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat] at hto; omega
        have hne8 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := by
          intro h; have hto := congrArg BitVec.toNat h
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat,
            BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat] at hto; omega
        simp only [hu1, SymState.toState_getMem, hvSymCpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
        exact ⟨by rw [if_neg hne0]; exact h1.1, by rw [if_neg hne8]; exact h1.2⟩
      obtain ⟨t, htail, htpc, ht7, hcp_t, hreg_t, hmem_t⟩ :=
        ih (m + 1) (by omega) (by omega) u1 hu1pc hu1_5 hu1_6 hu1_7 hu1_29 heb1 hcp1 rfl
      refine ⟨t, Steps.of_eq (hst.trans htail) (by simp [hvSymCpStep.res]; omega) (by simp [hvSymCpStep.res]; omega),
        htpc, ht7, hcp_t, hreg.trans hreg_t (fun _ h => h) (fun _ h => h), hmem_one.trans hmem_t⟩

private theorem hvZpLoop_spec :
    ∀ (rem m : Nat), m + rem = 46 → 1 ≤ rem →
      ∀ (u : MachineState),
        u.pc = 0x1e18#64 →
        u.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) →
        u.getReg .x29 = 0x1180#64 →
        ∃ t : MachineState,
          Steps verifyImage u (3 * rem) (3 * rem) t ∧
          t.pc = 0x1e24#64 ∧
          (∀ j, m ≤ j → j < 46 → t.getMem (0x1010#64 + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
          RegsPreserved hvZpClob u t ∧
          MemEqOutside [(0x1010 + 8 * m, 0x1180)] u t := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro m hsum _ u hpc hx7 hx29
    have hm : m < 46 := by omega
    have h7_to : ((ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m)).toNat = 0x1010 + 8 * m := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
    have hobl : hvSymZpStep.res.obligs u := by
      simp only [Result.obligs, hvSymZpStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [h7_to]; unfold MEMORY_BYTES; omega) (by rw [h7_to]; omega)
    have hst := symRun_sound hvSymZpStep (hv_code_sub_w (lo := 81) (len := 3) (by decide)) u hpc hobl
    set u1 := hvSymZpStep.res.st.toState u (hvSymZpStep.res.pc.eval u) with hu1
    have hreg : RegsPreserved hvZpClob u u1 := SymState.regsPreserved hvPresZpStep u _
    have hmem_one : MemEqOutside [(0x1010 + 8 * m, 0x1180)] u u1 := by
      intro addr had
      have hneq : addr ≠ (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) := by
        intro heq; have hto := congrArg BitVec.toNat heq; rw [h7_to] at hto
        have := had (0x1010 + 8 * m, 0x1180) (by simp); omega
      simp only [hu1, SymState.toState_getMem, hvSymZpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
      rw [if_neg hneq]
    have hwr_m : u1.getMem (0x1010#64 + BitVec.ofNat 64 (8 * m)) = 0#64 := by
      simp only [hu1, SymState.toState_getMem, hvSymZpStep.res, memEval, Addr.eval, E.eval, hx7, BitVec.add_zero]
      rw [show (0x1010#64 + BitVec.ofNat 64 (8 * m)) = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * m) from rfl,
        if_pos rfl]
    have hu1_7 : u1.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (m + 1)) := by
      simp only [hu1, SymState.toState_getReg, hvSymZpStep.res, RegFile.get, E.eval, BinOp.eval, hx7, BitVec.add_assoc]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hu1_29 : u1.getReg .x29 = 0x1180#64 := (hreg .x29 (by decide)).trans hx29
    have hx7_next_to : (u.getReg .x7 + 8#64).toNat = 0x1010 + 8 * (m + 1) := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [hx7, BitVec.add_assoc, BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl]
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases rem with
    | zero =>
      have hult : BitVec.ult (u.getReg .x7 + 8#64) (u.getReg .x29) = false := by
        rw [BitVec.ult, hx7_next_to, hx29, show (0x1180#64 : Word).toNat = 0x1180 from rfl, decide_eq_false_iff_not]
        omega
      have hu1pc : u1.pc = 0x1e24#64 := by
        simp only [hu1, SymState.toState_pc, hvSymZpStep.res, E.eval, CmpOp.eval, BinOp.eval, hult]
        rfl
      refine ⟨u1, Steps.of_eq hst (by simp [hvSymZpStep.res]) (by simp [hvSymZpStep.res]), hu1pc, ?_, hreg, hmem_one⟩
      intro j hmj hj46
      have : j = m := by omega
      subst this; exact hwr_m
    | succ rem' =>
      have hult : BitVec.ult (u.getReg .x7 + 8#64) (u.getReg .x29) = true := by
        rw [BitVec.ult, hx7_next_to, hx29, show (0x1180#64 : Word).toNat = 0x1180 from rfl, decide_eq_true_eq]
        omega
      have hu1pc : u1.pc = 0x1e18#64 := by
        simp only [hu1, SymState.toState_pc, hvSymZpStep.res, E.eval, CmpOp.eval, BinOp.eval, hult]
        rfl
      obtain ⟨t, htail, htpc, htzp, hreg_t, hmem_t⟩ :=
        ih (m + 1) (by omega) (by omega) u1 hu1pc hu1_7 hu1_29
      have hmem_all : MemEqOutside [(0x1010 + 8 * m, 0x1180)] u t :=
        hmem_one.trans (memEqOutside_mono (fun x hx => by
          simp at hx; subst hx; exact ⟨(0x1010 + 8 * m, 0x1180), by simp, by omega, le_rfl⟩) hmem_t)
      refine ⟨t, Steps.of_eq (hst.trans htail) (by simp [hvSymZpStep.res]; omega) (by simp [hvSymZpStep.res]; omega),
        htpc, ?_, hreg.trans hreg_t (fun _ h => h) (fun _ h => h), hmem_all⟩
      intro j hmj hj46
      by_cases hjm : j = m
      · subst hjm
        have hkeep : t.getMem (0x1010#64 + BitVec.ofNat 64 (8 * j)) = u1.getMem (0x1010#64 + BitVec.ofNat 64 (8 * j)) := by
          apply hmem_t
          intro rng hrng; simp at hrng; subst hrng
          have hto : (0x1010#64 + BitVec.ofNat 64 (8 * j)).toNat = 0x1010 + 8 * j := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_add, show (0x1010#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
          omega
        exact hkeep.trans hwr_m
      · exact htzp j (by omega) hj46

theorem htVerLeaf_spec (l : Fin 4) (tree leaf : Nat) (d : WotsDigitsLocal l.val) (s1 : Node) (oths : List Node)
    (hleaf : leaf < 2 ^ 12)
    (u : MachineState) (hpc : u.pc = 0x1d28#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l.val)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 tree)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 leaf)
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 (htL l.val))
    (hx21 : u.getReg .x21 = BitVec.ofNat 64 (htWLo l.val))
    (hx22 : u.getReg .x22 = BitVec.ofNat 64 (htLHi l.val))
    (hx23 : u.getReg .x23 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l.val))
    (hx24 : u.getReg .x24 = BitVec.ofNat 64 (wotsStep1IdxLocal l.val d))
    (hx25 : u.getReg .x25 = 0#64)
    (hx26 : u.getReg .x26 = 0#64)
    (hdig : HtDigitsAt u l.val d) (hs1n : NarrAt u l.val s1)
    (hoth : ∀ j < htL l.val - 1, NarrAt u (NARR_HT_OTH_BASE l.val + j) (oths.getD j 0)) :
    let sum_d := wotsSumLocal l.val d
    SimRun verifyImage u (verifyLeafMLocal l.val tree leaf d s1 oths) (60 * htL l.val + 28 * sum_d + 185)
      (fun t leafNd c =>
        t.pc = 0x1e48#64 ∧
        t.getReg .x14 = nodeLo0 leafNd ∧
        t.getReg .x15 = nodeLo1 leafNd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
        RegsPreserved hvLeafClob u t ∧
        MemEqOutside htWorkRanges u t ∧
        c.steps ≤ 60 * htL l.val + 28 * sum_d + 185 ∧
        c.cycles ≤ 64 * htL l.val + 30 * sum_d + 240 + (sum_d + 6) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = sum_d + 6 ∧
        c.calls = sum_d + 1) := by
  have hhtL : 20 ≤ htL l.val ∧ htL l.val ≤ 23 := by fin_cases l <;> decide
  have heb0 : EbufAt u ([] : List Node).reverse := fun j hj => by simp at hj
  have hchains := hvChainsLoop_spec l tree leaf d s1 oths hleaf (htL l.val) 0 []
    (Nat.zero_add _) rfl u hpc hx3 hx9 hx18 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hdig heb0 hs1n hoth
  rw [wotsRemSum_full] at hchains
  unfold verifyLeafMLocal
  refine (hchains.bind
    (ideal₂ := fun eps => do
      let ans ← HashSpec.query (wireWotsPk l.val tree leaf eps)
      pure (merkleNodeOf ans))
    (m₂ := 4 * htL l.val + 184)
    (P₂ := fun u1 eps _ t leafNd c =>
      t.pc = 0x1e48#64 ∧
      t.getReg .x14 = nodeLo0 leafNd ∧
      t.getReg .x15 = nodeLo1 leafNd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
      RegsPreserved hvLeafClob u1 t ∧
      MemEqOutside htWorkRanges u1 t ∧
      c.steps ≤ 4 * htL l.val + 184 ∧
      c.cycles ≤ 4 * htL l.val + 238 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 6 ∧
      c.calls = 1) ?_).conseq (by omega) ?_
  · rintro u1 eps _ ⟨hu1pc, hlen, hu1_26, heb1, hreg_u_1, _, _, _, _, _⟩ _
    have hu1_3  : u1.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_u_1 .x3 (by decide)).trans hx3
    have hu1_9  : u1.getReg .x9  = BitVec.ofNat 64 tree  := (hreg_u_1 .x9 (by decide)).trans hx9
    have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 leaf  := (hreg_u_1 .x18 (by decide)).trans hx18
    have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 (htL l.val) := (hreg_u_1 .x20 (by decide)).trans hx20
    have hobl_pre : hvSymPkPre.res.obligs u1 := by
      simp only [Result.obligs, hvSymPkPre.res, Oblig.all]
    have hst_pre := symRun_sound hvSymPkPre (hv_code_sub_w (lo := 59) (len := 15) (by decide)) u1 hu1pc hobl_pre
    set u2 := hvSymPkPre.res.st.toState u1 (hvSymPkPre.res.pc.eval u1) with hu2
    have hu2pc : u2.pc = 0x1dfc#64 := by simp only [hu2, SymState.toState_pc, hvSymPkPre.res, E.eval]
    have hreg_pre : RegsPreserved hvLeafClob u1 u2 := SymState.regsPreserved hvPresPkPre u1 _
    have hmem_pre : MemEqOutside htWorkRanges u1 u2 := by
      apply memEqOutside_hbuf384_to_work
      intro addr had
      have hdisj := had (0x1000, 0x1180) (by simp)
      have h0 : addr ≠ 0x1000#64 := fun h => by subst h; simp at hdisj
      have h8 : addr ≠ 0x1008#64 := fun h => by subst h; simp at hdisj
      simp only [hu2, SymState.toState_getMem, hvSymPkPre.res, memEval, Addr.eval, E.eval]
      simp only [h8, h0, ↓reduceIte]
    have hmask_lt : nodesHiMask eps < 2 ^ 23 := by
      have := nodesHiMask_lt eps; rw [hlen] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hhtL.2)
    have hw0_eq : (((8#64 ||| (u1.getReg .x3 <<< 8#64)) ||| (u1.getReg .x18 <<< 12#64)) |||
        (u1.getReg .x26 <<< 24#64)) =
        BitVec.ofNat 64 (TAG_WOTS_PK + l.val * 2 ^ 8 + leaf * 2 ^ 12 + nodesHiMask eps * 2 ^ 24) := by
      rw [hu1_3, hu1_18, hu1_26]
      have h8  : (BitVec.ofNat 64 l.val <<< 8#64) = BitVec.ofNat 64 l.val <<< 8 := rfl
      have h12 : (BitVec.ofNat 64 leaf <<< 12#64) = BitVec.ofNat 64 leaf <<< 12 := rfl
      have h24 : (BitVec.ofNat 64 (nodesHiMask eps) <<< 24#64) = BitVec.ofNat 64 (nodesHiMask eps) <<< 24 := rfl
      rw [h8, h12, h24]
      rw [bv_or_shift_eq_add (a := 8) (b := l.val) (k := 8) (by decide) (by decide) (by have := l.isLt; omega)]
      rw [bv_or_shift_eq_add (a := 8 + l.val * 2 ^ 8) (b := leaf) (k := 12) (by have := l.isLt; omega) (by decide) (by omega)]
      rw [bv_or_shift_eq_add (a := 8 + l.val * 2 ^ 8 + leaf * 2 ^ 12) (b := nodesHiMask eps) (k := 24)
        (by have := l.isLt; omega) (by decide) (by omega)]
      unfold TAG_WOTS_PK; congr 1
    have hu2_hbuf0 : u2.getMem ADDR_HBUF =
        BitVec.ofNat 64 (TAG_WOTS_PK + l.val * 2 ^ 8 + leaf * 2 ^ 12 + nodesHiMask eps * 2 ^ 24) := by
      simp only [hu2, SymState.toState_getMem, hvSymPkPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
      split_ifs with h1
      · cases h1
      · exact hw0_eq
    have hu2_hbuf8 : u2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
      simp only [hu2, SymState.toState_getMem, hvSymPkPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      split_ifs with h1
      · exact hu1_9
      · exact absurd rfl h1
    have heb2 : EbufAt u2 eps := by
      intro j hj
      have h1 := heb1 j hj
      have hne_0 : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ 0x1000#64 := by
        intro h; have hto := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat] at hto
        simp at hto; omega
      have hne_0' : ADDR_EBUF + BitVec.ofNat 64 (16 * j) ≠ 0x1008#64 := by
        intro h; have hto := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat] at hto
        simp at hto; omega
      have hne_8 : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ 0x1000#64 := by
        intro h; have hto := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat] at hto
        simp at hto; omega
      have hne_8' : ADDR_EBUF + BitVec.ofNat 64 (16 * j + 8) ≠ 0x1008#64 := by
        intro h; have hto := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, show (ADDR_EBUF : Word).toNat = 0x1400 from rfl, BitVec.toNat_ofNat] at hto
        simp at hto; omega
      simp only [hu2, SymState.toState_getMem, hvSymPkPre.res, memEval, Addr.eval, E.eval]
      refine ⟨?_, ?_⟩
      · simp only [hne_0', hne_0, ↓reduceIte]; exact h1.1
      · simp only [hne_8', hne_8, ↓reduceIte]; exact h1.2
    have hu2_5  : u2.getReg .x5  = ADDR_HBUF := by
      simp only [hu2, SymState.toState_getReg, hvSymPkPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hu2_6  : u2.getReg .x6  = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
      simp only [hu2, SymState.toState_getReg, hvSymPkPre.res, RegFile.get, E.eval, ADDR_EBUF]; rfl
    have hu2_7  : u2.getReg .x7  = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * 0) := by
      simp only [hu2, SymState.toState_getReg, hvSymPkPre.res, RegFile.get, E.eval, ADDR_HBUF]; rfl
    have hu2_29 : u2.getReg .x29 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (16 * htL l.val) := by
      simp only [hu2, SymState.toState_getReg, hvSymPkPre.res, RegFile.get, E.eval, BinOp.eval,
        hu1_20, ADDR_HBUF]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      have hle : htL l.val ≤ 23 := hhtL.2
      rw [show BitVec.ofNat 64 (htL l.val) <<< ((4#64 : Word).toNat % 64) = BitVec.ofNat 64 (htL l.val) <<< 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have h16 : (2 : Nat) ^ (4 % 64) = 16 := rfl
      rw [h16]; omega
    obtain ⟨u3, hst_cp, hu3pc, hu3_7, hcp3, hreg_cp, hmem_cp⟩ :=
      hvPkCpLoop_spec l eps hlen (2 * htL l.val) 0 (Nat.zero_add _) (by omega) u2 hu2pc
        hu2_5 hu2_6 hu2_7 hu2_29 heb2 (fun j hj => by omega) rfl
    have hu3_5 : u3.getReg .x5 = ADDR_HBUF := (hreg_cp .x5 (by decide)).trans hu2_5
    have hu3_h0 : u3.getMem ADDR_HBUF =
        BitVec.ofNat 64 (TAG_WOTS_PK + l.val * 2 ^ 8 + leaf * 2 ^ 12 + nodesHiMask eps * 2 ^ 24) := by
      have hk := hmem_cp ADDR_HBUF (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        rw [show (ADDR_HBUF : Word).toNat = 0x1000 from rfl]; omega)
      exact hk.trans hu2_hbuf0
    have hu3_h8 : u3.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
      have hk := hmem_cp (ADDR_HBUF + 8#64) (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        rw [show (ADDR_HBUF + 8#64 : Word).toNat = 0x1008 from rfl]; omega)
      exact hk.trans hu2_hbuf8
    have hst_chk := symRun_sound hvSymZpChk (hv_code_sub_w (lo := 79) (len := 2) (by decide)) u3 hu3pc trivial
    set u4 := hvSymZpChk.res.st.toState u3 (hvSymZpChk.res.pc.eval u3) with hu4
    have hreg_chk : RegsPreserved [.x29] u3 u4 := SymState.regsPreserved hvPresZpChk u3 _
    have hmem_chk : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemZpChk u3 _
    have hu4_5 : u4.getReg .x5 = ADDR_HBUF := (hreg_chk .x5 (by decide)).trans hu3_5
    have hu4_29 : u4.getReg .x29 = 0x1180#64 := by
      simp only [hu4, SymState.toState_getReg, hvSymZpChk.res, RegFile.get, E.eval, BinOp.eval, hu3_5, ADDR_HBUF]; rfl
    have hu3_7_to : (u3.getReg .x7).toNat = 0x1010 + 16 * htL l.val := by
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [hu3_7, BitVec.toNat_add, show (ADDR_HBUF + 16#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
    have hpre_z : ∃ (u5 : MachineState) (st_pre cyc_pre : Nat),
        st_pre ≤ 4 * htL l.val + 155 ∧ cyc_pre ≤ 4 * htL l.val + 202 ∧
        Steps verifyImage u1 st_pre cyc_pre u5 ∧
        u5.pc = 0x1e24#64 ∧
        u5.getReg .x5 = ADDR_HBUF ∧
        (∀ k < 48, u5.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * k)) =
          if k = 0 then
            BitVec.ofNat 64 (TAG_WOTS_PK + l.val * 2 ^ 8 + leaf * 2 ^ 12 + nodesHiMask eps * 2 ^ 24)
          else if k = 1 then
            BitVec.ofNat 64 tree
          else
            let ci := (k - 2) / 2
            if ci < eps.length then
              let nd := eps.getD ci 0
              if (k - 2) % 2 = 0 then nodeLo0 nd else nodeLo1 nd
            else 0) ∧
        RegsPreserved hvLeafClob u1 u5 ∧
        MemEqOutside htWorkRanges u1 u5 := by
      have hmem_pre_cp : MemEqOutside htWorkRanges u1 u3 :=
        hmem_pre.trans (memEqOutside_hbuf384_to_work (memEqOutside_mono (fun x hx => by
          simp at hx; subst hx; exact ⟨(0x1000, 0x1180), by simp, by omega, le_rfl⟩) hmem_cp))
      have hreg_u_4 : RegsPreserved hvLeafClob u1 u4 :=
        (hreg_pre.trans (hreg_cp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (hreg_chk.mono (by decide)) (fun _ h => h) (fun _ h => h)
      by_cases hl3 : l.val = 3
      · have hL23 : htL l.val = 23 := by rw [hl3]; rfl
        have hult : BitVec.ult (u3.getReg .x7) (u3.getReg .x5 + 384#64) = false := by
          rw [BitVec.ult, hu3_7_to, hu3_5, show (ADDR_HBUF + 384#64 : Word).toNat = 0x1180 from rfl,
            hL23, decide_eq_false_iff_not]; omega
        have hu4pc : u4.pc = 0x1e24#64 := by
          simp only [hu4, SymState.toState_pc, hvSymZpChk.res, E.eval, CmpOp.eval, BinOp.eval, hult]
          rfl
        refine ⟨u4, _, _, by simp [hvSymPkPre.res, hvSymZpChk.res, hL23],
          by simp [hvSymPkPre.res, hvSymZpChk.res, hL23],
          (hst_pre.trans hst_cp).trans hst_chk, hu4pc, hu4_5, ?_, hreg_u_4,
          hmem_pre_cp.trans (fun a _ => hmem_chk a)⟩
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simp [BitVec.add_zero, hmem_chk, hu3_h0]
        · by_cases hk1 : k = 1
          · subst hk1; simp [hmem_chk, hu3_h8]
          · have hk2 : k - 2 < 2 * htL l.val := by omega
            have haddr : ADDR_HBUF + BitVec.ofNat 64 (8 * k) = 0x1010#64 + BitVec.ofNat 64 (8 * (k - 2)) := by
              apply BitVec.eq_of_toNat_eq
              have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
              rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_HBUF : Word).toNat = 0x1000 from rfl,
                show (0x1010#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
            rw [haddr, hmem_chk, hcp3 (k - 2) hk2]
            have hci : (k - 2) / 2 < eps.length := by omega
            simp [hk0, hk1, hci]
      · have hL22 : htL l.val ≤ 22 := by
          have : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by have := l.isLt; omega
          rcases this with h | h | h <;> (rw [h]; decide)
        have hult : BitVec.ult (u3.getReg .x7) (u3.getReg .x5 + 384#64) = true := by
          rw [BitVec.ult, hu3_7_to, hu3_5, show (ADDR_HBUF + 384#64 : Word).toNat = 0x1180 from rfl,
            decide_eq_true_eq]; omega
        have hu4pc : u4.pc = 0x1e18#64 := by
          simp only [hu4, SymState.toState_pc, hvSymZpChk.res, E.eval, CmpOp.eval, BinOp.eval, hult]
          rfl
        have hu4_7 : u4.getReg .x7 = (ADDR_HBUF + 16#64) + BitVec.ofNat 64 (8 * (2 * htL l.val)) := by
          rw [hreg_chk .x7 (by decide), hu3_7]; congr 2; omega
        obtain ⟨u5, hst_zp, hu5pc, hzp5, hreg_zp, hmem_zp⟩ :=
          hvZpLoop_spec (46 - 2 * htL l.val) (2 * htL l.val) (by omega) (by omega) u4 hu4pc hu4_7 hu4_29
        have hmem_zp_work : MemEqOutside htWorkRanges u4 u5 :=
          memEqOutside_hbuf384_to_work (memEqOutside_mono (fun x hx => by
            simp at hx; subst hx; exact ⟨(0x1000, 0x1180), by simp, by omega, le_rfl⟩) hmem_zp)
        refine ⟨u5, _, _, by simp [hvSymPkPre.res, hvSymZpChk.res]; omega,
          by simp [hvSymPkPre.res, hvSymZpChk.res]; omega,
          ((hst_pre.trans hst_cp).trans hst_chk).trans hst_zp, hu5pc,
          (hreg_zp .x5 (by decide)).trans hu4_5, ?_, hreg_u_4.trans (hreg_zp.mono (by decide)) (fun _ h => h) (fun _ h => h),
          (hmem_pre_cp.trans (fun a _ => hmem_chk a)).trans hmem_zp_work⟩
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          have hkeep := hmem_zp ADDR_HBUF (fun rng hr => by
            simp at hr; subst hr; rw [show (ADDR_HBUF : Word).toNat = 0x1000 from rfl]; omega)
          simp only [↓reduceIte]
          exact hkeep.trans ((hmem_chk _).trans hu3_h0)
        · by_cases hk1 : k = 1
          · subst hk1
            have hkeep := hmem_zp (ADDR_HBUF + 8#64) (fun rng hr => by
              simp at hr; subst hr; rw [show (ADDR_HBUF + 8#64 : Word).toNat = 0x1008 from rfl]; omega)
            simp only [Nat.one_ne_zero, ↓reduceIte]
            exact hkeep.trans ((hmem_chk _).trans hu3_h8)
          · by_cases hkm : k - 2 < 2 * htL l.val
            · have haddr : ADDR_HBUF + BitVec.ofNat 64 (8 * k) = 0x1010#64 + BitVec.ofNat 64 (8 * (k - 2)) := by
                apply BitVec.eq_of_toNat_eq
                have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
                rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_HBUF : Word).toNat = 0x1000 from rfl,
                  show (0x1010#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
              have hkeep := hmem_zp (0x1010#64 + BitVec.ofNat 64 (8 * (k - 2))) (fun rng hr => by
                simp at hr; subst hr
                have hto : (0x1010#64 + BitVec.ofNat 64 (8 * (k - 2))).toNat = 0x1010 + 8 * (k - 2) := by
                  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
                  rw [BitVec.toNat_add, show (0x1010#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat]; omega
                omega)
              rw [haddr, hkeep, hmem_chk, hcp3 (k - 2) hkm]
              have hci : (k - 2) / 2 < eps.length := by omega
              simp [hk0, hk1, hci]
            · have haddr : ADDR_HBUF + BitVec.ofNat 64 (8 * k) = 0x1010#64 + BitVec.ofNat 64 (8 * (k - 2)) := by
                apply BitVec.eq_of_toNat_eq
                have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
                rw [BitVec.toNat_add, BitVec.toNat_add, show (ADDR_HBUF : Word).toNat = 0x1000 from rfl,
                  show (0x1010#64 : Word).toNat = 0x1010 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
              rw [haddr, hzp5 (k - 2) (by omega) (by omega)]
              have hci : ¬((k - 2) / 2 < eps.length) := by omega
              simp [hk0, hk1, hci]
    obtain ⟨u5, st_pre, cyc_pre, hst_pre_le, hcyc_pre_le, hst_u5, hu5pc, hu5_5, hu5_buf, hreg_1_5, hmem_1_5⟩ := hpre_z
    -- [84..89): setup 6-block ECALL
    have hst84 := symRun_sound hvSymPkHash (hv_code_sub_w (lo := 84) (len := 5) (by decide)) u5 hu5pc trivial
    set u6 := hvSymPkHash.res.st.toState u5 (hvSymPkHash.res.pc.eval u5) with hu6
    have hu6pc : u6.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 89) := by
      simp only [hu6, SymState.toState_pc, hvSymPkHash.res, E.eval]
    have hreg84 : RegsPreserved hvLeafClob u5 u6 := SymState.regsPreserved hvPresPkHash u5 _
    have hmem84 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemPkHash u5 _
    have hf_ec : fetch verifyImage u6 = some (.base .ECALL) :=
      hv_ecall_at (idx := 89) (by decide) hv_w89 u6 hu6pc
    have hu6_5  : u6.getReg .x5  = 0#64 := by simp only [hu6, SymState.toState_getReg, hvSymPkHash.res, RegFile.get, E.eval]
    have hu6_10 : u6.getReg .x10 = ADDR_HBUF := by
      simp only [hu6, SymState.toState_getReg, hvSymPkHash.res, RegFile.get, E.eval, hu5_5]
    have hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by
      simp only [hu6, SymState.toState_getReg, hvSymPkHash.res, RegFile.get, E.eval]
    have hu6_12 : u6.getReg .x12 = ADDR_HOUT := by
      simp only [hu6, SymState.toState_getReg, hvSymPkHash.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid u6 = true :=
      hashArgumentsValid_of u6 ADDR_HBUF ADDR_HOUT 6 hu6_10 hu6_11 hu6_12 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    have hq_pk : hashInput u6 = wireWotsPk l.val tree leaf eps := by
      rw [hashInput_eq_mkQuery u6 ADDR_HBUF 6 (by decide) hu6_10 hu6_11 (by decide) (by decide)]
      unfold wireWotsPk
      change mkQuery 6 (by decide) _ = mkQuery 6 (by decide) _
      apply mkQuery_congr; intro k hk
      rw [hmem84]; exact hu5_buf k hk
    have hhash := SimRun.of_hash hf_ec hu6_5 hhv hq_pk
    have hpre_all : Steps verifyImage u1 (st_pre + 5) (cyc_pre + 5) u6 :=
      Steps.of_eq (hst_u5.trans hst84) (by simp [hvSymPkHash.res]) (by simp [hvSymPkHash.res])
    have hsim_hash : SimRun verifyImage u1 (HashSpec.query (wireWotsPk l.val tree leaf eps)) (st_pre + 6)
        (fun u7 ans c =>
          u7 = writeHash u6 ans ∧
          c = ⟨st_pre + 6, cyc_pre + 5 + ORACLE_QUERY_RISCV_CYCLES * 6, 6, 1⟩) := by
      refine (SimRun.steps_then hpre_all hhash).conseq (by omega) ?_
      rintro u7 ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      refine ⟨rfl, by simp [ExecCost.add, Wire.wireWotsPk_blocks]⟩
    have hrun : SimRun verifyImage u1
        (do let ans ← HashSpec.query (wireWotsPk l.val tree leaf eps); pure (merkleNodeOf ans))
        (st_pre + 24)
        (fun t leafNd c =>
          t.pc = 0x1e48#64 ∧
          t.getReg .x14 = nodeLo0 leafNd ∧
          t.getReg .x15 = nodeLo1 leafNd ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
          RegsPreserved hvLeafClob u1 t ∧
          MemEqOutside htWorkRanges u1 t ∧
          c.steps ≤ st_pre + 24 ∧
          c.cycles ≤ cyc_pre + 26 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
          c.blocks = 6 ∧
          c.calls = 1) := by
      refine hsim_hash.bind
        (ideal₂ := fun ans => pure (merkleNodeOf ans))
        (m₂ := 18)
        (P₂ := fun _ ans _ t leafNd c =>
          t.pc = 0x1e48#64 ∧
          leafNd = merkleNodeOf ans ∧
          t.getReg .x14 = nodeLo0 leafNd ∧
          t.getReg .x15 = nodeLo1 leafNd ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
          RegsPreserved hvLeafClob u1 t ∧
          MemEqOutside htWorkRanges u1 t ∧
          c = ⟨18, 21, 0, 0⟩) ?_ |>.conseq (by omega) ?_
      · rintro u7 ans _ ⟨rfl, _⟩ _
        have hu7pc : (writeHash u6 ans).pc = 0x1e3c#64 := by
          change u6.pc + 4#64 = 0x1e3c#64; rw [hu6pc]; rfl
        have hst90 := symRun_sound hvSymRedPre (hv_code_sub_w (lo := 90) (len := 2) (by decide)) (writeHash u6 ans) hu7pc trivial
        set u8 := hvSymRedPre.res.st.toState (writeHash u6 ans) (hvSymRedPre.res.pc.eval (writeHash u6 ans)) with hu8
        have hu8pc : u8.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 92) := by
          simp only [hu8, SymState.toState_pc, hvSymRedPre.res, E.eval]
        have hreg90 : RegsPreserved hvLeafClob (writeHash u6 ans) u8 := SymState.regsPreserved hvPresRedPre _ _
        have hmem90 : ∀ a, u8.getMem a = (writeHash u6 ans).getMem a := SymState.memEq_of_nil hvMemRedPre _ _
        have hwh := writeHash_getMem_eq u6 ans
        rw [hu6_12] at hwh
        have hm0  : u8.getMem ADDR_HOUT = ans.extractLsb' 0 64 := (hmem90 _).trans hwh.1
        have hm8  : u8.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := (hmem90 _).trans hwh.2.1
        have hm16 : u8.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := (hmem90 _).trans hwh.2.2.1
        have hu8_10 : u8.getReg .x10 = 120#64 := by simp only [hu8, SymState.toState_getReg, hvSymRedPre.res, RegFile.get, E.eval]
        have hu8_11 : u8.getReg .x11 = 134#64 := by simp only [hu8, SymState.toState_getReg, hvSymRedPre.res, RegFile.get, E.eval]
        obtain ⟨t, hst92, htpc, ht14, ht15, ht16, hreg92, hmem92⟩ :=
          call_houtRed_merkle (idx := 92) (by decide) hv_w92 hv_dec92 rfl u8 hu8pc ans hm0 hm8 hm16 hu8_10 hu8_11
        have hsteps_tail : Steps verifyImage (writeHash u6 ans) 18 21 t :=
          Steps.of_eq (hst90.trans hst92) (by simp [hvSymRedPre.res]) (by simp [hvSymRedPre.res])
        have hreg_u_t : RegsPreserved hvLeafClob u1 t :=
          (((hreg_1_5.trans hreg84 (fun _ h => h) (fun _ h => h)).trans
            (writeHash_regsPreserved hvLeafClob u6 ans) (fun _ h => h) (fun _ h => h)).trans
              hreg90 (fun _ h => h) (fun _ h => h)).trans (hreg92.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hmem_wh : MemEqOutside htWorkRanges u6 (writeHash u6 ans) := by
          apply memEqOutside_hout_to_work
          intro addr had
          have hdisj := had (0x1200, 0x1220) (by simp)
          have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
          exact writeHash_getMem_ne u6 ans addr
            (by rw [hu6_12]; exact hne _ _ (by rw [show (ADDR_HOUT : Word).toNat = 0x1200 from rfl]; omega))
            (by rw [hu6_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 8#64 : Word).toNat = 0x1208 from rfl]; omega))
            (by rw [hu6_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 16#64 : Word).toNat = 0x1210 from rfl]; omega))
            (by rw [hu6_12]; exact hne _ _ (by rw [show (ADDR_HOUT + 24#64 : Word).toNat = 0x1218 from rfl]; omega))
        have hmem_u_t : MemEqOutside htWorkRanges u1 t :=
          ((hmem_1_5.trans (fun a _ => hmem84 a)).trans hmem_wh).trans
            (fun a _ => (hmem92 a).trans (hmem90 a))
        refine (SimRun.of_steps_val (merkleNodeOf ans) hsteps_tail).conseq (by decide) ?_
        rintro t' nd' _ ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simpa using htpc, rfl, ht14, ht15, ht16, hreg_u_t, hmem_u_t, rfl⟩
      · rintro t leafNd _ ⟨u7, ans, c1, c2, ⟨rfl, rfl⟩, _,
            ⟨htpc, rfl, ht14, ht15, ht16, hreg_t, hmem_t, rfl⟩, _, rfl⟩ _
        refine ⟨htpc, ht14, ht15, ht16, hreg_t, hmem_t,
          by simp [ExecCost.add],
          by simp [ExecCost.add]; omega,
          by simp [ExecCost.add],
          by simp [ExecCost.add]⟩
    exact hrun.conseq (by omega) (fun t leafNd c ⟨hpc, h14, h15, h16, hreg, hmem, hst, hcyc, hblk, hcal⟩ _ =>
      ⟨hpc, h14, h15, h16, hreg, hmem, by omega, by omega, hblk, hcal⟩)
  · rintro t leafNd _ ⟨u1, eps, c1, c2, ⟨_, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
        ⟨hpc, h14, h15, h16, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨hpc, h14, h15, h16, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
      by simp [ExecCost.add]; omega,
      by simp only [ExecCost.add, Nat.add_mul] at hcyc1 ⊢
         rw [Nat.mul_comm ORACLE_QUERY_RISCV_CYCLES (wotsSumLocal l.val d)] at hcyc1; omega,
      by simp [ExecCost.add, hblk1, hblk2],
      by simp [ExecCost.add, hcal1, hcal2]⟩

/-! ============================================================================
    5. Merkle Auth Path Climb (`htVerAuth_spec`, `[97..143)`)
    ============================================================================ -/

private theorem hvAuthLoop_spec (l : Fin 4) (tree : Nat) (p : ParsedSig) :
    ∀ (rem k idx : Nat) (cur : Node),
      1 ≤ rem → k + rem = htHeight l.val → idx < 2 ^ 12 →
      ∀ (u : MachineState),
        u.pc = 0x1e58#64 →
        u.getReg .x3  = BitVec.ofNat 64 l.val →
        u.getReg .x9  = BitVec.ofNat 64 tree →
        u.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) →
        u.getReg .x21 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val) →
        u.getReg .x22 = BitVec.ofNat 64 k →
        u.getReg .x23 = BitVec.ofNat 64 idx →
        u.getReg .x14 = nodeLo0 cur →
        u.getReg .x15 = nodeLo1 cur →
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) →
        HtNarrAt u p →
        let hHash := if l.val < 3 then rem - 1 else rem
        SimRun verifyImage u (verifyAuthGoLocal l.val tree p rem k idx cur) (80 * rem)
          (fun t res c =>
            t.pc = 0x1f10#64 ∧
            (match res with
             | .inl lr  => l.val < 3 ∧ ChildAt t lr.1 lr.2
             | .inr raw => l.val = 3 ∧ HoutRawAt t raw) ∧
            RegsPreserved hvAuthClob u t ∧
            MemEqOutside htWorkRanges u t ∧
            c.steps ≤ 80 * rem ∧
            c.cycles ≤ 92 * rem + hHash * ORACLE_QUERY_RISCV_CYCLES ∧
            c.blocks = hHash ∧
            c.calls = hHash) := by
  have hH_bd : htHeight l.val ≤ 10 := by fin_cases l <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ _ h; omega
  | succ rem ih =>
    intro k idx cur _ hsum hidx u hpc hx3 hx9 hx20 hx21 hx22 hx23 hx14 hx15 hx16 hna
    have hk : k < htHeight l.val := by omega
    obtain ⟨hms, hna_slot⟩ := htNarr_auth_slot hna k hk
    let sib := p.merkle ⟨htMerkleBaseLocal l.val + k, hms⟩
    have hna_slot_bd : NARR_HT_AUTH_BASE l.val + k < 180 := by
      rcases l with ⟨lv, hlv⟩
      rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
        (unfold NARR_HT_AUTH_BASE htHeight at *; simp only at *; omega)
    -- [97..101): save cur to s8..s10, a0 = auth_base + k
    have hst97 := symRun_sound hvSymAuthSave (hv_code_sub_w (lo := 97) (len := 4) (by decide)) u hpc trivial
    set u1 := hvSymAuthSave.res.st.toState u (hvSymAuthSave.res.pc.eval u) with hu1
    have hu1pc : u1.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 101) := by
      simp only [hu1, SymState.toState_pc, hvSymAuthSave.res, E.eval]
    have hreg97 : RegsPreserved [.x5, .x6, .x10, .x24, .x25, .x26] u u1 := SymState.regsPreserved hvPresAuthSave u _
    have hmem97 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hvMemAuthSave u _
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val + k) := by
      simp only [hu1, SymState.toState_getReg, hvSymAuthSave.res, RegFile.get, E.eval, BinOp.eval, hx21, hx22]
      exact bv_ofNat_add _ _
    have hu1_24 : u1.getReg .x24 = nodeLo0 cur := by simp only [hu1, SymState.toState_getReg, hvSymAuthSave.res, RegFile.get, E.eval, hx14]
    have hu1_25 : u1.getReg .x25 = nodeLo1 cur := by simp only [hu1, SymState.toState_getReg, hvSymAuthSave.res, RegFile.get, E.eval, hx15]
    have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 (nodeHiBit cur) := by simp only [hu1, SymState.toState_getReg, hvSymAuthSave.res, RegFile.get, E.eval, hx16]
    have hna1 : NarrAt u1 (NARR_HT_AUTH_BASE l.val + k) sib :=
      ⟨(hmem97 _).trans hna_slot.1, (hmem97 _).trans hna_slot.2.1, (hmem97 _).trans hna_slot.2.2⟩
    -- 101: read_narr -> sib in x14..x16
    obtain ⟨u2, hst101, hu2pc, hu2_14, hu2_15, hu2_16, hreg101, hmem101⟩ :=
      call_readNarr (idx := 101) (by decide) hv_w101 hv_dec101 rfl u1 hu1pc
        (NARR_HT_AUTH_BASE l.val + k) hna_slot_bd sib hna1 hu1_10
    have hreg_u_2 : RegsPreserved hvAuthBodyClob u u2 :=
      (hreg97.mono (by decide)).trans (hreg101.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem_u_2 : ∀ a, u2.getMem a = u.getMem a := fun a => (hmem101 a).trans (hmem97 a)
    have hu2_3  : u2.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_u_2 .x3  (by decide)).trans hx3
    have hu2_9  : u2.getReg .x9  = BitVec.ofNat 64 tree  := (hreg_u_2 .x9  (by decide)).trans hx9
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) := (hreg_u_2 .x20 (by decide)).trans hx20
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val) := (hreg_u_2 .x21 (by decide)).trans hx21
    have hu2_22 : u2.getReg .x22 = BitVec.ofNat 64 k := (hreg_u_2 .x22 (by decide)).trans hx22
    have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 idx := (hreg_u_2 .x23 (by decide)).trans hx23
    have hu2_24 : u2.getReg .x24 = nodeLo0 cur := (hreg101 .x24 (by decide)).trans hu1_24
    have hu2_25 : u2.getReg .x25 = nodeLo1 cur := (hreg101 .x25 (by decide)).trans hu1_25
    have hu2_26 : u2.getReg .x26 = BitVec.ofNat 64 (nodeHiBit cur) := (hreg101 .x26 (by decide)).trans hu1_26
    -- Split: last iteration for l < 3 vs internal/top-layer hash iteration
    have hst102 := symRun_sound hvSymAuthChk0 (hv_code_sub_w (lo := 102) (len := 2) (by decide)) u2 hu2pc trivial
    set u3 := hvSymAuthChk0.res.st.toState u2 (hvSymAuthChk0.res.pc.eval u2) with hu3
    have hreg102 : RegsPreserved [.x5] u2 u3 := SymState.regsPreserved hvPresAuthChk0 u2 _
    have hmem102 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil hvMemAuthChk0 u2 _
    simp only [verifyAuthGoLocal, dif_pos hms]
    by_cases hbase : l.val < 3 ∧ rem = 0
    · rcases hbase with ⟨hl3, hrem0⟩
      subst hrem0
      rw [if_pos ⟨hl3, rfl⟩]
      have hk_last : BitVec.ofNat 64 k = BitVec.ofNat 64 (htHeight l.val) + 0xffffffffffffffff#64 := by
        have hpos_H : 1 ≤ htHeight l.val := by omega
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 from rfl]
        omega
      have hu3pc : u3.pc = 0x1e74#64 := by
        simp only [hu3, SymState.toState_pc, hvSymAuthChk0.res, E.eval, CmpOp.eval, BinOp.eval,
          hu2_22, hu2_20, hk_last, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hst104 := symRun_sound hvSymAuthChk1 (hv_code_sub_w (lo := 104) (len := 2) (by decide)) u3 hu3pc trivial
      set u4 := hvSymAuthChk1.res.st.toState u3 (hvSymAuthChk1.res.pc.eval u3) with hu4
      have hreg104 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved hvPresAuthChk1 u3 _
      have hmem104 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemAuthChk1 u3 _
      have hne3 : (BitVec.ofNat 64 l.val == 3#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (3#64 : Word).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
      have hu4pc : u4.pc = 0x1e7c#64 := by
        have hu3_3 : u3.getReg .x3 = BitVec.ofNat 64 l.val := (hreg102 .x3 (by decide)).trans hu2_3
        simp only [hu4, SymState.toState_pc, hvSymAuthChk1.res, E.eval, CmpOp.eval, hu3_3, hne3,
          Bool.false_eq_true, ↓reduceIte]
      have hst106 := symRun_sound hvSymAuthChild (hv_code_sub_w (lo := 106) (len := 7) (by decide)) u4 hu4pc trivial
      set u5 := hvSymAuthChild.res.st.toState u4 (hvSymAuthChild.res.pc.eval u4) with hu5
      have hu5pc : u5.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 113) := by
        simp only [hu5, SymState.toState_pc, hvSymAuthChild.res, E.eval]
      have hreg106 : RegsPreserved [.x10, .x14, .x15, .x16, .x28, .x29, .x30] u4 u5 := SymState.regsPreserved hvPresAuthChild u4 _
      have hmem106 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil hvMemAuthChild u4 _
      have hreg_2_4 : RegsPreserved [.x5, .x6] u2 u4 :=
        (hreg102.mono (by decide)).trans (hreg104.mono (by decide)) (fun _ h => h) (fun _ h => h)
      let isRight := decide (idx % 2 ≠ 0)
      have hu5_10 : u5.getReg .x10 = if isRight then 1#64 else 0#64 := by
        have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 idx := (hreg_2_4 .x23 (by decide)).trans hu2_23
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval, BinOp.eval, hu4_23]
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        rw [bv_and1_ofNat (by omega)]
        by_cases h : idx % 2 = 0 <;> simp [isRight, h]
      have hu5_14 : u5.getReg .x14 = nodeLo0 cur := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x24 (by decide)).trans hu2_24
      have hu5_15 : u5.getReg .x15 = nodeLo1 cur := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x25 (by decide)).trans hu2_25
      have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x26 (by decide)).trans hu2_26
      have hu5_28 : u5.getReg .x28 = nodeLo0 sib := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x14 (by decide)).trans hu2_14
      have hu5_29 : u5.getReg .x29 = nodeLo1 sib := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x15 (by decide)).trans hu2_15
      have hu5_30 : u5.getReg .x30 = BitVec.ofNat 64 (nodeHiBit sib) := by
        simp only [hu5, SymState.toState_getReg, hvSymAuthChild.res, RegFile.get, E.eval]
        exact (hreg_2_4 .x16 (by decide)).trans hu2_16
      obtain ⟨u6, hst113, hu6pc, hch6, hreg113, hmem113⟩ :=
        call_storeChild (idx := 113) (by decide) hv_w113 hv_dec113 rfl u5 hu5pc cur sib isRight
          hu5_10 hu5_14 hu5_15 hu5_16 hu5_28 hu5_29 hu5_30
      have hst114 := symRun_sound hvSymAuthDoneJ (hv_code_sub_w (lo := 114) (len := 1) (by decide)) u6
        (by simpa using hu6pc) trivial
      set t := hvSymAuthDoneJ.res.st.toState u6 (hvSymAuthDoneJ.res.pc.eval u6) with ht_def
      have htpc : t.pc = 0x1f10#64 := by simp only [ht_def, SymState.toState_pc, hvSymAuthDoneJ.res, E.eval]
      have hmem114 : ∀ a, t.getMem a = u6.getMem a := SymState.memEq_of_nil hvMemAuthDoneJ u6 _
      have hreg_all : RegsPreserved hvAuthClob u t :=
        (hreg_u_2.mono (by decide)).trans (hreg_2_4.mono (by decide)) (fun _ h => h) (fun _ h => h)
          |>.trans (hreg106.mono (by decide)) (fun _ h => h) (fun _ h => h)
          |>.trans (hreg113.mono (by decide)) (fun _ h => h) (fun _ h => h)
          |>.trans ((SymState.regsPreserved hvPresAuthDoneJ u6 _).mono (by simp)) (fun _ h => h) (fun _ h => h)
      have hmem_u_5 : MemEqOutside htWorkRanges u u5 := fun a _ =>
        (hmem106 a).trans ((hmem104 a).trans ((hmem102 a).trans (hmem_u_2 a)))
      have hmem_u_6 : MemEqOutside htWorkRanges u u6 :=
        hmem_u_5.trans (memEqOutside_child_to_work hmem113)
      have hmem_all : MemEqOutside htWorkRanges u t :=
        hmem_u_6.trans (fun a _ => hmem114 a)
      have hch_res : ChildAt t (if idx % 2 = 0 then (cur, sib) else (sib, cur)).1
          (if idx % 2 = 0 then (cur, sib) else (sib, cur)).2 := by
        have hch_t : ChildAt t (if isRight then sib else cur) (if isRight then cur else sib) :=
          ⟨⟨(hmem114 _).trans hch6.1.1, (hmem114 _).trans hch6.1.2.1, (hmem114 _).trans hch6.1.2.2⟩,
           ⟨(hmem114 _).trans hch6.2.1, (hmem114 _).trans hch6.2.2.1, (hmem114 _).trans hch6.2.2.2⟩⟩
        by_cases h : idx % 2 = 0 <;> simp [isRight, h] at hch_t ⊢ <;> exact hch_t
      have htot : Steps verifyImage u 35 35 t :=
        Steps.of_eq ((((((hst97.trans hst101).trans hst102).trans hst104).trans hst106).trans hst113).trans hst114)
          (by simp [hvSymAuthSave.res, hvSymAuthChk0.res, hvSymAuthChk1.res, hvSymAuthChild.res, hvSymAuthDoneJ.res])
          (by simp [hvSymAuthSave.res, hvSymAuthChk0.res, hvSymAuthChk1.res, hvSymAuthChild.res, hvSymAuthDoneJ.res])
      refine (SimRun.of_steps_val (Sum.inl (if idx % 2 = 0 then (cur, sib) else (sib, cur))) htot).conseq (by omega) ?_
      rintro t' res _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, ⟨hl3, hch_res⟩, hreg_all, hmem_all, by omega, by simp [hl3], by simp [hl3], by simp [hl3]⟩
    · -- Branch B: merge & hash_pair
      rw [if_neg hbase]
      have hchk_merge : ∃ (u4 : MachineState) (st_c cyc_c : Nat),
          st_c ≤ 4 ∧ cyc_c ≤ 6 ∧
          Steps verifyImage u2 st_c cyc_c u4 ∧
          u4.pc = 0x1ea0#64 ∧
          RegsPreserved [.x5, .x6] u2 u4 ∧
          (∀ a, u4.getMem a = u2.getMem a) := by
        by_cases hk_eq : k = htHeight l.val - 1
        · have hl3 : l.val = 3 := by have := l.isLt; omega
          have hrem0 : rem = 0 := by omega
          have hk_last : BitVec.ofNat 64 k = BitVec.ofNat 64 (htHeight l.val) + 0xffffffffffffffff#64 := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              show (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 from rfl]; omega
          have hu3pc : u3.pc = 0x1e74#64 := by
            simp only [hu3, SymState.toState_pc, hvSymAuthChk0.res, E.eval, CmpOp.eval, BinOp.eval,
              hu2_22, hu2_20, hk_last, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hst104 := symRun_sound hvSymAuthChk1 (hv_code_sub_w (lo := 104) (len := 2) (by decide)) u3 hu3pc trivial
          set u4 := hvSymAuthChk1.res.st.toState u3 (hvSymAuthChk1.res.pc.eval u3) with hu4
          have hu4pc : u4.pc = 0x1ea0#64 := by
            have hu3_3 : u3.getReg .x3 = BitVec.ofNat 64 l.val := (hreg102 .x3 (by decide)).trans hu2_3
            simp only [hu4, SymState.toState_pc, hvSymAuthChk1.res, E.eval, CmpOp.eval, hu3_3, hl3]
            rfl
          refine ⟨u4, _, _, by simp [hvSymAuthChk0.res, hvSymAuthChk1.res],
            by simp [hvSymAuthChk0.res, hvSymAuthChk1.res], hst102.trans hst104, hu4pc,
            (hreg102.mono (by decide)).trans ((SymState.regsPreserved hvPresAuthChk1 u3 _).mono (by decide)) (fun _ h => h) (fun _ h => h),
            fun a => (SymState.memEq_of_nil hvMemAuthChk1 u3 _ a).trans (hmem102 a)⟩
        · have hk_ne : (BitVec.ofNat 64 k != BitVec.ofNat 64 (htHeight l.val) + 0xffffffffffffffff#64) = true := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            have hneg : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
            rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
              Nat.mod_eq_of_lt (by omega : k < 18446744073709551616),
              Nat.mod_eq_of_lt (by omega : htHeight l.val < 18446744073709551616),
              Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ htHeight l.val + 18446744073709551615),
              Nat.mod_eq_of_lt (by omega : htHeight l.val + 18446744073709551615 - 18446744073709551616 < 18446744073709551616)] at this
            omega
          have hu3pc : u3.pc = 0x1ea0#64 := by
            simp only [hu3, SymState.toState_pc, hvSymAuthChk0.res, E.eval, CmpOp.eval, BinOp.eval,
              hu2_22, hu2_20, hk_ne, ↓reduceIte]
          exact ⟨u3, _, _, by simp [hvSymAuthChk0.res], by simp [hvSymAuthChk0.res],
            hst102, hu3pc, hreg102.mono (by decide), hmem102⟩
      obtain ⟨u4, st_c, cyc_c, hst_c_le, hcyc_c_le, hst_c, hu4pc, hreg_2_4, hmem_2_4⟩ := hchk_merge
      have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 idx := (hreg_2_4 .x23 (by decide)).trans hu2_23
      have hu4_24 : u4.getReg .x24 = nodeLo0 cur := (hreg_2_4 .x24 (by decide)).trans hu2_24
      have hu4_25 : u4.getReg .x25 = nodeLo1 cur := (hreg_2_4 .x25 (by decide)).trans hu2_25
      have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit cur) := (hreg_2_4 .x26 (by decide)).trans hu2_26
      have hu4_14 : u4.getReg .x14 = nodeLo0 sib := (hreg_2_4 .x14 (by decide)).trans hu2_14
      have hu4_15 : u4.getReg .x15 = nodeLo1 sib := (hreg_2_4 .x15 (by decide)).trans hu2_15
      have hu4_16 : u4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := (hreg_2_4 .x16 (by decide)).trans hu2_16
      -- Merge branch [115..127) -> 0x1ed0
      let pair := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      have hmerge : ∃ (u5 : MachineState) (st_m cyc_m : Nat),
          st_m ≤ 9 ∧ cyc_m ≤ 11 ∧
          Steps verifyImage u4 st_m cyc_m u5 ∧
          u5.pc = 0x1ed0#64 ∧
          u5.getReg .x14 = nodeLo0 pair.1 ∧ u5.getReg .x15 = nodeLo1 pair.1 ∧ u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit pair.1) ∧
          u5.getReg .x28 = nodeLo0 pair.2 ∧ u5.getReg .x29 = nodeLo1 pair.2 ∧ u5.getReg .x30 = BitVec.ofNat 64 (nodeHiBit pair.2) ∧
          RegsPreserved hvAuthBodyClob u4 u5 ∧
          (∀ a, u5.getMem a = u4.getMem a) := by
        have hst115 := symRun_sound hvSymMergeBr (hv_code_sub_w (lo := 115) (len := 2) (by decide)) u4 hu4pc trivial
        set v5 := hvSymMergeBr.res.st.toState u4 (hvSymMergeBr.res.pc.eval u4) with hv5
        have hreg115 : RegsPreserved [.x5] u4 v5 := SymState.regsPreserved hvPresMergeBr u4 _
        have hmem115 : ∀ a, v5.getMem a = u4.getMem a := SymState.memEq_of_nil hvMemMergeBr u4 _
        by_cases he : idx % 2 = 0
        · have hv5pc : v5.pc = 0x1ea8#64 := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            simp only [hv5, SymState.toState_pc, hvSymMergeBr.res, E.eval, CmpOp.eval, BinOp.eval,
              hu4_23, bv_and1_ofNat (n := idx) (by omega), he, ↓reduceIte,
              bne_self_eq_false, Bool.false_eq_true]
          have hst117 := symRun_sound hvSymMergeEven (hv_code_sub_w (lo := 117) (len := 7) (by decide)) v5 hv5pc trivial
          set u5 := hvSymMergeEven.res.st.toState v5 (hvSymMergeEven.res.pc.eval v5) with hu5
          have hu5pc : u5.pc = 0x1ed0#64 := by simp only [hu5, SymState.toState_pc, hvSymMergeEven.res, E.eval]
          have hreg117 : RegsPreserved [.x14, .x15, .x16, .x28, .x29, .x30] v5 u5 := SymState.regsPreserved hvPresMergeEven v5 _
          have hmem117 : ∀ a, u5.getMem a = v5.getMem a := SymState.memEq_of_nil hvMemMergeEven v5 _
          refine ⟨u5, _, _, by simp [hvSymMergeBr.res, hvSymMergeEven.res],
            by simp [hvSymMergeBr.res, hvSymMergeEven.res], hst115.trans hst117, hu5pc, ?_, ?_, ?_, ?_, ?_, ?_,
            (hreg115.mono (by decide)).trans (hreg117.mono (by decide)) (fun _ h => h) (fun _ h => h), fun a => (hmem117 a).trans (hmem115 a)⟩
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x24 (by decide)).trans hu4_24
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x25 (by decide)).trans hu4_25
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x26 (by decide)).trans hu4_26
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x14 (by decide)).trans hu4_14
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x15 (by decide)).trans hu4_15
          · simp only [pair, if_pos he, hu5, SymState.toState_getReg, hvSymMergeEven.res, RegFile.get, E.eval]
            exact (hreg115 .x16 (by decide)).trans hu4_16
        · have hv5pc : v5.pc = 0x1ec4#64 := by
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            simp only [hv5, SymState.toState_pc, hvSymMergeBr.res, E.eval, CmpOp.eval, BinOp.eval,
              hu4_23, bv_and1_ofNat (n := idx) (by omega), he, show (1#64 != 0#64) = true from rfl, ↓reduceIte]
          have hst124 := symRun_sound hvSymMergeOdd (hv_code_sub_w (lo := 124) (len := 3) (by decide)) v5 hv5pc trivial
          set u5 := hvSymMergeOdd.res.st.toState v5 (hvSymMergeOdd.res.pc.eval v5) with hu5
          have hu5pc : u5.pc = 0x1ed0#64 := by simp only [hu5, SymState.toState_pc, hvSymMergeOdd.res, E.eval]
          have hreg124 : RegsPreserved [.x28, .x29, .x30] v5 u5 := SymState.regsPreserved hvPresMergeOdd v5 _
          have hmem124 : ∀ a, u5.getMem a = v5.getMem a := SymState.memEq_of_nil hvMemMergeOdd v5 _
          have hreg_br : RegsPreserved [.x5, .x28, .x29, .x30] u4 u5 :=
            (hreg115.mono (by decide)).trans (hreg124.mono (by decide)) (fun _ h => h) (fun _ h => h)
          refine ⟨u5, _, _, by simp [hvSymMergeBr.res, hvSymMergeOdd.res],
            by simp [hvSymMergeBr.res, hvSymMergeOdd.res], hst115.trans hst124, hu5pc, ?_, ?_, ?_, ?_, ?_, ?_,
            hreg_br.mono (by decide), fun a => (hmem124 a).trans (hmem115 a)⟩
          · simp only [pair, if_neg he]; exact (hreg_br .x14 (by decide)).trans hu4_14
          · simp only [pair, if_neg he]; exact (hreg_br .x15 (by decide)).trans hu4_15
          · simp only [pair, if_neg he]; exact (hreg_br .x16 (by decide)).trans hu4_16
          · simp only [pair, if_neg he, hu5, SymState.toState_getReg, hvSymMergeOdd.res, RegFile.get, E.eval]
            exact (hreg115 .x24 (by decide)).trans hu4_24
          · simp only [pair, if_neg he, hu5, SymState.toState_getReg, hvSymMergeOdd.res, RegFile.get, E.eval]
            exact (hreg115 .x25 (by decide)).trans hu4_25
          · simp only [pair, if_neg he, hu5, SymState.toState_getReg, hvSymMergeOdd.res, RegFile.get, E.eval]
            exact (hreg115 .x26 (by decide)).trans hu4_26
      obtain ⟨u5, st_m, cyc_m, hst_m_le, hcyc_m_le, hst_m, hu5pc,
        hu5_14, hu5_15, hu5_16, hu5_28, hu5_29, hu5_30, hreg_4_5, hmem_4_5⟩ := hmerge
      -- [127..136): prepare hash_pair args
      have hst127 := symRun_sound hvSymHashPre (hv_code_sub_w (lo := 127) (len := 9) (by decide)) u5 hu5pc trivial
      set u6 := hvSymHashPre.res.st.toState u5 (hvSymHashPre.res.pc.eval u5) with hu6
      have hu6pc : u6.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 136) := by
        simp only [hu6, SymState.toState_pc, hvSymHashPre.res, E.eval]
      have hreg127 : RegsPreserved [.x5, .x10, .x11, .x23] u5 u6 := SymState.regsPreserved hvPresHashPre u5 _
      have hmem127 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemHashPre u5 _
      have hreg_u_5 : RegsPreserved hvAuthBodyClob u u5 :=
        (hreg_u_2.trans (hreg_2_4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans hreg_4_5 (fun _ h => h) (fun _ h => h)
      have hreg_u_6 : RegsPreserved hvAuthNo22Clob u u6 :=
        (hreg_u_5.mono (by decide)).trans (hreg127.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hu5_3  : u5.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_u_5 .x3  (by decide)).trans hx3
      have hu5_9  : u5.getReg .x9  = BitVec.ofNat 64 tree  := (hreg_u_5 .x9  (by decide)).trans hx9
      have hu5_22 : u5.getReg .x22 = BitVec.ofNat 64 k := (hreg_u_5 .x22 (by decide)).trans hx22
      have hu5_23 : u5.getReg .x23 = BitVec.ofNat 64 idx := (hreg_u_5 .x23 (by decide)).trans hx23
      let w0Base := TAG_HT_NODE + l.val * 2 ^ 8 + k * 2 ^ 12 + (idx / 2) * 2 ^ 16
      have hw0_lt : w0Base < 2 ^ 40 := by
        have : TAG_HT_NODE = 9 := rfl
        have := l.isLt; dsimp only [w0Base]; omega
      have hu6_10 : u6.getReg .x10 = BitVec.ofNat 64 w0Base := by
        simp only [hu6, SymState.toState_getReg, hvSymHashPre.res, RegFile.get, E.eval, BinOp.eval,
          hu5_3, hu5_22, hu5_23]
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        have hshr : ((1#64 : Word).toNat % 64) = 1 := rfl
        have hp8  : (2 : Nat) ^ 8 = 256 := rfl
        have hp12 : (2 : Nat) ^ 12 = 4096 := rfl
        have hp16 : (2 : Nat) ^ 16 = 65536 := rfl
        have hp40 : (2 : Nat) ^ 40 = 1099511627776 := rfl
        have h8  : ((8#64 : Word).toNat % 64) = 8 := rfl
        have h12 : ((12#64 : Word).toNat % 64) = 12 := rfl
        have h16 : ((16#64 : Word).toNat % 64) = 16 := rfl
        rw [hshr, h8, h12, h16]
        rw [show (BitVec.ofNat 64 idx >>> 1) = BitVec.ofNat 64 (idx / 2) from bv_ofNat_shr (by omega)]
        rw [bv_or_shift_eq_add (a := 9) (b := l.val) (k := 8) (by decide) (by decide) (by have := l.isLt; omega)]
        rw [bv_or_shift_eq_add (a := 9 + l.val * 2 ^ 8) (b := k) (k := 12) (by have := l.isLt; omega) (by decide) (by omega)]
        rw [bv_or_shift_eq_add (a := 9 + l.val * 2 ^ 8 + k * 2 ^ 12) (b := idx / 2) (k := 16)
          (by have := l.isLt; omega) (by decide) (by omega)]
        dsimp only [w0Base]; unfold TAG_HT_NODE; simp only [Nat.add_assoc]
      have hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 tree := by
        simp only [hu6, SymState.toState_getReg, hvSymHashPre.res, RegFile.get, E.eval, hu5_9]
      have hu6_14 : u6.getReg .x14 = nodeLo0 pair.1 := (hreg127 .x14 (by decide)).trans hu5_14
      have hu6_15 : u6.getReg .x15 = nodeLo1 pair.1 := (hreg127 .x15 (by decide)).trans hu5_15
      have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit pair.1) := (hreg127 .x16 (by decide)).trans hu5_16
      have hu6_28 : u6.getReg .x28 = nodeLo0 pair.2 := (hreg127 .x28 (by decide)).trans hu5_28
      have hu6_29 : u6.getReg .x29 = nodeLo1 pair.2 := (hreg127 .x29 (by decide)).trans hu5_29
      have hu6_30 : u6.getReg .x30 = BitVec.ofNat 64 (nodeHiBit pair.2) := (hreg127 .x30 (by decide)).trans hu5_30
      have hpre_hp : Steps verifyImage u (4 + 8 + st_c + st_m + 9) (4 + 8 + cyc_c + cyc_m + 9) u6 :=
        Steps.of_eq (((((hst97.trans hst101).trans hst_c).trans hst_m).trans hst127))
          (by simp [hvSymAuthSave.res, hvSymHashPre.res])
          (by simp [hvSymAuthSave.res, hvSymHashPre.res])
      have hmem_u_6 : ∀ a, u6.getMem a = u.getMem a := fun a =>
        (hmem127 a).trans ((hmem_4_5 a).trans ((hmem_2_4 a).trans (hmem_u_2 a)))
      have hhp := call_hashPair (idx := 136) (by decide) hv_w136 hv_dec136 rfl u6 hu6pc
        w0Base tree hw0_lt pair.1 pair.2 hu6_10 hu6_11 hu6_14 hu6_15 hu6_16 hu6_28 hu6_29 hu6_30
      have hq_eq : pairQuery w0Base tree pair.1 pair.2 = wireHtNode l.val tree k (idx / 2) pair.1 pair.2 := by
        unfold pairQuery wireHtNode
        change mkQuery 1 (by decide) _ = mkQuery 1 (by decide) _
        apply mkQuery_congr; intro j hj
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w0Base, Nat.add_assoc]
      rw [hq_eq] at hhp
      have hsim_hp := SimRun.steps_then hpre_hp hhp
      have hsim_end := hsim_hp.then_steps (f := fun u7 => hvSymAuthEnd.res.st.toState u7 (hvSymAuthEnd.res.pc.eval u7))
        (k := 2) (cyc := 2) ?_
      · by_cases hrem0 : rem = 0
        · subst hrem0
          have hl3 : l.val = 3 := by have := l.isLt; omega
          have hif_pos : ∀ (q) (f : BitVec 256 → OracleComp HashSpec ((Node × Node) ⊕ BitVec 256)),
              (do let ans ← (HashSpec.query q : OracleComp HashSpec (BitVec 256))
                  if l.val = 3 ∧ 0 = 0 then pure (Sum.inr ans : (Node × Node) ⊕ BitVec 256) else f ans) =
              (Sum.inr : BitVec 256 → (Node × Node) ⊕ BitVec 256) <$> (HashSpec.query q : OracleComp HashSpec (BitVec 256)) := by
            intro q f; rw [map_eq_bind_pure_comp]; congr 1; funext ans; exact if_pos ⟨hl3, rfl⟩
          have hsib_eq : (if h : htMerkleBaseLocal l.val + k < MERKLE_SLOTS then p.merkle ⟨htMerkleBaseLocal l.val + k, h⟩ else 0) = sib :=
            dif_pos hms
          rw [hif_pos, hsib_eq]
          dsimp only [pair] at hsim_end
          refine (hsim_end.map Sum.inr).conseq (by omega) ?_
          rintro t _ _ ⟨ans, ⟨u7, c1, ⟨c', ⟨hu7pc, hraw7, hreg_6_7, hmem_6_7, rfl⟩, _, rfl⟩, _, ht_eq, rfl⟩, rfl⟩ _
          have hreg_7_t : RegsPreserved [.x22] u7 t := ht_eq ▸ SymState.regsPreserved hvPresAuthEnd u7 _
          have hmem_7_t : ∀ a, t.getMem a = u7.getMem a := ht_eq ▸ SymState.memEq_of_nil hvMemAuthEnd u7 _
          have hreg_u_7 : RegsPreserved hvAuthNo22Clob u u7 :=
            hreg_u_6.trans hreg_6_7 (by decide) (by decide)
          have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) := (hreg_u_7 .x20 (by decide)).trans hx20
          have hu7_22 : u7.getReg .x22 = BitVec.ofNat 64 k := (hreg_u_7 .x22 (by decide)).trans hx22
          have htpc : t.pc = 0x1f10#64 := by
            have hult : BitVec.ult (u7.getReg .x22 + 1#64) (u7.getReg .x20) = false := by
              have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
              rw [hu7_22, hu7_20, BitVec.ult, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
                Nat.mod_eq_of_lt (by omega : k < 18446744073709551616),
                Nat.mod_eq_of_lt (by omega : k + 1 < 18446744073709551616),
                Nat.mod_eq_of_lt (by omega : htHeight l.val < 18446744073709551616),
                decide_eq_false_iff_not]; omega
            rw [ht_eq]; simp only [SymState.toState_pc, hvSymAuthEnd.res, E.eval, CmpOp.eval, BinOp.eval, hult]; rfl
          have hraw_t : HoutRawAt t ans :=
            ⟨(hmem_7_t _).trans hraw7.1, (hmem_7_t _).trans hraw7.2.1,
             (hmem_7_t _).trans hraw7.2.2.1, (hmem_7_t _).trans hraw7.2.2.2⟩
          have hmem_all : MemEqOutside htWorkRanges u t :=
            (show MemEqOutside htWorkRanges u u6 from fun a _ => hmem_u_6 a).trans
              ((memEqOutside_buf_to_work hmem_6_7).trans (fun a _ => hmem_7_t a))
          refine ⟨htpc, ⟨hl3, hraw_t⟩, hreg_u_7.trans hreg_7_t (by decide) (by decide), hmem_all,
            by simp [ExecCost.add]; omega,
            by simp [ExecCost.add, hl3]; omega,
            by simp [ExecCost.add, hl3],
            by simp [ExecCost.add, hl3]⟩
        · have hrem_pos : 1 ≤ rem := by omega
          have hne_end : ¬(l.val = 3 ∧ rem = 0) := fun h => hrem0 h.2
          have hif_neg : ∀ (q) (f : BitVec 256 → OracleComp HashSpec ((Node × Node) ⊕ BitVec 256)),
              (do let ans ← (HashSpec.query q : OracleComp HashSpec (BitVec 256))
                  if l.val = 3 ∧ rem = 0 then pure (Sum.inr ans : (Node × Node) ⊕ BitVec 256) else f ans) =
              ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) := by
            intro q f; congr 1; funext ans; exact if_neg hne_end
          have hsib_eq : (if h : htMerkleBaseLocal l.val + k < MERKLE_SLOTS then p.merkle ⟨htMerkleBaseLocal l.val + k, h⟩ else 0) = sib :=
            dif_pos hms
          rw [hif_neg, hsib_eq]
          dsimp only [pair] at hsim_end
          refine (hsim_end.bind
            (ideal₂ := fun ans => verifyAuthGoLocal l.val tree p rem (k + 1) (idx / 2) (merkleNodeOf ans))
            (m₂ := 19 + 80 * rem)
            (P₂ := fun u8 _ _ t res c =>
              t.pc = 0x1f10#64 ∧
              (match res with
               | .inl lr  => l.val < 3 ∧ ChildAt t lr.1 lr.2
               | .inr raw => l.val = 3 ∧ HoutRawAt t raw) ∧
              RegsPreserved hvAuthClob u t ∧
              MemEqOutside htWorkRanges u t ∧
              c.steps ≤ 19 + 80 * rem ∧
              c.cycles ≤ 22 + 92 * rem + (if l.val < 3 then rem - 1 else rem) * ORACLE_QUERY_RISCV_CYCLES ∧
              c.blocks = (if l.val < 3 then rem - 1 else rem) ∧
              c.calls = (if l.val < 3 then rem - 1 else rem)) ?_).conseq (by omega) ?_
          · rintro u8 ans _ ⟨u7, c1, ⟨c', ⟨hu7pc, hraw7, hreg_6_7, hmem_6_7, rfl⟩, _, rfl⟩, _, hu8_eq, rfl⟩ _
            have hreg_7_8 : RegsPreserved [.x22] u7 u8 := hu8_eq ▸ SymState.regsPreserved hvPresAuthEnd u7 _
            have hmem_7_8 : ∀ a, u8.getMem a = u7.getMem a := hu8_eq ▸ SymState.memEq_of_nil hvMemAuthEnd u7 _
            have hreg_u_7 : RegsPreserved hvAuthNo22Clob u u7 :=
              hreg_u_6.trans hreg_6_7 (by decide) (by decide)
            have hreg_u_8 : RegsPreserved hvAuthClob u u8 :=
              hreg_u_7.trans hreg_7_8 (by decide) (by decide)
            have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) := (hreg_u_7 .x20 (by decide)).trans hx20
            have hu7_22 : u7.getReg .x22 = BitVec.ofNat 64 k := (hreg_u_7 .x22 (by decide)).trans hx22
            have hu8pc : u8.pc = 0x1f00#64 := by
              have hult : BitVec.ult (u7.getReg .x22 + 1#64) (u7.getReg .x20) = true := by
                have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
                rw [hu7_22, hu7_20, BitVec.ult, BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl,
                  BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
                  Nat.mod_eq_of_lt (by omega : k < 18446744073709551616),
                  Nat.mod_eq_of_lt (by omega : k + 1 < 18446744073709551616),
                  Nat.mod_eq_of_lt (by omega : htHeight l.val < 18446744073709551616),
                  decide_eq_true_eq]; omega
              rw [hu8_eq]; simp only [SymState.toState_pc, hvSymAuthEnd.res, E.eval, CmpOp.eval, BinOp.eval, hult]; rfl
            have hst139 := symRun_sound hvSymAuthRedPre (hv_code_sub_w (lo := 139) (len := 2) (by decide)) u8 hu8pc trivial
            set u9 := hvSymAuthRedPre.res.st.toState u8 (hvSymAuthRedPre.res.pc.eval u8) with hu9
            have hu9pc : u9.pc = BitVec.ofNat 64 (0x1cd4 + 4 * 141) := by
              simp only [hu9, SymState.toState_pc, hvSymAuthRedPre.res, E.eval]
            have hreg139 : RegsPreserved [.x10, .x11] u8 u9 := SymState.regsPreserved hvPresAuthRedPre u8 _
            have hmem139 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil hvMemAuthRedPre u8 _
            have hm0  : u9.getMem ADDR_HOUT = ans.extractLsb' 0 64 := (hmem139 _).trans ((hmem_7_8 _).trans hraw7.1)
            have hm8  : u9.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := (hmem139 _).trans ((hmem_7_8 _).trans hraw7.2.1)
            have hm16 : u9.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := (hmem139 _).trans ((hmem_7_8 _).trans hraw7.2.2.1)
            have hu9_10 : u9.getReg .x10 = 120#64 := by simp only [hu9, SymState.toState_getReg, hvSymAuthRedPre.res, RegFile.get, E.eval]
            have hu9_11 : u9.getReg .x11 = 134#64 := by simp only [hu9, SymState.toState_getReg, hvSymAuthRedPre.res, RegFile.get, E.eval]
            obtain ⟨u10, hst141, hu10pc, hu10_14, hu10_15, hu10_16, hreg141, hmem141⟩ :=
              call_houtRed_merkle (idx := 141) (by decide) hv_w141 hv_dec141 rfl u9 hu9pc ans hm0 hm8 hm16 hu9_10 hu9_11
            have hst142 := symRun_sound hvSymAuthJ (hv_code_sub_w (lo := 142) (len := 1) (by decide)) u10
              (by simpa using hu10pc) trivial
            set u11 := hvSymAuthJ.res.st.toState u10 (hvSymAuthJ.res.pc.eval u10) with hu11
            have hu11pc : u11.pc = 0x1e58#64 := by simp only [hu11, SymState.toState_pc, hvSymAuthJ.res, E.eval]
            have hreg142 : RegsPreserved ([] : List Reg) u10 u11 := SymState.regsPreserved hvPresAuthJ u10 _
            have hmem142 : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil hvMemAuthJ u10 _
            have hsteps_next : Steps verifyImage u8 19 22 u11 :=
              Steps.of_eq ((hst139.trans hst141).trans hst142)
                (by simp [hvSymAuthRedPre.res, hvSymAuthJ.res]) (by simp [hvSymAuthRedPre.res, hvSymAuthJ.res])
            have hreg_8_10 : RegsPreserved hvAuthRedClob u8 u10 :=
              hreg139.trans hreg141 (by decide) (by decide)
            have hreg_8_11 : RegsPreserved hvAuthRedClob u8 u11 :=
              hreg_8_10.trans hreg142 (by decide) (by decide)
            have hreg_u_11 : RegsPreserved hvAuthClob u u11 :=
              hreg_u_8.trans hreg_8_11 (by decide) (by decide)
            have hmem_u_8 : MemEqOutside htWorkRanges u u8 :=
              (show MemEqOutside htWorkRanges u u6 from fun a _ => hmem_u_6 a).trans
                ((memEqOutside_buf_to_work hmem_6_7).trans (fun a _ => hmem_7_8 a))
            have hmem_u_11 : MemEqOutside htWorkRanges u u11 :=
              hmem_u_8.trans (fun a _ => (hmem142 a).trans ((hmem141 a).trans (hmem139 a)))
            have hu11_22 : u11.getReg .x22 = BitVec.ofNat 64 (k + 1) := by
              rw [hreg_8_11 .x22 (by decide), hu8_eq]
              simp only [SymState.toState_getReg, hvSymAuthEnd.res, RegFile.get, E.eval, BinOp.eval, hu7_22]
              exact bv_ofNat_add k 1
            have hu11_23 : u11.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
              rw [hreg_8_11 .x23 (by decide), hreg_7_8 .x23 (by decide), hreg_6_7 .x23 (by decide)]
              have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
                simp only [hu6, SymState.toState_getReg, hvSymHashPre.res, RegFile.get, E.eval, BinOp.eval, hu5_23]
                have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
                have hshr : ((1#64 : Word).toNat % 64) = 1 := rfl
                rw [hshr]
                exact bv_ofNat_shr (by omega)
              exact hu6_23
            have hu11_14 : u11.getReg .x14 = nodeLo0 (merkleNodeOf ans) := (hreg142 .x14 (by decide)).trans hu10_14
            have hu11_15 : u11.getReg .x15 = nodeLo1 (merkleNodeOf ans) := (hreg142 .x15 (by decide)).trans hu10_15
            have hu11_16 : u11.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) := (hreg142 .x16 (by decide)).trans hu10_16
            have hrec := ih (k + 1) (idx / 2) (merkleNodeOf ans) hrem_pos (by omega) (by omega) u11 hu11pc
              ((hreg_u_11 .x3  (by decide)).trans hx3)
              ((hreg_u_11 .x9  (by decide)).trans hx9)
              ((hreg_u_11 .x20 (by decide)).trans hx20)
              ((hreg_u_11 .x21 (by decide)).trans hx21)
              hu11_22 hu11_23 hu11_14 hu11_15 hu11_16
              (htNarr_of_work hna hmem_u_11)
            refine (SimRun.steps_then hsteps_next hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨htpc, hres, hreg_11_t, hmem_11_t, hst', hcyc', hblk', hcal'⟩, _, rfl⟩ _
            exact ⟨htpc, hres, hreg_u_11.trans hreg_11_t (fun _ h => h) (fun _ h => h),
              hmem_u_11.trans hmem_11_t, by simp [ExecCost.add]; omega,
              by by_cases hl3 : l.val < 3 <;> (simp [ExecCost.add, hl3] at hcyc' ⊢; omega),
              by simp [ExecCost.add, hblk'], by simp [ExecCost.add, hcal']⟩
          · rintro t res _ ⟨u8, ans, c1, c2, ⟨_, _, ⟨_, ⟨_, _, _, _, rfl⟩, _, rfl⟩, _, _, rfl⟩, _,
                ⟨htpc, hres, hreg_ut, hmem_ut, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
            refine ⟨htpc, hres, hreg_ut, hmem_ut,
              by simp [ExecCost.add]; omega,
              ?_,
              ?_,
              ?_⟩
            · have hq_mul : (rem - 1) * ORACLE_QUERY_RISCV_CYCLES + ORACLE_QUERY_RISCV_CYCLES =
                  rem * ORACLE_QUERY_RISCV_CYCLES := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hrem_pos]
              by_cases hl3 : l.val < 3 <;>
                (simp [ExecCost.add, hl3, Nat.succ_mul] at hcyc2 ⊢; omega)
            · by_cases hl3 : l.val < 3 <;>
                (simp [ExecCost.add, hblk2, hl3, hrem0]; omega)
            · by_cases hl3 : l.val < 3 <;>
                (simp [ExecCost.add, hcal2, hl3, hrem0]; omega)
      · rintro u7 ans _ ⟨c', ⟨hu7pc, _, hreg_6_7, _, rfl⟩, _, rfl⟩ _
        have hreg_u_7 : RegsPreserved hvAuthNo22Clob u u7 :=
          hreg_u_6.trans (hreg_6_7.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) := (hreg_u_7 .x20 (by decide)).trans hx20
        have hu7_22 : u7.getReg .x22 = BitVec.ofNat 64 k := (hreg_u_7 .x22 (by decide)).trans hx22
        have hst137 := symRun_sound hvSymAuthEnd (hv_code_sub_w (lo := 137) (len := 2) (by decide)) u7 hu7pc trivial
        exact Steps.of_eq hst137 (by simp [hvSymAuthEnd.res]) (by simp [hvSymAuthEnd.res])

theorem htVerAuth_spec (l : Fin 4) (tree leaf : Nat) (p : ParsedSig)
    (hleaf : leaf < 2 ^ 12) (cur : Node)
    (u : MachineState) (hpc : u.pc = 0x1e58#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l.val)
    (hx9 : u.getReg .x9 = BitVec.ofNat 64 tree)
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 (htHeight l.val))
    (hx21 : u.getReg .x21 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val))
    (hx22 : u.getReg .x22 = 0#64)
    (hx23 : u.getReg .x23 = BitVec.ofNat 64 leaf)
    (hx14 : u.getReg .x14 = nodeLo0 cur)
    (hx15 : u.getReg .x15 = nodeLo1 cur)
    (hx16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hna : HtNarrAt u p) :
    let hHash := if l.val < 3 then htHeight l.val - 1 else htHeight l.val
    SimRun verifyImage u (verifyAuthGoLocal l.val tree p (htHeight l.val) 0 leaf cur) (80 * htHeight l.val)
      (fun t res c =>
        t.pc = 0x1f10#64 ∧
        (match res with
         | .inl lr  => l.val < 3 ∧ ChildAt t lr.1 lr.2
         | .inr raw => l.val = 3 ∧ HoutRawAt t raw) ∧
        RegsPreserved hvAuthClob u t ∧
        MemEqOutside htWorkRanges u t ∧
        c.steps ≤ 80 * htHeight l.val ∧
        c.cycles ≤ 92 * htHeight l.val + hHash * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = hHash ∧
        c.calls = hHash) := by
  have hH_pos : 1 ≤ htHeight l.val := by fin_cases l <;> decide
  exact hvAuthLoop_spec l tree p (htHeight l.val) 0 leaf cur hH_pos (Nat.zero_add _) hleaf u
    hpc hx3 hx9 hx20 hx21 hx22 hx23 hx14 hx15 hx16 hna

/-! ============================================================================
    6. Top-Level `ht_ver_tree` Exact Refinement Theorem
    ============================================================================ -/

theorem htVerTree_spec (l : Fin 4) (tree leaf : Nat)
    (d : WotsDigitsLocal l.val) (p : ParsedSig) (sp : Word)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hleaf : leaf < 2 ^ 12) (hsum : wotsSumLocal l.val d = htV l.val)
    (s : MachineState) (hpc : s.pc = VR_PC_ht_ver_tree)
    (hxs2 : s.getReg .x2 = sp)
    (hxs3 : s.getReg .x3 = BitVec.ofNat 64 l.val)
    (hxs9 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (hxs18 : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hro : RoDataAt s) (hdig : HtDigitsAt s l.val d)
    (hctrs : HtCtrsAt s l.val d) (hna : HtNarrAt s p) :
    let hAuth := if l.val < 3 then htHeight l.val - 1 else htHeight l.val
    SimRun verifyImage s (htVerTreeMLocal l.val tree leaf d p)
      (60 * htL l.val + 28 * htV l.val + 80 * htHeight l.val + 230)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (match res with
         | .inl lr  => l.val < 3 ∧ ChildAt t lr.1 lr.2
         | .inr raw => l.val = 3 ∧ HoutRawAt t raw) ∧
        RegsPreserved htVerClob s t ∧
        MemEqOutside (htMemRanges sp) s t ∧
        c.steps ≤ 60 * htL l.val + 28 * htV l.val + 80 * htHeight l.val + 230 ∧
        c.cycles ≤ 64 * htL l.val + 30 * htV l.val + 92 * htHeight l.val + 290 +
          (htV l.val + 6 + hAuth) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = htV l.val + 6 + hAuth ∧
        c.calls = htV l.val + 1 + hAuth) := by
  have hst_lt : l.val < STEP1_SLOTS := by have := l.isLt; unfold STEP1_SLOTS; omega
  obtain ⟨u0, hst_pro, hu0pc, hu0_19, hu0_20, hu0_21, hu0_22, hu0_23, hu0_24, hu0_25, hu0_26,
    hsf0, hreg_pro, hmem_pro⟩ :=
    hvPrologue_steps l d sp hsp s hpc hxs2 hxs3 hro hctrs
  have hu0_3  : u0.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_pro .x3  (by decide)).trans hxs3
  have hu0_9  : u0.getReg .x9  = BitVec.ofNat 64 tree  := (hreg_pro .x9  (by decide)).trans hxs9
  have hu0_18 : u0.getReg .x18 = BitVec.ofNat 64 leaf  := (hreg_pro .x18 (by decide)).trans hxs18
  have hdig0 : HtDigitsAt u0 l.val d := by
    intro ci
    have hlt : ci.val < 24 := by
      rcases l with ⟨lv, hlv⟩
      rcases show lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 by omega with rfl | rfl | rfl | rfl <;>
        (unfold htL at *; have := ci.isLt; simp only at *; omega)
    have hget : u0.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci.val) := by
      apply hmem_pro.getByte (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        exact ⟨by omega, hsp.2.2⟩)
      intro rng hr; simp at hr; subst hr
      have hto : (ADDR_DIGITS + BitVec.ofNat 64 ci.val).toNat = 0x1300 + ci.val := by
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        rw [BitVec.toNat_add, show (ADDR_DIGITS : Word).toNat = 0x1300 from rfl, BitVec.toNat_ofNat, h64,
          Nat.mod_eq_of_lt (by omega : ci.val < 18446744073709551616),
          Nat.mod_eq_of_lt (by omega : 0x1300 + ci.val < 18446744073709551616)]
      omega
    exact hget.trans (hdig ci)
  have hro0 : RoDataAt u0 := hro.of_memEqOutside hmem_pro (fun rng hr => by simp at hr; subst hr; exact hsp.2.1)
  have hna0 : HtNarrAt u0 p := by
    have hslot : ∀ idx (hidx : idx < 180) (nd : Node), NarrAt s idx nd → NarrAt u0 idx nd := by
      intro idx hidx nd hnd
      have ha : ∀ off : Nat, off ≤ 16 →
          u0.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
        intro off hoff; apply hmem_pro; intro rng hr; simp at hr; subst hr
        have hto : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
          have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
          rw [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
            Nat.mod_eq_of_lt (by omega : 0x2000 + 32 * idx < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : 0x2000 + 32 * idx + off < 18446744073709551616)]
        omega
      exact ⟨by simpa only [BitVec.add_zero] using (ha 0 (by decide)).trans (by simpa only [BitVec.add_zero] using hnd.1),
             (ha 8 (by decide)).trans hnd.2.1, (ha 16 (by decide)).trans hnd.2.2⟩
    exact ⟨fun k => hslot k.val (by have := k.isLt; unfold STEP1_SLOTS at *; omega) _ (hna.1 k),
           fun k => hslot (STEP1_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) _ (hna.2.1 k),
           fun k => hslot (STEP1_SLOTS + CHAIN_SLOTS + k.val)
             (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) _ (hna.2.2 k)⟩
  have hs1n0 : NarrAt u0 l.val (p.step1 ⟨l.val, hst_lt⟩) := hna0.1 ⟨l.val, hst_lt⟩
  have hoth0 : ∀ j < htL l.val - 1, NarrAt u0 (NARR_HT_OTH_BASE l.val + j) ((htOthersOfLocal p l.val).getD j 0) :=
    fun j hj => htNarr_chain_slot hna0 j hj
  have hleaf_run := htVerLeaf_spec l tree leaf d (p.step1 ⟨l.val, hst_lt⟩) (htOthersOfLocal p l.val)
    hleaf u0 hu0pc hu0_3 hu0_9 hu0_18 hu0_20 hu0_21 hu0_22 hu0_23 hu0_24 hu0_25 hu0_26 hdig0 hs1n0 hoth0
  unfold htVerTreeMLocal
  rw [dif_pos hst_lt]
  refine ((SimRun.steps_then hst_pro hleaf_run).bind
    (ideal₂ := fun leafNd => verifyAuthGoLocal l.val tree p (htHeight l.val) 0 leaf leafNd)
    (m₂ := 80 * htHeight l.val + 13)
    (P₂ := fun _ _ _ t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match res with
       | .inl lr  => l.val < 3 ∧ ChildAt t lr.1 lr.2
       | .inr raw => l.val = 3 ∧ HoutRawAt t raw) ∧
      RegsPreserved htVerClob s t ∧
      MemEqOutside (htMemRanges sp) s t ∧
      c.steps ≤ 80 * htHeight l.val + 13 ∧
      c.cycles ≤ 92 * htHeight l.val + 13 + (if l.val < 3 then htHeight l.val - 1 else htHeight l.val) * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = (if l.val < 3 then htHeight l.val - 1 else htHeight l.val) ∧
      c.calls = (if l.val < 3 then htHeight l.val - 1 else htHeight l.val)) ?_).conseq
    (by simp [hsum]; omega) ?_
  · rintro u1 leafNd _ ⟨c', ⟨hu1pc, hu1_14, hu1_15, hu1_16, hreg_0_1, hmem_0_1, _⟩, _, rfl⟩ _
    have hro1 : RoDataAt u1 := roData_of_work hro0 hmem_0_1
    have hna1 : HtNarrAt u1 p := htNarr_of_work hna0 hmem_0_1
    have hsf1 : HtSavedFrame s u1 sp := htSaved_of_work hsp.1 hsf0 (hreg_0_1 .x2 (by decide)) hmem_0_1
    have hu1_3  : u1.getReg .x3  = BitVec.ofNat 64 l.val := (hreg_0_1 .x3 (by decide)).trans hu0_3
    have hu1_9  : u1.getReg .x9  = BitVec.ofNat 64 tree := (hreg_0_1 .x9 (by decide)).trans hu0_9
    have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 leaf := (hreg_0_1 .x18 (by decide)).trans hu0_18
    have hu1_19 : u1.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := (hreg_0_1 .x19 (by decide)).trans hu0_19
    have hpar := ro_htTreeParams l
    -- 93: LHU x20, 40(x19)
    have h93 := hv_lhu_at (idx := 93) (by decide) hv_w93 hv_dec93 u1 hu1pc (by
      apply accessValid_of_nat _ 2
      · rw [hu1_19, show signExtend12 40#12 = BitVec.ofNat 64 40 from rfl,
          roAddr_add_eq (400 + 64 * l.val) 40 (by have := l.isLt; unfold RODATA_LEN; omega),
          roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
        have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega
      · rw [hu1_19, show signExtend12 40#12 = BitVec.ofNat 64 40 from rfl,
          roAddr_add_eq (400 + 64 * l.val) 40 (by have := l.isLt; unfold RODATA_LEN; omega),
          roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
        unfold RODATA_LO; omega)
    set u2 := (u1.setReg .x20 ((u1.getHalfword (u1.getReg .x19 + signExtend12 40#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
    have hu2pc : u2.pc = 0x1e4c#64 := by change u1.pc + 4#64 = 0x1e4c#64; rw [hu1pc]; rfl
    have hu2_19 : u2.getReg .x19 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x20 .x19 _ (by decide), hu1_19]
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 (htHeight l.val) := by
      rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x20) (by decide), hu1_19,
        show signExtend12 40#12 = BitVec.ofNat 64 40 from rfl,
        roAddr_add_eq (400 + 64 * l.val) 40 (by have := l.isLt; unfold RODATA_LEN; omega),
        roData_getHalfword hro1 (400 + 64 * l.val + 40) (by omega) (by have := l.isLt; unfold RODATA_LEN; omega)]
      exact hpar.2.2.2.1
    -- 94: LHU x21, 52(x19)
    have h94 := hv_lhu_at (idx := 94) (by decide) hv_w94 hv_dec94 u2 hu2pc (by
      apply accessValid_of_nat _ 2
      · rw [hu2_19, show signExtend12 52#12 = BitVec.ofNat 64 52 from rfl,
          roAddr_add_eq (400 + 64 * l.val) 52 (by have := l.isLt; unfold RODATA_LEN; omega),
          roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
        have := l.isLt; unfold RODATA_LO MEMORY_BYTES; omega
      · rw [hu2_19, show signExtend12 52#12 = BitVec.ofNat 64 52 from rfl,
          roAddr_add_eq (400 + 64 * l.val) 52 (by have := l.isLt; unfold RODATA_LEN; omega),
          roData_addr_toNat _ (by have := l.isLt; unfold RODATA_LEN; omega)]
        unfold RODATA_LO; omega)
    set u3 := (u2.setReg .x21 ((u2.getHalfword (u2.getReg .x19 + signExtend12 52#12)).zeroExtend 64)).setPC (u2.pc + 4#64) with hu3
    have hu3pc : u3.pc = 0x1e50#64 := by change u2.pc + 4#64 = 0x1e50#64; rw [hu2pc]; rfl
    have hro2 : RoDataAt u2 := roData_of_memEq hro1 (fun a => by simp [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg])
    have hu3_21 : u3.getReg .x21 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l.val) := by
      rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x21) (by decide), hu2_19,
        show signExtend12 52#12 = BitVec.ofNat 64 52 from rfl,
        roAddr_add_eq (400 + 64 * l.val) 52 (by have := l.isLt; unfold RODATA_LEN; omega),
        roData_getHalfword hro2 (400 + 64 * l.val + 52) (by omega) (by have := l.isLt; unfold RODATA_LEN; omega)]
      exact hpar.2.2.2.2.2
    -- [95..97): init k=0, idx=leaf
    have hst95 := symRun_sound hvSymAuthInit (hv_code_sub_w (lo := 95) (len := 2) (by decide)) u3 hu3pc trivial
    set u4 := hvSymAuthInit.res.st.toState u3 (hvSymAuthInit.res.pc.eval u3) with hu4
    have hu4pc : u4.pc = 0x1e58#64 := by simp only [hu4, SymState.toState_pc, hvSymAuthInit.res, E.eval]
    have hreg95 : RegsPreserved [.x22, .x23] u3 u4 := SymState.regsPreserved hvPresAuthInit u3 _
    have hmem95 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil hvMemAuthInit u3 _
    have hreg_1_4 : RegsPreserved [.x20, .x21, .x22, .x23] u1 u4 := fun r hr => by
      have h22 : r ≠ .x22 := fun h => hr (h ▸ by simp)
      have h23 : r ≠ .x23 := fun h => hr (h ▸ by simp)
      have h21 : r ≠ .x21 := fun h => hr (h ▸ by simp)
      have h20 : r ≠ .x20 := fun h => hr (h ▸ by simp)
      rw [hreg95 r (by simp [h22, h23])]
      simp [hu3, hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h21.symm, MachineState.getReg_setReg_ne _ _ _ _ h20.symm]
    have hmem_1_4 : ∀ a, u4.getMem a = u1.getMem a := fun a => by
      rw [hmem95 a]; simp [hu3, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hst_mid : Steps verifyImage u1 4 4 u4 := Steps.of_eq ((h93.trans h94).trans hst95) (by decide) (by decide)
    have hauth := htVerAuth_spec l tree leaf p hleaf leafNd u4 hu4pc
      ((hreg_1_4 .x3  (by decide)).trans hu1_3)
      ((hreg_1_4 .x9  (by decide)).trans hu1_9)
      ((hreg95 .x20 (by decide)).trans (by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x21 .x20 _ (by decide), hu2_20]))
      ((hreg95 .x21 (by decide)).trans hu3_21)
      (by simp only [hu4, SymState.toState_getReg, hvSymAuthInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, hvSymAuthInit.res, RegFile.get, E.eval]
          rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x21 .x18 _ (by decide),
            hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ .x20 .x18 _ (by decide), hu1_18])
      ((hreg_1_4 .x14 (by decide)).trans hu1_14)
      ((hreg_1_4 .x15 (by decide)).trans hu1_15)
      ((hreg_1_4 .x16 (by decide)).trans hu1_16)
      (htNarr_of_work hna1 (fun a _ => hmem_1_4 a))
    refine ((SimRun.steps_then hst_mid hauth).then_steps
      (f := fun u5 => (hvSymEpi.res.st.toState u5 (hvSymEpi.res.pc.eval u5)).setPC
        ((hvSymEpi.res.st.toState u5 (hvSymEpi.res.pc.eval u5)).getReg .x1 &&& ~~~1#64))
      (k := 9) (cyc := 9) ?_).conseq (by omega) ?_
    · rintro u5 res _ ⟨c'', ⟨hu5pc, _, hreg_4_5, hmem_4_5, _⟩, _, rfl⟩ _
      have hmem_1_4_work : MemEqOutside htWorkRanges u1 u4 := fun a _ => hmem_1_4 a
      have hsf5 : HtSavedFrame s u5 sp :=
        htSaved_of_work hsp.1 hsf1 ((hreg_4_5 .x2 (by decide)).trans (hreg_1_4 .x2 (by decide)))
          (hmem_1_4_work.trans hmem_4_5)
      have hsp_ep_val : ∀ c : Word, c.toNat ≤ 48 → c.toNat % 8 = 0 →
          accessValid ((sp + 0xffffffffffffffc0#64) + c) 8 = true := by
        intro c hc1 hc2
        have hce : ((sp + 0xffffffffffffffc0#64) + c).toNat = sp.toNat - 64 + c.toNat := by
          have hc_eq : c = BitVec.ofNat 64 c.toNat := BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt])
          conv_lhs => rw [hc_eq]
          exact spSub64_off_toNat hsp.1 c.toNat (by omega)
        apply accessValid_of_nat _ 8
        · have hsp1 := hsp.1; have hsp2 := hsp.2.1
          rw [hce]; unfold RODATA_LO MEMORY_BYTES at *; omega
        · have hsp1 := hsp.1; have hsp3 := hsp.2.2
          rw [hce]; omega
      have hoblEpi : hvSymEpi.res.obligs u5 := by
        simp only [Result.obligs, hvSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsf5.1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact hsp_ep_val _ (by decide) (by decide)
      have hstEpi := symRun_sound hvSymEpi (hv_code_sub_w (lo := 143) (len := 8) (by decide)) u5 hu5pc hoblEpi
      set u6 := hvSymEpi.res.st.toState u5 (hvSymEpi.res.pc.eval u5) with hu6_def
      have hu6pc : u6.pc = 0x1f30#64 := by simp only [hu6_def, SymState.toState_pc, hvSymEpi.res, E.eval]
      have hsubRet : CodeAt verifyImage 0x1f30#64 [0x00008067#32] := by
        have h := hv_code_sub (lo := 151) (len := 1) (by decide); rwa [hv_w151] at h
      have hstRet := Steps.of_ret hsubRet 0 rfl u6 hu6pc
      exact Steps.of_eq (hstEpi.trans hstRet) (by simp [hvSymEpi.res]) (by simp [hvSymEpi.res])
    · rintro t res _ ⟨u5, c_a, ⟨c'', ⟨_, hres5, hreg_4_5, hmem_4_5, hst_a, hcyc_a, hblk_a, hcal_a⟩, _, rfl⟩,
        _, ht_eq, rfl⟩ _
      set u6 := hvSymEpi.res.st.toState u5 (hvSymEpi.res.pc.eval u5) with hu6_def
      have hregEpi : RegsPreserved [.x1, .x2, .x19, .x20, .x21, .x22, .x23, .x24] u5 u6 :=
        SymState.regsPreserved hvPresEpi u5 _
      have hmemEpi : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil hvMemEpi u5 _
      have hmem_1_4_work : MemEqOutside htWorkRanges u1 u4 := fun a _ => hmem_1_4 a
      have hsf5 : HtSavedFrame s u5 sp :=
        htSaved_of_work hsp.1 hsf1 ((hreg_4_5 .x2 (by decide)).trans (hreg_1_4 .x2 (by decide)))
          (hmem_1_4_work.trans hmem_4_5)
      have hu6_1 : u6.getReg .x1 = s.getReg .x1 := by
        simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]
        simpa only [BitVec.add_zero] using hsf5.2.1
      have hreg_all : RegsPreserved htVerClob s t := by
        intro r hr
        rw [ht_eq, MachineState.getReg_setPC]
        cases r with
        | x0 => rfl
        | x1 => exact hu6_1
        | x2 =>
          simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsf5.1, hxs2]
          exact sp_sub64_add64
        | x19 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.1
        | x20 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.2.1
        | x21 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.2.2.1
        | x22 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.2.2.2.1
        | x23 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.2.2.2.2.1
        | x24 => simp only [hu6_def, SymState.toState_getReg, hvSymEpi.res, RegFile.get, E.eval, hsf5.1]; exact hsf5.2.2.2.2.2.2.2
        | x3 | x4 | x8 | x9 | x18 | x27 =>
          rw [hregEpi _ (by decide), hreg_4_5 _ (by decide), hreg_1_4 _ (by decide), hreg_0_1 _ (by decide), hreg_pro _ (by decide)]
        | _ => exact absurd (by decide) hr
      have hmem_1_t : MemEqOutside (htMemRanges sp) u1 t :=
        memEqOutside_work_to_ht ((hmem_1_4_work.trans hmem_4_5).trans
          (fun a _ => by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]))
      have hmem_s_t : MemEqOutside (htMemRanges sp) s t :=
        (memEqOutside_mono (fun x hx => by simp at hx; subst hx; exact ⟨(sp.toNat - 64, sp.toNat), by simp [htMemRanges], le_rfl, le_rfl⟩) hmem_pro).trans
          ((memEqOutside_work_to_ht hmem_0_1).trans hmem_1_t)
      refine ⟨by rw [ht_eq]; change u6.getReg .x1 &&& ~~~1#64 = _; rw [hu6_1], ?_, hreg_all, hmem_s_t,
        by simp [ExecCost.add]; omega,
        by by_cases hl3 : l.val < 3 <;> (simp [ExecCost.add, hl3] at hcyc_a ⊢; omega),
        by simp [ExecCost.add, hblk_a],
        by simp [ExecCost.add, hcal_a]⟩
      · revert hres5
        cases res with
        | inl lr =>
          intro hres5; dsimp only at hres5 ⊢
          refine ⟨hres5.1, ?_⟩
          have hc := hres5.2
          exact ⟨⟨by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.1.1,
                  by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.1.2.1,
                  by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.1.2.2⟩,
                 ⟨by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.2.1,
                  by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.2.2.1,
                  by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hc.2.2.2⟩⟩
        | inr raw =>
          intro hres5; dsimp only at hres5 ⊢
          refine ⟨hres5.1, ?_⟩
          have hraw := hres5.2
          exact ⟨by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hraw.1,
                 by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hraw.2.1,
                 by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hraw.2.2.1,
                 by rw [ht_eq]; simp [MachineState.getMem_setPC, hmemEpi]; exact hraw.2.2.2⟩
  · rintro t res _ ⟨u1, leafNd, c1, c2, ⟨c', ⟨_, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, -, rfl⟩, -,
        ⟨htpc, hres, hreg_st, hmem_st, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    refine ⟨htpc, hres, hreg_st, hmem_st,
      by simp [ExecCost.add, hsum] at *; omega,
      by simp [ExecCost.add, hsum, Nat.add_mul] at *; omega,
      by simp [ExecCost.add, hblk1, hblk2, hsum],
      by simp [ExecCost.add, hcal1, hcal2, hsum]⟩

end ShrincsGolfCandidate.Cubic3S.Machine.VerTree
