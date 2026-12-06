import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# Gate carry (`S = 2,881 B`): the top-tree table interface (`GcTable.lean`)

Port of ercument's (c681a42f) `GcTable.lean` onto the `9L5` (`2,883 B`) machine.

The sign image builds the full top tree (`Scheme.topTableM`: the two height-`8` halves, post-order, root never
hashed) once, after `PRF_msg` and before the `H_msg` loop: sign word `30` (pc `0x1078`, the base's `li s5, 0`) is
`jal ttab` (`0x0a1010ef`); the stub `ttab` sits at sign words `1606..1673` (pc `0x2918`, after msign's appended
stubs `1538..1605`) and its leaf mini-call `gleaft` at `1674..1682` (pc `0x2a28`). Node `(k, j)` (`k < 9`,
`j < 2^(9-k)`) is stored at heap index `2^(9-k) + j` of `TBL = 0x20000` as `merkleNodeOf (tbl k j)` in
`(lo0, lo1, hi)` dwords; `[0x20000, 0x28000)` is above the memo bitmaps `[0x10000, 0x1E040)` and far below the
stack / select table at `SEL_BASE = 0xffee00`.

`TableBuildHyp` is the single interface between the table-build proof and `SignStart` / `SignProof`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcTable

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase (SkSeedAt)

/-! ### The stub's code words (to be spliced into `Images.signCode` at words `30` and `1606..1682`) -/

/-- Sign word `30` (pc `0x1078`): `jal ra, ttab` (`+0x18a0`). -/
def ttCallWord : BitVec 32 := 0x560010ef#32

/-- `ttab` (sign words `1606..1673`, pc `0x2918`), literal. Word `59` is `jal ra, hout_red` (`0x1c4c`). -/
def ttLit : List (BitVec 32) := [
  0x00008c13#32, 0x00048a93#32, 0x000032b7#32, 0xd8028293#32, 0x0082bd03#32, 0x0102bd83#32, 0xfffd8d93#32,
  0x00300493#32, 0x00000913#32, 0xfff00a13#32, 0x00000b93#32, 0x000b8b13#32, 0x0e0000ef#32, 0x000b8c93#32,
  0x00000993#32, 0x20000293#32, 0x0132d2b3#32, 0x019282b3#32, 0x00529293#32, 0x00020337#32, 0x006282b3#32,
  0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x001cf313#32, 0x08030a63#32, 0x00800313#32, 0x08698663#32,
  0xfe02be03#32, 0xfe82be83#32, 0xff02bf03#32, 0x001cdc93#32, 0x00001337#32, 0x20000293#32, 0x00c49393#32,
  0x0072e2b3#32, 0x010c9393#32, 0x0072e2b3#32, 0x01c99393#32, 0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32,
  0x02981f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x01233423#32, 0x01c33823#32, 0x01d33c23#32, 0x02e33023#32,
  0x02f33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x03800513#32, 0xa54ff0ef#32, 0x00198993#32, 0xf49ff06f#32, 0x001b8b93#32,
  0x20000293#32, 0xf25bc6e3#32, 0x000a8493#32, 0x00000a93#32, 0x000c0067#32]

/-- `gleaft` (sign words `1674..1682`, pc `0x2a28`), literal. Word `8` is `j hbt_leaf_loop` (`0x2118`). -/
def glLit : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x01813c23#32, 0x03913023#32, 0x00100893#32,
  0x00000993#32, 0xed0ff06f#32]

/-- First sign word of `ttab`. -/
def TT_WORD : Nat := 1606
/-- First sign word of `gleaft`. -/
def GL_WORD : Nat := 1674

theorem ttLit_len : ttLit.length = 68 := rfl
theorem glLit_len : glLit.length = 9 := rfl

/-! ### The table layout -/

/-- `TBL` base address. -/
def TBL_BASE : Nat := 0x20000

/-- Word `off` of top-table node `(k, j)`: `TBL + 32 · (2^(9-k) + j) + off`. -/
def tblW (k j off : Nat) : Word := BitVec.ofNat 64 (TBL_BASE + 32 * (2 ^ (9 - k) + j) + off)

/-- The top table in memory: every node `(k, j)` below the root holds `merkleNodeOf (tbl k j)`. -/
def TblAt (s : MachineState) (tbl : Nat → Nat → BitVec 256) : Prop :=
  ∀ k j, k < 9 → j < 2 ^ (9 - k) →
    s.getMem (tblW k j 0) = nodeLo0 (merkleNodeOf (tbl k j)) ∧
    s.getMem (tblW k j 8) = nodeLo1 (merkleNodeOf (tbl k j)) ∧
    s.getMem (tblW k j 16) = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (tbl k j)))

/-- Memory the table build may write: `HBUF`, `HOUT`, the leaf scratch (`0x2800`, `0x2a00`), the `48`-byte
    `ht_build_tree` frame below `sp = SEL_BASE`, and `TBL`. -/
def ttabMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a80), (SEL_LO - 48, SEL_LO),
   (0x20000, 0x28000)]

/-- **Table-build interface.** From sign word `30` (`jal ttab`, `pc = 0x1078`) with `sp = SEL_BASE`, the secret seed
    at `[16, 32)` and `HT_PARAMS` initialised, the run lockstep-simulates `topTableM skSeed` and returns to word `31`
    (`pc = 0x107c`) with the table in `TBL`, `sp`, `s0`, `s1` unchanged and `s5 = 0`, writing only `ttabMem`, in at most
    `TS` steps / `TC` cycles. -/
def TableBuildHyp (skSeed : BitVec 128) (TS TC : Nat) : Prop :=
  ∀ s : MachineState, s.pc = 0x1070#64 → s.getReg .x2 = SEL_BASE → SkSeedAt s skSeed → HtParamsTableAt s →
    SimRun signImage s (topTableM skSeed) TS
      (fun t tbl c => t.pc = 0x1074#64 ∧ TblAt t tbl ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
        t.getReg .x21 = 0#64 ∧ MemEqOutside ttabMem s t ∧ c.steps ≤ TS ∧ c.cycles ≤ TC)

theorem tblW_toNat' {k j off : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hoff : off < 32) :
    (tblW k j off).toNat = 0x20000 + 32 * (2 ^ (9 - k) + j) + off := by
  unfold tblW TBL_BASE
  have : 2 ^ (9 - k) ≤ 512 := by
    calc 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem tblW_range {k j off : Nat} (hk : k < 9) (hj : j < 2 ^ (9 - k)) (hoff : off < 32) :
    0x20000 ≤ (tblW k j off).toNat ∧ (tblW k j off).toNat < 0x28000 := by
  rw [tblW_toNat' hk hj hoff]
  have : 2 ^ (9 - k) ≤ 512 := by
    calc 2 ^ (9 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 512 := by norm_num
  have h2 : 1 ≤ 2 ^ (9 - k) := Nat.one_le_two_pow
  constructor <;> omega

/-- `TblAt` survives any step that keeps `[0x20000, 0x28000)`. -/
theorem TblAt.of_frame {s t : MachineState} {tbl : Nat → Nat → BitVec 256} (h : TblAt s tbl)
    (hm : ∀ a : Word, 0x20000 ≤ a.toNat → a.toNat < 0x28000 → t.getMem a = s.getMem a) : TblAt t tbl := by
  intro k j hk hj
  obtain ⟨h0, h8, h16⟩ := h k j hk hj
  have r0 := tblW_range (off := 0) hk hj (by norm_num)
  have r8 := tblW_range (off := 8) hk hj (by norm_num)
  have r16 := tblW_range (off := 16) hk hj (by norm_num)
  exact ⟨(hm _ r0.1 r0.2).trans h0, (hm _ r8.1 r8.2).trans h8, (hm _ r16.1 r16.2).trans h16⟩

/-- `TblAt` survives a `MemEqOutside` step whose ranges avoid `TBL`. -/
theorem TblAt.of_memEqOutside {s t : MachineState} {tbl : Nat → Nat → BitVec 256} {ranges : List (Nat × Nat)}
    (h : TblAt s tbl) (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x20000 ∨ 0x28000 ≤ r.1) :
    TblAt t tbl :=
  h.of_frame fun a h1 h2 => hm a fun r hrr => by rcases hr r hrr with h | h <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.GcTable
