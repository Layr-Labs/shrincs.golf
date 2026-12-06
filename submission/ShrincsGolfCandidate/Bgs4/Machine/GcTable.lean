import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.GateCarryFacts

/-!
# Gate carry on the base tree (`S = 2,880 B`): the top-tree table interface (`GcTable.lean`)

The sign image builds the full top tree (`Scheme.topTableM`: the two height-`8` halves, post-order, root never
hashed) once, after `PRF_msg` and before the `H_msg` loop: sign word `30` is `jal ttab` (stub at sign words
`1579..1646`, leaf mini-call `gleaft` at `1647..1655`). Node `(k, j)` (`k < 9`, `j < 2^(9-k)`) is stored at heap
index `2^(9-k) + j` of `TBL = 0x20000` as `merkleNodeOf (tbl k j)` in `(lo0, lo1, hi)` dwords.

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
  ∀ s : MachineState, s.pc = 0x1078#64 → s.getReg .x2 = SEL_BASE → SkSeedAt s skSeed → HtParamsTableAt s →
    SimRun signImage s (topTableM skSeed) TS
      (fun t tbl c => t.pc = 0x107c#64 ∧ TblAt t tbl ∧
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

/-- Top-table auth path, length. -/
theorem topAuthOf_len (tbl : Nat → Nat → BitVec 256) (tl : Nat) : (topAuthOf tbl tl).length = htHeight 3 := by
  simp [topAuthOf]

/-- Top-table auth path, element access. -/
theorem topAuthOf_getD' (tbl : Nat → Nat → BitVec 256) (tl k : Nat) (hk : k < htHeight 3) :
    (topAuthOf tbl tl).getD k 0 = merkleNodeOf (tbl k ((tl / 2 ^ k) ^^^ 1)) := by
  have hlen : k < (topAuthOf tbl tl).length := by rw [topAuthOf_len]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp [topAuthOf]

end ShrincsGolfCandidate.Bgs4.Machine.GcTable
