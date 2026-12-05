import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.DrLemmas
import ShrincsGolfCandidate.Bgs4.DrSpec

/-!
# `dr_full` words and shared helpers (`DrFullDefs.lean`, M1MAX directrank-machine)

`drW` = the 96 words of `dr_full` (both images); `drb i n` = words `[i, i + n)`; count-table layout `drCntOff`,
`drStride`; small BitVec/Nat helpers for the refinement proofs in `DrScan.lean` and `DrFull.lean`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.DrLemmas

/-- `dr_full`'s 96 words. -/
def drW : List (BitVec 32) := [
  0x00253293#32, 0x0012c293#32, 0x00729293#32, 0x00f698b7#32, 0xa4088893#32, 0x005888b3#32,
  0x00001337#32, 0x20033683#32, 0x20833703#32, 0x21034783#32, 0x0388be03#32, 0x0408be83#32,
  0x0488bf03#32, 0x00000613#32, 0x01900f93#32, 0x00161613#32, 0x03e7ee63#32, 0x01e79863#32,
  0x03d76a63#32, 0x01d71463#32, 0x03c6e663#32, 0x01c6b2b3#32, 0x41c686b3#32, 0x41d70333#32,
  0x01d733b3#32, 0x00533833#32, 0x40530733#32, 0x0103e3b3#32, 0x41e787b3#32, 0x407787b3#32,
  0x00166613#32, 0x001e5e13#32, 0x03fe9293#32, 0x005e6e33#32, 0x001ede93#32, 0x03ff1293#32,
  0x005eeeb3#32, 0x001f5f13#32, 0xffff8f93#32, 0xfa0f90e3#32, 0x0208b283#32, 0x0c567a63#32,
  0x1e900293#32, 0x02565633#32, 0x0688b503#32, 0x0708b783#32, 0x0788be83#32, 0x0608b883#32,
  0x020edf13#32, 0x7ffefe93#32, 0xffee8e93#32, 0x00100813#32, 0x00000593#32, 0x00001fb7#32,
  0x300f8f93#32, 0x00000e13#32, 0x00579393#32, 0x011383b3#32, 0x00481293#32, 0x005383b3#32,
  0x04fe0863#32, 0x001e8293#32, 0x045e0463#32, 0x01de1a63#32, 0x02080a63#32, 0xff03b283#32,
  0xff83b303#32, 0x00c0006f#32, 0x0003b283#32, 0x0083b303#32, 0x02676463#32, 0x00671463#32,
  0x0256e063#32, 0x40670733#32, 0x0056b333#32, 0x405686b3#32, 0x40670733#32, 0x001e0e13#32,
  0xfe038393#32, 0xfb5ff06f#32, 0x01cf8023#32, 0x41c787b3#32, 0x01de1c63#32, 0x00080a63#32,
  0x00000813#32, 0x000012b7#32, 0x30028293#32, 0x405f85b3#32, 0x001f8f93#32, 0x40a888b3#32,
  0xffff0f13#32, 0xf60f18e3#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem drFullCode_eq : drFullCode = drW := by decide

/-- `dr_full` words `[i, i + n)`. -/
def drb (i n : Nat) : List (BitVec 32) := (drW.drop i).take n

/-- Byte offset (from `SEL_BASE`) of count-table row `0` on layer `l`. -/
def drCntOff (l : Nat) : Nat := if l < 2 then 10960 else 346960

/-- Count-table row stride `32 (V + 1)` (bytes). -/
def drStride (l : Nat) : Nat := 32 * (htV l + 1)

theorem drPcRel {fb k x y : Word} (h : k + x = 0x1000#64 + y) : k + (fb + x - 0x1000#64) = fb + y := by
  bv_omega

/-- A one-instruction branch block: one step, registers and memory unchanged. -/
theorem drBr {image : Image} {fb : Word} {i : Nat} {X : Result}
    (hrun : symRun {} (drb i 1) 0x1000#64 2 = some X) (hind : allPcIndep (drb i 1) = true)
    (hsub : CodeAt image (fb + BitVec.ofNat 64 (4 * i)) (drb i 1))
    (hpres : regFilePreserved [] X.st.regs = true) (hmem : X.st.mem = []) (hobl : X.st.obl = [])
    (hsteps : X.steps = 1) (hcyc : X.cycles = 1)
    (s : MachineState) (hpc : s.pc = fb + BitVec.ofNat 64 (4 * i)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = X.pc.eval s + (fb + BitVec.ofNat 64 (4 * i) - 0x1000#64) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  refine ⟨_, Steps.of_eq (symRun_reloc hrun hind hsub s hpc (by simp [Result.obligs, hobl, Oblig.all])) hsteps hcyc,
    rfl, fun r => SymState.regsPreserved hpres s _ r (by simp), SymState.memEq_of_nil hmem s _⟩

theorem bv_ult_ofNat' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem bv_ofNat_bne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro he; have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this
    simp [this, h]

theorem bv_ofNat_beq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro he; have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this
    simp [this, h]

theorem bv_sub_ofNat' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 ((a + (2 ^ 64 - b)) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb,
    bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  omega

theorem bv_sltu_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (if a < b then 1 else 0) := by
  rw [bv_ult_ofNat' ha hb]
  by_cases h : a < b <;> simp [h]

theorem bv_or01 {x y : Nat} (hx : x < 2) (hy : y < 2) :
    BitVec.ofNat 64 x ||| BitVec.ofNat 64 y = BitVec.ofNat 64 (if x = 1 ∨ y = 1 then 1 else 0) := by
  interval_cases x <;> interval_cases y <;> decide

theorem ite01_lt {p : Prop} [Decidable p] : (if p then 1 else 0 : Nat) < 2 := by split <;> omega

theorem ite01_lt64 {p : Prop} [Decidable p] : (if p then 1 else 0 : Nat) < 2 ^ 64 := by split <;> norm_num

theorem bv_add_neg1 {m : Nat} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m + 18446744073709551615#64 = BitVec.ofNat 64 (m - 1) := by
  have := bv_ofNat_add_neg1 (n := m - 1) (by omega)
  rwa [show m - 1 + 1 = m by omega] at this

/-- `x - 1 != 0` on a `bne t, zero` loop counter. -/
theorem dr_pc_m {m : Nat} (hm1 : 1 ≤ m) (hm : m < 2 ^ 64) (a b : Word) :
    (if (BitVec.ofNat 64 m + 18446744073709551615#64 != 0#64) = true then a else b) = (if m = 1 then b else a) := by
  rw [bv_add_neg1 hm1 hm, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_bne (by omega) (by norm_num)]
  by_cases h : m = 1
  · simp [h]
  · simp [show m - 1 ≠ 0 by omega, h]

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
