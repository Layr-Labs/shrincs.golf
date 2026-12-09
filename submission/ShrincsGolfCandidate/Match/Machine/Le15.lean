import ShrincsGolfCandidate.Match.Machine.Img

/-! # `load_le_15` of the verification image in 17 instructions (three aligned `ld`s and funnel shifts)

Our own routine and proof (ported from our 2,790 work, tree k90f); the idea of the aligned reader is from the public
notes of entries 24415fa1 and a9d524fc. -/

namespace ShrincsGolfCandidate.S2769.Machine.Le15

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine (CODE_VF_load_le_15)

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 2. `load_le_15` (16 insns straight-line + `ret`, 17 cyc): three aligned `ld`s, funnel shifts -/

def vfLe15Clob : List Reg := [.x5, .x6, .x7, .x10, .x11]

private def ll15Body : List (BitVec 32) := CODE_VF_load_le_15.take 16
shrincs_block ll15Sym := symRun {} ll15Body 0x1000#64 18
private theorem ll15Indep : allPcIndep ll15Body = true := rfl
private theorem ll15Pres : regFilePreserved vfLe15Clob ll15Sym.res.st.regs = true := rfl
private theorem ll15Mem : ll15Sym.res.st.mem = [] := rfl

/-- Bit `j` of the funnel `(lo >>> 8o) ||| ((hi <<< 1) <<< (63 - 8o))` (the `<<< 1` makes `o = 0` give `lo`). -/
private theorem ll15_funnel_bit (lo hi : Word) (o j : Nat) (ho : o < 8) (hj : j < 64) :
    ((lo >>> (8 * o)) ||| ((hi <<< 1) <<< (63 - 8 * o))).getLsbD j =
      (if 8 * o + j < 64 then lo.getLsbD (8 * o + j) else hi.getLsbD (8 * o + j - 64)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hj,
    decide_true, Bool.true_and]
  by_cases h : 8 * o + j < 64
  · rw [if_pos h]
    by_cases h2 : j < 63 - 8 * o
    · simp [h2]
    · have h3 : j - (63 - 8 * o) < 1 := by omega
      simp [h2, h3]
  · rw [if_neg h, BitVec.getLsbD_of_ge lo _ (by omega)]
    have h2 : ¬ j < 63 - 8 * o := by omega
    have h3 : ¬ j - (63 - 8 * o) < 1 := by omega
    have h4 : j - (63 - 8 * o) < 64 := by omega
    simp only [h2, h3, h4, decide_false, decide_true, Bool.not_false, Bool.true_and, Bool.false_or]
    congr 1; omega

private theorem ll15_A_toNat (ptr : Word) :
    (ptr &&& 0xfffffffffffffff8#64).toNat = ptr.toNat - ptr.toNat % 8 := by
  have h : ptr &&& 0xfffffffffffffff8#64 = alignToDword ptr := rfl
  rw [h, alignToDword_toNat]

/-- Bit `k < 120` of the 15-byte window, read from the three aligned doublewords around it. -/
private theorem ll15_rb_bit (s : MachineState) (ptr : Word) (hmem : ptr.toNat + 24 ≤ 0x1000000)
    (k : Nat) (hk : k < 120) :
    (readBuffer s ptr.toNat 15).getLsbD k =
      (if 8 * (ptr.toNat % 8) + k < 64 then
        (s.getMem (ptr &&& 0xfffffffffffffff8#64)).getLsbD (8 * (ptr.toNat % 8) + k)
      else if 8 * (ptr.toNat % 8) + k < 128 then
        (s.getMem ((ptr &&& 0xfffffffffffffff8#64) + 8#64)).getLsbD (8 * (ptr.toNat % 8) + k - 64)
      else
        (s.getMem ((ptr &&& 0xfffffffffffffff8#64) + 16#64)).getLsbD (8 * (ptr.toNat % 8) + k - 128)) := by
  rw [readBuffer_getLsbD s ptr.toNat 15 k (by omega)]
  set A := ptr &&& 0xfffffffffffffff8#64 with hAdef
  have hA : A.toNat = ptr.toNat - ptr.toNat % 8 := ll15_A_toNat ptr
  have hal : A.toNat % 8 = 0 := by omega
  have hsplit : ptr.toNat + k / 8 =
      A.toNat + (8 * ((ptr.toNat % 8 + k / 8) / 8) + (ptr.toNat % 8 + k / 8) % 8) := by omega
  rw [hsplit, getByte_aligned_eq s A hal _ _ (Nat.mod_lt _ (by decide)) (by omega), extractByte_getLsbD]
  simp only [Nat.mod_lt k (by decide : 8 > 0), decide_true, Bool.true_and]
  have hm : (ptr.toNat % 8 + k / 8) / 8 = 0 ∨ (ptr.toNat % 8 + k / 8) / 8 = 1 ∨
      (ptr.toNat % 8 + k / 8) / 8 = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [hm, if_pos (by omega)]
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    congr 1; omega
  · rw [hm, if_neg (by omega), if_pos (by omega)]
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
      show (ptr.toNat % 8 + k / 8) % 8 * 8 + k % 8 = 8 * (ptr.toNat % 8) + k - 64 by omega]
  · rw [hm, if_neg (by omega), if_neg (by omega)]
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
      show (ptr.toNat % 8 + k / 8) % 8 * 8 + k % 8 = 8 * (ptr.toNat % 8) + k - 128 by omega]

private theorem ll15_sh (ptr : Word) : (ptr <<< 3).toNat % 64 = 8 * (ptr.toNat % 8) := by
  rw [BitVec.toNat_shiftLeft]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  rw [Nat.shiftLeft_eq]; omega

private theorem ll15_nsh (ptr : Word) :
    ((ptr <<< 3) ^^^ 0xffffffffffffffff#64).toNat % 64 = 63 - 8 * (ptr.toNat % 8) := by
  have hx : (ptr <<< 3) ^^^ 0xffffffffffffffff#64 = ~~~(ptr <<< 3) := by
    rw [show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
  have h1 := ll15_sh ptr
  have h2 := (ptr <<< 3).isLt
  rw [hx, BitVec.toNat_not]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at h2 ⊢
  omega

theorem vfLoadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_VF_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 24 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 17 17 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved vfLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hA : (ptr &&& 0xfffffffffffffff8#64).toNat = ptr.toNat - ptr.toNat % 8 := ll15_A_toNat ptr
  have hsub : CodeAt image base ll15Body := by
    simpa [ll15Body] using CodeAt.sub hcode 0 16 (by decide)
  have hst := symRun_reloc ll15Sym ll15Indep hsub s hpc (by
    simp only [Result.obligs, ll15Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    refine ⟨?_, ?_, ?_⟩ <;>
    · apply accessValid_of_nat
      · first
          | (rw [BitVec.add_zero, hA]; unfold MEMORY_BYTES; omega)
          | (rw [BitVec.toNat_add, hA]; simp only [BitVec.toNat_ofNat]; unfold MEMORY_BYTES; omega)
      · first
          | (rw [BitVec.add_zero, hA]; omega)
          | (rw [BitVec.toNat_add, hA]; simp only [BitVec.toNat_ofNat]; omega))
  set u := ll15Sym.res.st.toState s _ with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, ll15Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 16 rfl u hupc
  have hreg : RegsPreserved vfLe15Clob s u := SymState.regsPreserved ll15Pres s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil ll15Mem s _
  have hsh := ll15_sh ptr
  have hnsh := ll15_nsh ptr
  have ho : ptr.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [ll15Sym.res]) (by simp [ll15Sym.res]), ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, ll15Sym.res, RegFile.get, E.eval, BinOp.eval, ha0, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh, hnsh,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [ll15_funnel_bit _ _ _ _ ho hj, BitVec.getLsbD_extractLsb', ll15_rb_bit s ptr hmem (0 + j) (by omega)]
    simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h : 8 * (ptr.toNat % 8) + j < 64
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_pos (by omega)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, ll15Sym.res, RegFile.get, E.eval, BinOp.eval, ha0, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh, hnsh,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
    by_cases hj56 : j < 56
    · have h1 : 8 + j < 64 := by omega
      have h2 : ¬ 8 + j < 8 := by omega
      simp only [h1, h2, hj56, decide_true, decide_false, Bool.not_false, Bool.true_and,
        show 8 + j - 8 = j by omega]
      rw [ll15_funnel_bit _ _ _ _ ho hj, ll15_rb_bit s ptr hmem (64 + j) (by omega)]
      by_cases h : 8 * (ptr.toNat % 8) + j < 64
      · rw [if_pos h, if_neg (by omega), if_pos (by omega),
          show 8 * (ptr.toNat % 8) + (64 + j) - 64 = 8 * (ptr.toNat % 8) + j by omega]
        simp [hj]
      · rw [if_neg h, if_neg (by omega), if_neg (by omega),
          show 8 * (ptr.toNat % 8) + (64 + j) - 128 = 8 * (ptr.toNat % 8) + j - 64 by omega]
        simp [hj]
    · have h1 : ¬ 8 + j < 64 := by omega
      simp [h1, hj56]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg r hr
  · intro a; rw [MachineState.getMem_setPC, hmemU]

end ShrincsGolfCandidate.S2769.Machine.Le15
