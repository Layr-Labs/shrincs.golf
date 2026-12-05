import ShrincsGolfCandidate.Bgs4.Machine.Base

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (WOTS_HIT_K * htW1 l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (htW0 l) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (htW1 l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l)

def initTablesClob : List Reg := [.x5, .x6, .x7]
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

set_option maxRecDepth 100000 in
private def itBlkAll : List (BitVec 32) := (initTablesCode.drop 0).take 97

set_option maxRecDepth 100000 in
shrincs_block itSymAll := symRun {} itBlkAll 0x1000#64 110

set_option maxRecDepth 100000 in
private theorem itIndepAll : allPcIndep itBlkAll = true := rfl

set_option maxRecDepth 100000 in
private theorem itPresAll : regFilePreserved initTablesClob itSymAll.res.st.regs = true := rfl

set_option maxRecDepth 100000 in
private theorem itMemIn :
    ∀ kv ∈ itSymAll.res.st.mem,
      kv.1.base = none ∧ (kv.1.off.toNat = 4896 ∨ (11264 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 11776)) := by
  decide

private theorem itOutAll (s : MachineState) (pc : Word) :
    MemEqOutside initTablesMem s (itSymAll.res.st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hkv a ha
  obtain ⟨hb, hoff⟩ := itMemIn kv hkv
  have h0 := ha (0x1320, 0x1328) (by simp [initTablesMem])
  have h1 := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
  intro heq
  have htn : a.toNat = kv.1.off.toNat := by simp [Addr.eval, hb] at heq; simp [heq]
  simp at h0 h1
  omega

set_option maxRecDepth 100000 in
private theorem itCcapVal (s : MachineState) (pc : Word) :
    (itSymAll.res.st.toState s pc).getMem 0x1320#64 = 0x0008070706050403#64 := by
  simp [SymState.toState_getMem, itSymAll.res, memEval, Addr.eval, E.eval]

set_option maxRecDepth 100000 in
private theorem itHtVals (s : MachineState) (pc : Word) :
    HtParamsTableAt (itSymAll.res.st.toState s pc) := by
  intro l hl
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
  · simp only [SymState.toState_getMem, itSymAll.res, memEval, Addr.eval, E.eval, ADDR_HT_PARAMS]
    simp [htHeight, htL, htW, htV, htW0, htW1, htL0, htL1, htMaxCtr, htRadix, htOthBase, htAuthBase, htN,
      WOTS_HIT_K]

set_option maxRecDepth 100000 in
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) :
    ∃ t : MachineState,
      Steps image s 98 137 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsubAll : CodeAt image base itBlkAll := by
    simpa [itBlkAll] using CodeAt.sub hcode 0 97 (by decide)
  have hret_code : initTablesCode[97]? = some 0x00008067#32 := rfl
  have hstAll := symRun_reloc itSymAll itIndepAll hsubAll s hpc trivial
  set s1 := itSymAll.res.st.toState s (itSymAll.res.pc.eval s + (base - 0x1000#64))
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 97) := by
    simp only [s1, SymState.toState_pc, itSymAll.res, E.eval]
    exact bv_reloc_pc0 base 0x184#64
  have hr1 : RegsPreserved initTablesClob s s1 := SymState.regsPreserved itPresAll s _
  have hm1 : MemEqOutside initTablesMem s s1 := itOutAll s _
  have hstRet := Steps.of_ret hcode 97 hret_code s1 hs1_pc
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstAll.trans hstRet) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hr1 .x1 (by decide)],
    ?_, ?_,
    hr1.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC]; exact hm1 a ha⟩
  · intro j hj
    dsimp only [t]
    unfold MachineState.getByte
    rw [MachineState.getMem_setPC]
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [show alignToDword (ADDR_CCAP + BitVec.ofNat 64 _) = 0x1320#64 by decide, itCcapVal]
      decide
  · intro l hl
    have hv := itHtVals s (itSymAll.res.pc.eval s + (base - 0x1000#64)) l hl
    simpa only [t, s1, MachineState.getMem_setPC] using hv

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
