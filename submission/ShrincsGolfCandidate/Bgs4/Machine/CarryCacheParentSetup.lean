import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentStore

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option Elab.async false

shrincs_block parentSetupSym := symRun { noAlias := true } (block 164 30) 0x1000#64 35

theorem parentSetupIndep : allPcIndep (block 164 30) = true := rfl
theorem parentSetupPres : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] parentSetupSym.res.st.regs = true := rfl

def parentState (s : MachineState) : MachineState :=
  parentSetupSym.res.st.toState s (parentSetupSym.res.pc.eval s + (PC 164 - 0x1000#64))

def childAddr (n i off : Nat) : Word := BitVec.ofNat 64 (0x200000 + 32 * (n + i) + off)

theorem child_addr (n i off : Nat) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 i) <<< 5 + BitVec.ofNat 64 (2097152 + off) =
      childAddr n i off := by
  rw [bv_ofNat_add, bv_ofNat_shl, bv_ofNat_add]
  unfold childAddr
  congr 1
  norm_num only [Nat.reducePow]
  omega

theorem child_valid (n i off : Nat) (hn : n ≤ 256) (hi : i < n)
    (ho : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) : accessValid (childAddr n i off) 8 = true := by
  apply accessValid_of_nat
  all_goals have hsmall : 2097152 + 32 * (n + i) + off < 2 ^ 64 := by rcases ho with rfl | rfl | rfl | rfl <;> omega
  all_goals simp only [childAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
  · unfold MEMORY_BYTES; rcases ho with rfl | rfl | rfl | rfl <;> omega
  · rcases ho with rfl | rfl | rfl | rfl <;> omega

theorem child_ne (n i off small : Nat) (hn : n ≤ 256) (hi : i < n) (ho : off ≤ 24)
    (hs : small < 0x200000) : childAddr n i off ≠ BitVec.ofNat 64 small := by
  intro he
  have he := congrArg BitVec.toNat he
  simp only [childAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2097152 + 32 * (n + i) + off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show small < 2 ^ 64 by omega)] at he
  omega

theorem parent_setup {image : Image} (lay : Layout image) (n i level : Nat)
    (hn : n ≤ 256) (hi : i < n)
    (s : MachineState) (hpc : s.pc = PC 164)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 level) :
    Steps image s 30 30 (parentState s) ∧ (parentState s).pc = PC 194 ∧
      (parentState s).getReg .x5 = 0#64 ∧ (parentState s).getReg .x10 = ADDR_HBUF ∧
      (parentState s).getReg .x11 = 64#64 ∧ (parentState s).getReg .x12 = ADDR_HOUT ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s (parentState s) ∧
      MemEqOutside [(0x1000, 0x1040)] s (parentState s) := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have ha0 := child_addr n i 0
  have ha8 := child_addr n i 8
  have ha16 := child_addr n i 16
  have ha24 := child_addr n i 24
  have hobl : parentSetupSym.res.obligs s := by
    simp only [Result.obligs, parentSetupSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h22, h23, h5, ha0, ha8, ha16, ha24, BitVec.add_zero,
      List.all_cons, List.all_nil, Bool.and_true]
    simp [child_valid n i 0 hn hi (by simp), child_valid n i 8 hn hi (by simp),
      child_valid n i 16 hn hi (by simp), child_valid n i 24 hn hi (by simp),
      child_ne n i 8 4112 hn hi (by decide) (by decide),
      child_ne n i 16 4112 hn hi (by decide) (by decide),
      child_ne n i 16 4120 hn hi (by decide) (by decide),
      child_ne n i 24 4112 hn hi (by decide) (by decide),
      child_ne n i 24 4120 hn hi (by decide) (by decide),
      child_ne n i 24 4128 hn hi (by decide) (by decide)]
  have hs := symRun_reloc parentSetupSym parentSetupIndep (lay.slice 164 30 (by decide)) s hpc hobl
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved parentSetupPres s _, ?_⟩
  · change 0x1078#64 + (PC 164 - 0x1000#64) = PC 194
    decide
  · rfl
  · rfl
  · rfl
  · rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [parentSetupSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
