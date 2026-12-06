import ShrincsGolfCandidate.F139_2846.Machine.SignHtLeafRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def saveCode := sign_block_22e4.take 14
shrincs_block saveBlock := symRun {} saveCode 0x22e4#64 14
shrincs_block restoreBlock := symRun {} sign_block_2568 0x2568#64 15

abbrev Valid (p : Word) : Prop := p.toNat % 8 = 0 ∧ p.toNat + 160 ≤ MEMORY_BYTES
abbrev range (p : Word) := [(p.toNat, p.toNat + 160)]
abbrev savedReg : Fin 13 → Reg := ![.x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s caller : MachineState) (p : Word) : Prop :=
  ∀ j : Fin 13, s.getMem (p + BitVec.ofNat 64 (56 + 8 * j.val)) = caller.getReg (savedReg j)

theorem access (p : Word) (hp : Valid p) (d : Nat) (hd : d ≤ 152) (hal : d % 8 = 0) :
    accessValid (p + BitVec.ofNat 64 d) 8 = true := by
  obtain ⟨hAlign, hBound⟩ := hp
  apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega

theorem save (s : MachineState) (p : Word) (hp : Valid p)
    (hpc : s.pc = sign_pc_xmss_sign_tree) (hsp : s.getReg .x2 = p + 160#64) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = 0x231c#64 ∧ t.getReg .x2 = p ∧
      SavedAt t s p ∧ RegsPreserved [.x2] s t ∧ MemEqOutside (range p) s t := by
  let t := saveBlock.res.toState s
  have htSp : t.getReg .x2 = p := by
    change s.getReg .x2 + 0xffffffffffffff60#64 = _
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have ho : saveBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_assoc]
    · exact access p hp 56 (by decide) (by decide)
    · exact access p hp 64 (by decide) (by decide)
    · exact access p hp 72 (by decide) (by decide)
    · exact access p hp 80 (by decide) (by decide)
    · exact access p hp 88 (by decide) (by decide)
    · exact access p hp 96 (by decide) (by decide)
    · exact access p hp 104 (by decide) (by decide)
    · exact access p hp 112 (by decide) (by decide)
    · exact access p hp 120 (by decide) (by decide)
    · exact access p hp 128 (by decide) (by decide)
    · exact access p hp 136 (by decide) (by decide)
    · exact access p hp 144 (by decide) (by decide)
    · exact access p hp 152 (by decide) (by decide)
  have hAdd (x y : Word) : p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound saveBlock (CodeAt.sub codeAt_sign_block_22e4 0 14 (by decide)) s hpc ho,
    rfl, htSp, ?_, SymState.regsPreserved (st := saveBlock.res.st) rfl s _, ?_⟩
  · intro j
    fin_cases j <;> simp (config := {decide := true}) [t, Result.toState_getMem, saveBlock.res,
      memEval, Addr.eval, E.eval, hsp, BitVec.add_assoc, hAdd, savedReg]
  · have hh := hp.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hhout := ha (p.toNat, p.toNat + 160) (by simp [range])
    rw [he] at hhout
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, BitVec.add_assoc] at hhout <;>
      simp only [Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega

private abbrev restored : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

theorem restore (s caller : MachineState) (p : Word) (hp : Valid p)
    (hpc : s.pc = 0x2568#64) (hSp : s.getReg .x2 = p) (hSaved : SavedAt s caller p) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = caller.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x2 = p + 160#64 ∧ (∀ j : Fin 13, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved restored s t ∧ t.mem = s.mem := by
  let t := restoreBlock.res.toState s
  have ho : restoreBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [restoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hSp] <;> exact access p hp _ (by decide) (by decide)
  have hRegs (j : Fin 13) : t.getReg (savedReg j) = s.getMem (p + BitVec.ofNat 64 (56 + 8 * j.val)) := by
    fin_cases j <;> change s.getMem (s.getReg .x2 + _) = _ <;> rw [hSp] <;> rfl
  refine ⟨t, symRun_sound restoreBlock codeAt_sign_block_2568 s hpc ho, ?_, ?_,
    fun j => (hRegs j).trans (hSaved j), SymState.regsPreserved (st := restoreBlock.res.st) rfl s _, rfl⟩
  · change s.getMem (s.getReg .x2 + 152#64) &&& ~~~1#64 = _
    rw [hSp]
    exact congrArg (· &&& ~~~1#64) (hSaved 12)
  · change s.getReg .x2 + 160#64 = _
    rw [hSp]

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame
