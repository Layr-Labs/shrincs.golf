import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankDigit
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

open private rankBits from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private def saveCode := sign_block_20f8.take 14
private def parametersCode := (sign_block_20f8.drop 14).take 15
private def restoreCode := (sign_block_2244.drop 1).take 15

shrincs_block saveBlock := symRun {} saveCode 0x20f8#64 14
shrincs_block parameterBlock := symRun {} parametersCode 0x2130#64 15
shrincs_block restoreBlock := symRun {} restoreCode 0x2248#64 15

abbrev StackValid (p : Word) : Prop := p.toNat % 8 = 0 ∧ p.toNat + 112 ≤ MEMORY_BYTES
abbrev savedReg : Fin 13 → Reg :=
  ![.x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s caller : MachineState) (p : Word) : Prop :=
  ∀ j : Fin 13, s.getMem (p + BitVec.ofNat 64 (8 + 8 * j.val)) = caller.getReg (savedReg j)

abbrev stackRange (p : Word) := [(p.toNat, p.toNat + 112)]

private theorem stack_access (p : Word) (hp : StackValid p) (j : Fin 13) :
    accessValid (p + BitVec.ofNat 64 (8 + 8 * j.val)) 8 = true := by
  have ⟨ha, hh⟩ := hp
  have hj := j.isLt
  apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega

private theorem save (s : MachineState) (p : Word) (hp : StackValid p)
    (hpc : s.pc = sign_pc_unrank_wots) (hsp : s.getReg .x2 = p + 112#64) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = 0x2130#64 ∧ t.getReg .x2 = p ∧
      SavedAt t s p ∧ RegsPreserved [.x2] s t ∧ MemEqOutside (stackRange p) s t := by
  let t := saveBlock.res.toState s
  have htSp : t.getReg .x2 = p := by
    change s.getReg .x2 + 0xffffffffffffff90#64 = _
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have ho : saveBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_assoc]
    · exact stack_access p hp 0
    · exact stack_access p hp 1
    · exact stack_access p hp 2
    · exact stack_access p hp 3
    · exact stack_access p hp 4
    · exact stack_access p hp 5
    · exact stack_access p hp 6
    · exact stack_access p hp 7
    · exact stack_access p hp 8
    · exact stack_access p hp 9
    · exact stack_access p hp 10
    · exact stack_access p hp 11
    · exact stack_access p hp 12
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound saveBlock (CodeAt.sub codeAt_sign_block_20f8 0 14 (by decide)) s hpc ho,
    rfl, htSp, ?_, SymState.regsPreserved (st := saveBlock.res.st) rfl s _, ?_⟩
  · intro j
    fin_cases j <;> simp (config := {decide := true}) [t, Result.toState_getMem, saveBlock.res,
      memEval, Addr.eval, E.eval, hsp, BitVec.add_assoc, hAdd, savedReg]
  · have hh := hp.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hhout := ha (p.toNat, p.toNat + 112) (by simp)
    rw [he] at hhout
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, BitVec.add_assoc] at hhout <;>
      simp only [Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega

abbrev widthAddr (l : Fin 4) := BitVec.ofNat 64 (0xfff788 + 8 * l.val)
abbrev lengthAddr (l : Fin 4) := BitVec.ofNat 64 (0xfff768 + 8 * l.val)
abbrev weightAddr (l : Fin 4) := BitVec.ofNat 64 (0xfff808 + 8 * l.val)

structure ParametersAt (s : MachineState) (l : Fin 4) : Prop where
  width : (s.getMem (widthAddr l)).truncate 32 = BitVec.ofNat 32 (htW l)
  length : s.getMem (lengthAddr l) = BitVec.ofNat 64 (htL l)
  weight : (s.getMem (weightAddr l)).truncate 32 = BitVec.ofNat 32 (htTargetSum l)

abbrev parameterClobbers := [Reg.x9, .x10, .x11, .x12, .x18, .x19, .x20, .x23]

private theorem parameters (s : MachineState) (l : Fin 4)
    (hpc : s.pc = 0x2130#64) (hLayer : s.getReg .x10 = BitVec.ofNat 64 l.val) (h : ParametersAt s l) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = 0x216c#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 (htW l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x23 = BitVec.ofNat 64 (htTargetSum l) ∧ rankBits t = (s.getReg .x12 ++ s.getReg .x11) ∧
      RegsPreserved parameterClobbers s t ∧ t.mem = s.mem := by
  let t := parameterBlock.res.toState s
  have hWidth : (s.getReg .x10 <<< 3) + 0xfff788#64 = widthAddr l := by
    rw [hLayer]
    fin_cases l <;> decide
  have hLen : (s.getReg .x10 <<< 3) + 0xfff768#64 = lengthAddr l := by
    rw [hLayer]
    fin_cases l <;> decide
  have hSum : (s.getReg .x10 <<< 3) + 0xfff808#64 = weightAddr l := by
    rw [hLayer]
    fin_cases l <;> decide
  have ho : parameterBlock.res.obligs s := by
    simp [Result.obligs, parameterBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hLayer]
    fin_cases l <;> decide
  refine ⟨t, symRun_sound parameterBlock (CodeAt.sub codeAt_sign_block_20f8 14 15 (by decide)) s hpc ho, rfl,
    ?_, ?_, ?_, rfl, SymState.regsPreserved (st := parameterBlock.res.st) rfl s _, rfl⟩
  · change ((s.getMem ((s.getReg .x10 <<< 3) + 0xfff788#64)).truncate 32).signExtend 64 = _
    rw [hWidth, h.width]
    fin_cases l <;> decide
  · change s.getMem ((s.getReg .x10 <<< 3) + 0xfff768#64) = _
    rw [hLen, h.length]
  · change ((s.getMem ((s.getReg .x10 <<< 3) + 0xfff808#64)).truncate 32).signExtend 64 = _
    rw [hSum, h.weight]
    fin_cases l <;> decide

abbrev entryClobbers := Reg.x2 :: parameterClobbers

/-- Save the caller frame and load the layer's width, length and digit sum. -/
theorem enter (s : MachineState) (p : Word) (l : Fin 4) (hp : StackValid p)
    (hsep : p.toNat + 112 ≤ 0xfff768)
    (hpc : s.pc = sign_pc_unrank_wots) (hsp : s.getReg .x2 = p + 112#64)
    (hLayer : s.getReg .x10 = BitVec.ofNat 64 l.val) (h : ParametersAt s l) :
    ∃ t, Steps signImage s 29 29 t ∧ t.pc = 0x216c#64 ∧ t.getReg .x2 = p ∧
      t.getReg .x19 = BitVec.ofNat 64 (htW l) ∧ t.getReg .x20 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x23 = BitVec.ofNat 64 (htTargetSum l) ∧ rankBits t = (s.getReg .x12 ++ s.getReg .x11) ∧
      SavedAt t s p ∧ RegsPreserved entryClobbers s t ∧ MemEqOutside (stackRange p) s t := by
  obtain ⟨u, hsu, huPc, huSp, huSave, huReg, huMem⟩ := save s p hp hpc hsp
  have hKeep (a : Word) (ha : 0xfff768 ≤ a.toNat) : u.getMem a = s.getMem a := by
    apply huMem
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact Or.inr (hsep.trans ha)
  have hu : ParametersAt u l := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hKeep _ (by fin_cases l <;> decide)]; exact h.width
    · rw [hKeep _ (by fin_cases l <;> decide)]; exact h.length
    · rw [hKeep _ (by fin_cases l <;> decide)]; exact h.weight
  obtain ⟨t, hut, htPc, htW, htL, htSum, htRank, htReg, htMem⟩ :=
    parameters u l huPc ((huReg .x10 (by decide)).trans hLayer) hu
  refine ⟨t, hsu.trans hut, htPc, (htReg .x2 (by decide)).trans huSp, htW, htL, htSum, ?_,
    by simpa only [SavedAt, MachineState.getMem, htMem] using huSave,
    huReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x), ?_⟩
  · rw [htRank, huReg .x12 (by decide), huReg .x11 (by decide)]
  · simpa only [MemEqOutside, MachineState.getMem, htMem] using huMem

abbrev restoreClobbers : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- Once there are no suffix digits left, write the remaining sum as the
    final digit and restore the caller frame. -/
theorem finish (s caller : MachineState) (p dst : Word) (sum : Nat)
    (hp : StackValid p) (hpc : s.pc = 0x2244#64) (hSp : s.getReg .x2 = p)
    (hDst : s.getReg .x13 = dst) (hAccess : accessValid dst 1 = true)
    (hSum : s.getReg .x23 = BitVec.ofNat 64 sum) (hs : sum ≤ 69) (hSave : SavedAt s caller p)
    (hsep : (alignToDword dst).toNat < p.toNat ∨ p.toNat + 112 ≤ (alignToDword dst).toNat) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 112#64 ∧ t.getByte dst = BitVec.ofNat 8 sum ∧
      (∀ j : Fin 13, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      (∀ a, a ≠ alignToDword dst → t.getMem a = s.getMem a) ∧
      (∀ a ≠ dst, t.getByte a = s.getByte a) ∧ RegsPreserved restoreClobbers s t := by
  have hFetch : fetch signImage s = some (.base (.SB .x13 .x23 0#12)) :=
    CodeAt.fetch_at codeAt_sign_block_2244 0 _ rfl s (by simpa using hpc)
  have hAddr : s.getReg .x13 + signExtend12 0#12 = dst := by change s.getReg .x13 + 0#64 = dst; rw [BitVec.add_zero, hDst]
  let u := (s.setByte (s.getReg .x13 + signExtend12 0#12) ((s.getReg .x23).truncate 8)).setPC (s.pc + 4#64)
  have hsu : Steps signImage s 1 1 u := Steps.of_sb hFetch (by rw [hAddr]; exact hAccess)
  have hNat : (s.getReg .x23).truncate 8 = BitVec.ofNat 8 sum := by
    rw [hSum]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have huMem : u.mem = (s.setByte dst (BitVec.ofNat 8 sum)).mem := by
    change (s.setByte _ _).mem = _
    rw [hAddr, hNat]
  have huPc : u.pc = 0x2248#64 := by change s.pc + 4#64 = _; rw [hpc]; rfl
  have huSp : u.getReg .x2 = p := hSp
  have huSave : SavedAt u caller p := by
    intro j
    have hj := j.isLt
    have hh := hp.2
    trans s.getMem (p + BitVec.ofNat 64 (8 + 8 * j.val))
    · have hNe : p + BitVec.ofNat 64 (8 + 8 * j.val) ≠ alignToDword dst := by
        intro he
        have hNat := congrArg BitVec.toNat he
        rw [address_toNat p _ (by omega)] at hNat
        omega
      change u.getMem _ = _
      rw [show u.getMem (p + BitVec.ofNat 64 (8 + 8 * j.val)) =
        (s.setByte dst (BitVec.ofNat 8 sum)).getMem (p + BitVec.ofNat 64 (8 + 8 * j.val)) from by
          simp only [MachineState.getMem, huMem]]
      simp only [MachineState.setByte, MachineState.getMem_setMem_ne hNe]
    · exact hSave j
  let t := restoreBlock.res.toState u
  have ho : restoreBlock.res.obligs u := by
    apply (Oblig.all_iff u _).mpr
    intro o ho
    simp only [restoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, huSp]
    · exact stack_access p hp 0
    · exact stack_access p hp 1
    · exact stack_access p hp 2
    · exact stack_access p hp 3
    · exact stack_access p hp 4
    · exact stack_access p hp 5
    · exact stack_access p hp 6
    · exact stack_access p hp 7
    · exact stack_access p hp 8
    · exact stack_access p hp 9
    · exact stack_access p hp 10
    · exact stack_access p hp 11
    · exact stack_access p hp 12
  have hut := symRun_sound restoreBlock (CodeAt.sub codeAt_sign_block_2244 1 15 (by decide)) u huPc ho
  have htSave (j : Fin 13) : t.getReg (savedReg j) = caller.getReg (savedReg j) := by
    have hJ : t.getReg (savedReg j) = u.getMem (p + BitVec.ofNat 64 (8 + 8 * j.val)) := by
      fin_cases j <;> change u.getMem (u.getReg .x2 + _) = _ <;> rw [huSp] <;> rfl
    exact hJ.trans (huSave j)
  refine ⟨t, hsu.trans hut, ?_, ?_, ?_, htSave, ?_, ?_, ?_⟩
  · change u.getMem (u.getReg .x2 + 104#64) &&& ~~~1#64 = _
    rw [huSp, show u.getMem (p + 104#64) = caller.getReg .x1 from huSave 12]
  · change u.getReg .x2 + 112#64 = _
    rw [huSp]
  · have htMem : t.mem = (s.setByte dst (BitVec.ofNat 8 sum)).mem := huMem
    have he : t.getByte dst = (s.setByte dst (BitVec.ofNat 8 sum)).getByte dst := by
      simp only [MachineState.getByte, MachineState.getMem, htMem]
    exact he.trans (getByte_setByte_eq _ _ _)
  · intro a ha
    trans (s.setByte dst (BitVec.ofNat 8 sum)).getMem a
    · change u.mem a = _
      rw [huMem]
      rfl
    · simp only [MachineState.setByte, MachineState.getMem_setMem_ne ha]
  · intro a ha
    have htMem : t.mem = (s.setByte dst (BitVec.ofNat 8 sum)).mem := huMem
    have he : t.getByte a = (s.setByte dst (BitVec.ofNat 8 sum)).getByte a := by
      simp only [MachineState.getByte, MachineState.getMem, htMem]
    exact he.trans (getByte_setByte_ne _ _ _ _ ha)
  · exact SymState.regsPreserved (st := restoreBlock.res.st) rfl u _

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame
