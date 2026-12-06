import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

def savedReg : Fin 11 → Reg :=
  ![.x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s : MachineState) (p : Word) (caller : MachineState) : Prop :=
  ∀ j : Fin 11, s.getMem (p + BitVec.ofNat 64 (600 + 8 * j.val)) = caller.getReg (savedReg j)

def StackValid (p : Word) : Prop :=
  0x1340 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 688 ≤ MEMORY_BYTES

private theorem savedAddress_valid {p : Word} (hv : StackValid p) (j : Fin 11) :
    accessValid (p + BitVec.ofNat 64 (600 + 8 * j.val)) 8 = true := by
  have ha := hv.2.1
  have hr := hv.2.2
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

shrincs_block leafPrologue := symRun {} keygen_block_117c 0x117c#64 18

private theorem prologue_obligations (s : MachineState) (p : Word) (hv : StackValid p)
    (hsp : s.getReg .x2 = p + 688#64) :
    ∀ o ∈ leafPrologue.res.st.obl, o.holds s := by
  intro o ho
  simp only [leafPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_assoc]
  · exact savedAddress_valid hv 0
  · exact savedAddress_valid hv 1
  · exact savedAddress_valid hv 2
  · exact savedAddress_valid hv 3
  · exact savedAddress_valid hv 4
  · exact savedAddress_valid hv 5
  · exact savedAddress_valid hv 6
  · exact savedAddress_valid hv 7
  · exact savedAddress_valid hv 8
  · exact savedAddress_valid hv 9
  · exact savedAddress_valid hv 10

/-- Allocate the WOTS leaf frame and enter the seed routine with the
    address of its twenty-element seed array. -/
theorem enter (s : MachineState) (p : Word)
    (hv : StackValid p) (hsp : s.getReg .x2 = p + 688#64) (hpc : s.pc = keygen_pc_wots_leaf) :
    ∃ t, Steps keygenImage s 17 17 t ∧ t.pc = keygen_pc_wots_seeds ∧
      t.getReg .x1 = 0x11c0#64 ∧ t.getReg .x2 = p ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x8 = s.getReg .x10 ∧
      t.getReg .x11 = p + 48#64 ∧ t.getReg .x19 = p + 48#64 ∧ SavedAt t p s ∧
      RegsPreserved [.x1, .x2, .x8, .x11, .x19] s t ∧
      MemEqOutside [(p.toNat + 600, p.toNat + 688)] s t := by
  let t := leafPrologue.res.toState s
  have ho : leafPrologue.res.obligs s :=
    (Oblig.all_iff s _).mpr (prologue_obligations s p hv hsp)
  have hs : Steps keygenImage s 17 17 t :=
    symRun_sound leafPrologue codeAt_keygen_block_117c s hpc ho
  have hNewSp : t.getReg .x2 = p := by
    change s.getReg .x2 + 0xfffffffffffffd50#64 = p
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have hSeedPtr : t.getReg .x11 = p + 48#64 := by
    change s.getReg .x2 + 0xfffffffffffffd80#64 = _
    rw [hsp, BitVec.add_assoc]
    rfl
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, hs, rfl, rfl, hNewSp, rfl, rfl, hSeedPtr, hSeedPtr, ?_,
    Base.SymState.regsPreserved (st := leafPrologue.res.st) rfl s _, ?_⟩
  · intro j
    simp only [t, Result.toState_getMem]
    fin_cases j <;> simp (config := {decide := true}) [leafPrologue.res, memEval, Addr.eval,
      E.eval, savedReg, hsp, BitVec.add_assoc, hAdd]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat + 600, p.toNat + 688) (by simp)
    have hr := hv.2.2
    unfold MEMORY_BYTES at hr
    simp only [leafPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hsp, BitVec.add_assoc] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

private def leafReturnCode := (keygen_block_1298.drop 11).take 13
shrincs_block leafReturn := symRun {} leafReturnCode 0x12c4#64 14

/-- Restore the leaf's saved registers and return to the tree caller. -/
theorem finish (s caller : MachineState) (p : Word)
    (hv : StackValid p) (hpc : s.pc = 0x12c4#64) (hsp : s.getReg .x2 = p)
    (hm : SavedAt s p caller) :
    ∃ t, Steps keygenImage s 13 13 t ∧
      t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = p + 688#64 ∧
      (∀ j : Fin 11, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] s t ∧
      (∀ w, t.getMem w = s.getMem w) := by
  have hCode : CodeAt keygenImage 0x12c4#64 leafReturnCode :=
    Base.CodeAt.sub codeAt_keygen_block_1298 11 13 (by decide)
  have ho : leafReturn.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [leafReturn.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp]
    · exact savedAddress_valid hv 0
    · exact savedAddress_valid hv 1
    · exact savedAddress_valid hv 2
    · exact savedAddress_valid hv 3
    · exact savedAddress_valid hv 4
    · exact savedAddress_valid hv 5
    · exact savedAddress_valid hv 6
    · exact savedAddress_valid hv 7
    · exact savedAddress_valid hv 8
    · exact savedAddress_valid hv 9
    · exact savedAddress_valid hv 10
  let t := leafReturn.res.toState s
  refine ⟨t, symRun_sound leafReturn hCode s hpc ho, ?_, ?_, ?_,
    Base.SymState.regsPreserved (st := leafReturn.res.st) rfl s _, fun _ => rfl⟩
  · change s.getMem (s.getReg .x2 + 680#64) &&& ~~~1#64 = _
    rw [hsp, show s.getMem (p + 680#64) = caller.getReg .x1 from hm 10]
  · change s.getReg .x2 + 688#64 = _
    rw [hsp]
  · intro j
    fin_cases j
    · change s.getMem (s.getReg .x2 + 600#64) = _
      rw [hsp]
      exact hm 0
    · change s.getMem (s.getReg .x2 + 608#64) = _
      rw [hsp]
      exact hm 1
    · change s.getMem (s.getReg .x2 + 616#64) = _
      rw [hsp]
      exact hm 2
    · change s.getMem (s.getReg .x2 + 624#64) = _
      rw [hsp]
      exact hm 3
    · change s.getMem (s.getReg .x2 + 632#64) = _
      rw [hsp]
      exact hm 4
    · change s.getMem (s.getReg .x2 + 640#64) = _
      rw [hsp]
      exact hm 5
    · change s.getMem (s.getReg .x2 + 648#64) = _
      rw [hsp]
      exact hm 6
    · change s.getMem (s.getReg .x2 + 656#64) = _
      rw [hsp]
      exact hm 7
    · change s.getMem (s.getReg .x2 + 664#64) = _
      rw [hsp]
      exact hm 8
    · change s.getMem (s.getReg .x2 + 672#64) = _
      rw [hsp]
      exact hm 9
    · change s.getMem (s.getReg .x2 + 680#64) = _
      rw [hsp]
      exact hm 10

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafFrame
