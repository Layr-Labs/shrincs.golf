import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

def savedReg : Fin 13 → Reg :=
  ![.x27, .x26, .x25, .x24, .x23, .x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s : MachineState) (p : Word) (caller : MachineState) : Prop :=
  ∀ j : Fin 13, s.getMem (p + BitVec.ofNat 64 (632 + 8 * j.val)) = caller.getReg (savedReg j)

def StackValid (p : Word) : Prop :=
  0x1320 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 736 ≤ MEMORY_BYTES

private theorem slot_valid {p : Word} (hv : StackValid p) {off : Nat}
    (hoff : off ≤ 728) (ha : off % 8 = 0) :
    accessValid (p + BitVec.ofNat 64 off) 8 = true := by
  have hp := hv.2.1
  have hh := hv.2.2
  apply accessValid_of_nat <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega

private theorem saved_valid {p : Word} (hv : StackValid p) (j : Fin 13) :
    accessValid (p + BitVec.ofNat 64 (632 + 8 * j.val)) 8 = true :=
  slot_valid hv (by have := j.isLt; omega) (by omega)

shrincs_block enterBlock := symRun {} sign_block_1eb0 0x1eb0#64 25

abbrev enterClobbers : List Reg := [.x1, .x2, .x8, .x9, .x14, .x19, .x20, .x21, .x22, .x23]
abbrev enterRanges (p : Word) : List (Nat × Nat) :=
  [(p.toNat + 24, p.toNat + 32), (p.toNat + 632, p.toNat + 736)]

structure AtSeeds (s t : MachineState) (p : Word) : Prop where
  pc : t.pc = sign_pc_wots_seeds
  returnAddr : t.getReg .x1 = 0x1f14#64
  sp : t.getReg .x2 = p
  layer : t.getReg .x21 = s.getReg .x10
  leaf : t.getReg .x9 = s.getReg .x11
  tree : t.getReg .x8 = s.getReg .x12
  len : t.getReg .x20 = s.getReg .x13
  last : t.getReg .x23 = s.getReg .x14
  seeds : t.getReg .x14 = p + 80#64
  digits : t.getReg .x22 = s.getReg .x15
  sig : t.getMem (p + 24#64) = s.getReg .x16
  prefixOnly : t.getReg .x19 = s.getReg .x17
  saved : SavedAt t p s
  regs : RegsPreserved enterClobbers s t
  mem : MemEqOutside (enterRanges p) s t

/-- Allocate the signing leaf frame and pass its seed array to the seed routine. -/
theorem enter (s : MachineState) (p : Word) (hv : StackValid p)
    (hsp : s.getReg .x2 = p + 736#64) (hpc : s.pc = sign_pc_wots_leaf) :
    ∃ t, Steps signImage s 25 25 t ∧ AtSeeds s t p := by
  let t := enterBlock.res.toState s
  have hvSig : accessValid (p + 24#64) 8 = true := slot_valid hv (off := 24) (by decide) (by decide)
  have ho : enterBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_assoc]
    · exact hvSig
    · exact saved_valid hv 0
    · exact saved_valid hv 1
    · exact saved_valid hv 2
    · exact saved_valid hv 3
    · exact saved_valid hv 4
    · exact saved_valid hv 5
    · exact saved_valid hv 6
    · exact saved_valid hv 7
    · exact saved_valid hv 8
    · exact saved_valid hv 9
    · exact saved_valid hv 10
    · exact saved_valid hv 11
    · exact saved_valid hv 12
  have hNewSp : t.getReg .x2 = p := by
    change s.getReg .x2 + 0xfffffffffffffd20#64 = p
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have hSeedPtr : t.getReg .x14 = p + 80#64 := by
    change s.getReg .x2 + 0xfffffffffffffd70#64 = _
    rw [hsp, BitVec.add_assoc]
    rfl
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound enterBlock codeAt_sign_block_1eb0 s hpc ho,
    ⟨rfl, rfl, hNewSp, rfl, rfl, rfl, rfl, rfl, hSeedPtr, rfl, ?_, rfl, ?_,
      Base.SymState.regsPreserved (st := enterBlock.res.st) rfl s _, ?_⟩⟩
  · simp (config := {decide := true}) [t, enterBlock.res, memEval, Addr.eval, E.eval,
      hsp, BitVec.add_assoc, hAdd]
  · intro j
    simp only [t, Result.toState_getMem]
    fin_cases j <;> simp (config := {decide := true}) [enterBlock.res, memEval, Addr.eval,
      E.eval, savedReg, hsp, BitVec.add_assoc, hAdd]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have hs := hw (p.toNat + 24, p.toNat + 32) (by simp)
    have h := hw (p.toNat + 632, p.toNat + 736) (by simp)
    have hr := hv.2.2
    unfold MEMORY_BYTES at hr
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hsp, BitVec.add_assoc] <;> intro he
    · simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at hs
      omega
    all_goals
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h
      omega

private def restoreCode : List (BitVec 32) := (sign_block_2090.drop 11).take 15
shrincs_block restoreBlock := symRun {} restoreCode 0x20bc#64 15

abbrev restoreClobbers : List Reg :=
  [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- Restore all saved registers after returning the leaf value in a0 and a1. -/
theorem finish (s caller : MachineState) (p : Word) (hv : StackValid p)
    (hpc : s.pc = 0x20bc#64) (hsp : s.getReg .x2 = p) (hm : SavedAt s p caller) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 736#64 ∧
      (∀ j : Fin 13, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved restoreClobbers s t ∧ t.mem = s.mem := by
  let t := restoreBlock.res.toState s
  have hCode : CodeAt signImage 0x20bc#64 restoreCode :=
    Base.CodeAt.sub codeAt_sign_block_2090 11 15 (by decide)
  have ho : restoreBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [restoreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Oblig.holds, Addr.eval, E.eval, hsp]
    · exact saved_valid hv 0
    · exact saved_valid hv 1
    · exact saved_valid hv 2
    · exact saved_valid hv 3
    · exact saved_valid hv 4
    · exact saved_valid hv 5
    · exact saved_valid hv 6
    · exact saved_valid hv 7
    · exact saved_valid hv 8
    · exact saved_valid hv 9
    · exact saved_valid hv 10
    · exact saved_valid hv 11
    · exact saved_valid hv 12
  refine ⟨t, symRun_sound restoreBlock hCode s hpc ho, ?_, ?_, ?_,
    Base.SymState.regsPreserved (st := restoreBlock.res.st) rfl s _, rfl⟩
  · change s.getMem (s.getReg .x2 + 728#64) &&& ~~~1#64 = _
    rw [hsp, show s.getMem (p + 728#64) = caller.getReg .x1 from hm 12]
  · change s.getReg .x2 + 736#64 = _
    rw [hsp]
  · intro j
    fin_cases j
    · change s.getMem (s.getReg .x2 + 632#64) = _
      rw [hsp]
      exact hm 0
    · change s.getMem (s.getReg .x2 + 640#64) = _
      rw [hsp]
      exact hm 1
    · change s.getMem (s.getReg .x2 + 648#64) = _
      rw [hsp]
      exact hm 2
    · change s.getMem (s.getReg .x2 + 656#64) = _
      rw [hsp]
      exact hm 3
    · change s.getMem (s.getReg .x2 + 664#64) = _
      rw [hsp]
      exact hm 4
    · change s.getMem (s.getReg .x2 + 672#64) = _
      rw [hsp]
      exact hm 5
    · change s.getMem (s.getReg .x2 + 680#64) = _
      rw [hsp]
      exact hm 6
    · change s.getMem (s.getReg .x2 + 688#64) = _
      rw [hsp]
      exact hm 7
    · change s.getMem (s.getReg .x2 + 696#64) = _
      rw [hsp]
      exact hm 8
    · change s.getMem (s.getReg .x2 + 704#64) = _
      rw [hsp]
      exact hm 9
    · change s.getMem (s.getReg .x2 + 712#64) = _
      rw [hsp]
      exact hm 10
    · change s.getMem (s.getReg .x2 + 720#64) = _
      rw [hsp]
      exact hm 11
    · change s.getMem (s.getReg .x2 + 728#64) = _
      rw [hsp]
      exact hm 12

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame
