import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

def savedReg : Fin 7 → Reg := ![.x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s : MachineState) (p : Word) (caller : MachineState) : Prop :=
  ∀ j : Fin 7, s.getMem (p + BitVec.ofNat 64 (8 * (j.val + 1))) = caller.getReg (savedReg j)

def StackValid (p : Word) : Prop :=
  0x1340 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 64 ≤ MEMORY_BYTES

theorem savedAddress_valid {p : Word} (hv : StackValid p) (j : Fin 7) :
    accessValid (p + BitVec.ofNat 64 (8 * (j.val + 1))) 8 = true := by
  have ha := hv.2.1
  have hr := hv.2.2
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

shrincs_block treePrologue := symRun {} keygen_block_1050 0x1050#64 11

private theorem prologue_obligations (s : MachineState) (p : Word) (hv : StackValid p)
    (hsp : s.getReg .x2 = p + 64#64) :
    treePrologue.res.obligs s := by
  have h0 := savedAddress_valid hv 0
  have h1 := savedAddress_valid hv 1
  have h2 := savedAddress_valid hv 2
  have h3 := savedAddress_valid hv 3
  have h4 := savedAddress_valid hv 4
  have h5 := savedAddress_valid hv 5
  have h6 := savedAddress_valid hv 6
  change accessValid (p + 8#64) 8 = true at h0
  change accessValid (p + 16#64) 8 = true at h1
  change accessValid (p + 24#64) 8 = true at h2
  change accessValid (p + 32#64) 8 = true at h3
  change accessValid (p + 40#64) 8 = true at h4
  change accessValid (p + 48#64) 8 = true at h5
  change accessValid (p + 56#64) 8 = true at h6
  simp (config := {decide := true}) [Result.obligs, treePrologue.res, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, hsp, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6]

/-- Allocate the 64-byte tree frame. The original return address and
    callee-saved registers occupy its upper seven words. -/
theorem enter (s : MachineState) (p : Word) (h : Word)
    (hv : StackValid p) (hsp : s.getReg .x2 = p + 64#64) (hpc : s.pc = keygen_pc_xmss_tree)
    (hHeight : s.getReg .x10 = h) :
    ∃ t, Steps keygenImage s 10 10 t ∧ t.pc = (if h = 0 then 0x1128#64 else 0x1078#64) ∧
      t.getReg .x2 = p ∧ t.getReg .x8 = s.getReg .x12 ∧ SavedAt t p s ∧
      RegsPreserved [.x2, .x8] s t ∧ MemEqOutside [(p.toNat, p.toNat + 64)] s t := by
  let t := treePrologue.res.toState s
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound treePrologue codeAt_keygen_block_1050 s hpc (prologue_obligations s p hv hsp),
    ?_, ?_, rfl, ?_, Base.SymState.regsPreserved (st := treePrologue.res.st) rfl s _, ?_⟩
  · simp [t, treePrologue.res, E.eval, CmpOp.eval, hHeight] <;> rfl
  · change s.getReg .x2 + 0xffffffffffffffc0#64 = p
    rw [hsp, BitVec.add_assoc]
    exact BitVec.add_zero p
  · intro j
    fin_cases j <;> simp (config := {decide := true}) [t, treePrologue.res, memEval, Addr.eval,
      E.eval, savedReg, hsp, BitVec.add_assoc, hAdd]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 64) (by simp)
    have hr := hv.2.2
    unfold MEMORY_BYTES at hr
    simp only [treePrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hsp, BitVec.add_assoc] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame
