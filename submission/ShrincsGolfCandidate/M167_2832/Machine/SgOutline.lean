import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` outlined straight-line helpers of the sign image (`SgOutline.lean`)

A run of instructions that occurs at several sites is moved to one helper `W ; ret` and each site becomes
`jal ra, helper` (`ra` is dead at every site: each function reloads it from its frame).  The proofs keep the
site's original symbolic block `V = P ++ W ++ Q` as a *virtual* block: the machine runs `P`, the call, `W`,
`ret`, `Q`, and ends in the state of `V` except for `ra`.  `ms_ext` proves that state equality field by field;
`Steps.of_jal_ra_over` lets a following `jal ra` absorb the changed `ra`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgOutline

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-- Field-wise equality of machine states. -/
theorem ms_ext (a b : MachineState) (hr : a.regs = b.regs) (hm : a.mem = b.mem) (hc : a.code = b.code)
    (hp : a.pc = b.pc) (h1 : a.committed = b.committed) (h2 : a.publicValues = b.publicValues)
    (h3 : a.privateInput = b.privateInput) (h4 : a.inputBufBase = b.inputBufBase) : a = b := by
  cases a; cases b; simp_all

/-- Register files agree when every `getReg` does (and the stored `x0`). -/
theorem regs_eq_of_getReg (a b : MachineState) (h0 : a.regs .x0 = b.regs .x0) (h : ∀ r, a.getReg r = b.getReg r) :
    a.regs = b.regs := by
  funext r
  by_cases hr : r = .x0
  · subst hr; exact h0
  · have hg := h r
    cases r <;> first | exact absurd rfl hr | exact hg

/-- `jal ra, off` from a state whose `ra` was changed: the call overwrites `ra`, so the result is that of the
unchanged state. -/
theorem Steps.of_jal_ra_over {image : Image} {u : MachineState} {off : BitVec 21}
    (hf : fetch image u = some (.base (.JAL .x1 off))) (v : Word) :
    Steps image (u.setReg .x1 v) 1 1 ((u.setReg .x1 (u.pc + 4#64)).setPC (u.pc + signExtend21 off)) := by
  have h := Steps.of_jal_ra (image := image) (s := u.setReg .x1 v) (off := off) hf
  have he : (((u.setReg .x1 v).setReg .x1 ((u.setReg .x1 v).pc + 4#64)).setPC ((u.setReg .x1 v).pc + signExtend21 off)) =
      ((u.setReg .x1 (u.pc + 4#64)).setPC (u.pc + signExtend21 off)) := by
    apply ms_ext <;> first | rfl | (funext r; cases r <;> rfl)
  rwa [he] at h

/-- The six loads of `ld6` as a symbolic block. -/
def ld6W : List (BitVec 32) := CODE_ld6.take 6
shrincs_block ld6WSym := symRun {} ld6W 0x1000#64 8
theorem ld6IndepW : allPcIndep ld6W = true := rfl

/-- A call site `jal ra, ld6` at word `k` of `code`: the call, the six loads and the return.  The result is the
state of the six loads run in place (from the state after the `jal`), continuing at word `k + 1`. -/
theorem ld6_call {image : Image} {base hb : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (hld : CodeAt image hb CODE_ld6) (k : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[k]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k))
    (htgt : base + BitVec.ofNat 64 (4 * k) + signExtend21 off = hb)
    (hobl : ld6WSym.res.obligs ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))) :
    Steps image s 8 8
      ((ld6WSym.res.st.toState ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))
        (hb + BitVec.ofNat 64 (4 * 6))).setPC (base + BitVec.ofNat 64 (4 * (k + 1)))) := by
  have hJ := Steps.of_jal_ra (image := image) (s := s) (off := off) (by rw [CodeAt.fetch_at hcode k w hw s hpc, hd])
  have hBpc : ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)).pc = hb := by
    show s.pc + signExtend21 off = _; rw [hpc, htgt]
  have hsubW : CodeAt image hb ld6W := by
    have h := CodeAt.sub hld 0 6 (by decide)
    rwa [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at h
  have hW := symRun_reloc ld6WSym ld6IndepW hsubW _ hBpc hobl
  have hpcW : ld6WSym.res.pc.eval ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) + (hb - 0x1000#64) =
      hb + BitVec.ofNat 64 (4 * 6) := by
    dsimp only [ld6WSym.res, E.eval]; bv_omega
  rw [hpcW] at hW
  have hR := Steps.of_ret hld 6 rfl
    (ld6WSym.res.st.toState ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) (hb + BitVec.ofNat 64 (4 * 6))) rfl
  have hra : (ld6WSym.res.st.toState ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))
      (hb + BitVec.ofNat 64 (4 * 6))).getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [SymState.toState_getReg]; dsimp only [ld6WSym.res, RegFile.get, E.eval]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc, BitVec.add_assoc,
      show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact bv_ret_align hcode (k + 1)
  rw [hra] at hR
  exact Steps.of_eq ((hJ.trans hW).trans hR) rfl rfl

end ShrincsGolfCandidate.M167_2832.Machine.SgOutline
