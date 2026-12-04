import ShrincsGolfCandidate.V3.Compact2943.VerifyTailState
namespace ShrincsGolfCandidate.V3.Compact2943.VerifyTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon VerifyBlocks
set_option maxRecDepth 10000

private abbrev keepRegs : List Reg := [.x1,.x2,.x3,.x4,.x15,.x16,.x17]
private def masked (s : MachineState) (g : Reg) : Word :=
  if g = .x0 then s.regs .x0 else if g ∈ keepRegs then s.getReg g else if g = .x31 then 8192 else 0
private def standard (g : Reg) : Word := if g = .x31 then 8192 else (initialMachine.setReg .x2 16777216).regs g

private theorem clears (s : MachineState) : (store.res.toState s).regs = masked s := by
  funext g
  cases g <;> rfl

private theorem raw {s : MachineState} {g : Reg} (h : g≠.x0) : s.getReg g=s.regs g := by
  cases g <;> first | rfl | contradiction

private theorem projected {s : MachineState} (z : s.regs .x0=0)
    (saved : ∀ g∈keepRegs, s.getReg g=(initialMachine.setReg .x2 16777216).regs g) :
    masked s=standard := by
  funext g
  cases g <;> first | rfl | exact z | exact saved .x1 (by decide) | exact saved .x2 (by decide) | exact saved .x3 (by decide) | exact saved .x4 (by decide) | exact saved .x15 (by decide) | exact saved .x16 (by decide) | exact saved .x17 (by decide)

private theorem original (m : Message) (pk : PublicKey) (r : Wire.Long) :
    (VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,r))).regs=standard := by
  have h := (congrArg MachineState.regs (long_eq m pk r)).trans (loader_regs m pk r)
  let st := initialState Images.submission .verify (m,pk,r)
  change (fun g => if g == Reg.x31 then 8192 else st.regs g) = _
  change st.regs = _ at h
  rw [h]
  funext g
  cases g <;> rfl

theorem store_regs {m pk b j s} (st : StoreInputs m pk b j s) (r : Wire.Long) :
    (store.res.toState s).regs = (VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,r))).regs := by
  have h := (congrArg MachineState.regs (short_eq m pk b)).trans (loader_regs m pk b)
  apply (clears s).trans
  apply Eq.trans _ (original m pk r).symm
  apply projected
  · exact st.aux.x0.trans (congrFun h .x0)
  · intro g hg
    have nonzero : g ≠ .x0 := by
      intro eq
      subst g
      exact (by decide : Reg.x0∉keepRegs) hg
    exact (st.regs g hg).trans ((raw nonzero).trans (congrFun h g))

end ShrincsGolfCandidate.V3.Compact2943.VerifyTail
