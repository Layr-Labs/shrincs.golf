import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem
import ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter
import ShrincsGolfCandidate.F139_2846.Machine.SignChainLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainSetup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem
open ShrincsGolfCandidate.F139_2846.Machine.SignChainEnter (Args saved)
open ShrincsGolfCandidate.F139_2846.Machine.SignChainLoop (LoopState)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev frame : List (Nat × Nat) := [(0x1000, 0x1040), (0xfff168, 0xfff170)]
abbrev clobbers : List Reg := [.x2, .x7, .x10, .x11, .x12, .x13, .x15, .x16]

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

shrincs_block prep := pathRun {} signImage 0x3238#64 12 0x320c#64 init
shrincs_block args := pathRun {} signImage 0x324c#64 6 0x3238#64 SymState.init

/-- Set up the shared nonempty chain loop with the BGS tree stack pointer. -/
theorem prepare (s : MachineState) (p q base stride ta : Word) (start stop : Nat) (node : NodeC)
    (hp : SlotValid p) (hlo : treeStack.toNat ≤ p.toNat)
    (hlt : start < stop) (hstop : stop ≤ 12)
    (hpc : s.pc = 0x320c#64) (harg : Args s p q treeStack base stride ta start stop node)
    (hptr : s.getReg .x17 = p) :
    ∃ t, Steps signImage s 16 19 t ∧ t.pc = 0x324c#64 ∧
      LoopState t p (base + stride * BitVec.ofNat 64 start) stride ta
        (BitVec.ofNat 64 (stop - start)) node ∧
      t.getReg .x2 = 0xfff160#64 ∧ t.getMem (saved treeStack) = s.getReg .x8 ∧
      RegsPreserved clobbers s t ∧ MemEqOutside frame s t := by
  let u := prep.res.toState s
  let t := args.res.toState u
  have hinit : init.toState s 0x320c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact harg.stack.symm
  have h₁ := (pathRun_sound {} signImage 0x3238#64 s 12 0x320c#64 init
    prep.res prep (by simp [prep.res])).1
  rw [hinit] at h₁
  have hObl : ∀ o ∈ args.res.st.obl, o.holds u := by
    have he : u.getReg .x17 = p := hptr
    simpa [args.res, Oblig.holds, Addr.eval, E.eval, he] using slot_access p hp 2
  have h₂ := (pathRun_sound {} signImage 0x324c#64 u 6 0x3238#64 SymState.init
    args.res args hObl).1
  have hu : SymState.init.toState u 0x3238#64 = u := SymState.init_toState u
  rw [hu] at h₂
  have hm : MemEqOutside frame s u := fixed_frame s prep.res frame rfl
  have hslot : SlotAt u p node := slot_frame hp harg.slot hm (by
    intro rg hg
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> right <;> simp only [Prod.snd] <;> exact le_trans (by decide : _ ≤ treeStack.toNat) hlo)
  have hc : t.getReg .x13 = BitVec.ofNat 64 (stop - start) := by
    change s.getReg .x16 - s.getReg .x15 = _
    rw [harg.stop, harg.start, bv_ofNat_sub (by omega) (by omega)]
  have hh : t.getReg .x15 = base + stride * BitVec.ofNat 64 start := by
    change s.getReg .x14 * (s.getReg .x15 <<< 32 >>> 32) + s.getReg .x12 = _
    have hz : (BitVec.ofNat 64 start <<< 32 >>> 32 : Word) = BitVec.ofNat 64 start := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_shl_shr_toNat _ 32 (by decide), bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [harg.stride, harg.start, harg.header, hz, BitVec.add_comm]
  have hbit : t.getReg .x10 = u.getMem (p + 16#64) := by
    change u.getMem (u.getReg .x17 + 16#64) = _
    rw [show u.getReg .x17 = p from hptr]
  have hpadded : SignChainQuery.Padded t ta := ⟨harg.tree, rfl, rfl, rfl, rfl⟩
  have hregs : RegsPreserved clobbers s t := by
    have hreg₁ : RegsPreserved clobbers s u :=
      Base.SymState.regsPreserved (st := prep.res.st) rfl s _
    have hreg₂ : RegsPreserved clobbers u t :=
      Base.SymState.regsPreserved (st := args.res.st) rfl u _
    exact hreg₁.trans hreg₂ (fun _ h => h) (fun _ h => h)
  exact ⟨t, h₁.trans h₂, rfl, ⟨hptr, rfl, rfl, rfl, harg.stride, hh, hc, hslot,
    hbit.trans hslot.2.2, hpadded⟩, rfl, rfl, hregs, hm⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainSetup
