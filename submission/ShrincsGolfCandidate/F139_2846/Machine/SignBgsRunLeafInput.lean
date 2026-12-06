import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafInput

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (leafHeader)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (childSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev childFrame : List (Nat × Nat) := [(0xfff240, 0xfff258)]
abbrev inputClobbers : List Reg := [.x2, .x10, .x11, .x12, .x25]

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

shrincs_block leafBranch := symRun {} sign_block_2c50 0x2c50#64 3
shrincs_block childClear := symRunAux {} sign_block_2c58 0x2c58#64 6 init
shrincs_block childRead := symRunAux {} sign_block_2c6c 0x2c6c#64 7 init
shrincs_block header := symRunAux {} sign_block_2c84 0x2c84#64 5 init
shrincs_block guardBranch := symRun {} sign_block_2c94 0x2c94#64 3
shrincs_block noGuard := pathRun {} signImage 0x2e24#64 4 0x2e18#64 SymState.init

theorem leaf_branch (s : MachineState) (r i : Nat) (hi : i ≤ 2 ^ rowDepth r)
    (hpc : s.pc = 0x2c50#64)
    (hcount : s.getReg .x27 = BitVec.ofNat 64 i) (hdepth : s.getReg .x8 = BitVec.ofNat 64 (rowDepth r)) :
    let t := leafBranch.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = (if i < 2 ^ rowDepth r then 0x2c58#64 else 0x2eb8#64) ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨symRun_sound leafBranch codeAt_sign_block_2c50 s hpc (by simp [Result.obligs, leafBranch.res, Oblig.all]),
    ?_, Base.SymState.regsPreserved (st := leafBranch.res.st) rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, leafBranch.res, E.eval, CmpOp.eval, BinOp.eval, hcount, hdepth, rowDepth]
  by_cases hr : r = 11
  · simp only [rowDepth, if_pos hr] at hi ⊢
    change i ≤ 8 at hi
    interval_cases i <;> decide
  · simp only [rowDepth, if_neg hr] at hi ⊢
    change i ≤ 16 at hi
    interval_cases i <;> decide

private theorem init_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hsp : s.getReg .x2 = treeStack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

/-- Load the child from the previous owner row, or install the zero child
when processing the last round. -/
theorem child (s : MachineState) (next p : Word) (x : NodeC)
    (hpc : s.pc = 0x2c58#64) (hsp : s.getReg .x2 = treeStack)
    (hn : s.getMem 0xfff1d8#64 = next) (hp : s.getReg .x22 = p)
    (hchild : if next = 0#64 then x = zeroNodeC else
      SlotValid p ∧ (p.toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ p.toNat) ∧ SlotAt s p x) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 11 ∧ t.pc = 0x2c84#64 ∧
      t.getReg .x2 = treeStack ∧ SlotAt t childSlot x ∧ RegsPreserved inputClobbers s t ∧ MemEqOutside childFrame s t := by
  let u := childClear.res.toState s
  have h₁ := (symRunAux_sound {} signImage s sign_block_2c58 0x2c58#64 6 init
    childClear.res childClear codeAt_sign_block_2c58 (by simp [childClear.res])).1
  rw [init_eq s _ hpc hsp] at h₁
  have huPc : u.pc = if next = 0#64 then 0x2c84#64 else 0x2c6c#64 := by
    simp [u, Result.toState_pc, childClear.res, E.eval, CmpOp.eval, hn]
  have huMem : MemEqOutside childFrame s u := fixed_frame s childClear.res childFrame rfl
  have huReg : RegsPreserved inputClobbers s u :=
    Base.SymState.regsPreserved (st := childClear.res.st) rfl s _
  by_cases he : next = 0#64
  · rw [if_pos he] at hchild huPc
    subst x
    exact ⟨u, 5, h₁, by decide, huPc, rfl, ⟨rfl, rfl, rfl⟩, huReg, huMem⟩
  · rw [if_neg he] at hchild huPc
    obtain ⟨hv, hsep, hslot⟩ := hchild
    have huPtr : u.getReg .x22 = p := hp
    have huSlot : SlotAt u p x := slot_frame hv hslot huMem (fun rg hrg => by
      have hh := List.mem_singleton.mp hrg
      subst rg
      exact hsep)
    have hObl : ∀ o ∈ childRead.res.st.obl, o.holds u := by
      have h0 := slot_access p hv 0
      have h1 := slot_access p hv 1
      have h2 := slot_access p hv 2
      apply (Oblig.all_iff _ _).mp
      simpa (config := {decide := true}) [childRead.res, Oblig.holds, Oblig.all, Addr.eval, E.eval,
        huPtr] using And.intro h2 (And.intro h1 (show accessValid p 8 = true by simpa using h0))
    let t := childRead.res.toState u
    have h₂ := (symRunAux_sound {} signImage u sign_block_2c6c 0x2c6c#64 7 init
      childRead.res childRead codeAt_sign_block_2c6c hObl).1
    rw [init_eq u _ huPc rfl] at h₂
    have htSlot : SlotAt t childSlot x := by
      obtain ⟨h0, h1, h2⟩ := huSlot
      exact ⟨by change u.getMem (u.getReg .x22) = _; rwa [huPtr],
        by change u.getMem (u.getReg .x22 + 8#64) = _; rwa [huPtr],
        by change u.getMem (u.getReg .x22 + 16#64) = _; rwa [huPtr]⟩
    have htReg : RegsPreserved inputClobbers u t :=
      Base.SymState.regsPreserved (st := childRead.res.st) rfl u _
    exact ⟨t, 11, h₁.trans h₂, by decide, rfl, rfl, htSlot,
      huReg.trans htReg (fun _ x => x) (fun _ x => x),
      huMem.trans (fixed_frame u childRead.res childFrame rfl)⟩

private theorem combine (r o i : Nat) (hr : r < 12) (ho : o < 256) (hi : i < 16) :
    leafHeader r o 0 ||| BitVec.ofNat 64 (1048576 * i) = leafHeader r o i := by
  unfold leafHeader
  have h : BitVec.ofNat 64 (1048576 * i) = (BitVec.ofNat 64 i <<< 20) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [h, bv_or_shift_eq_add (k := 20) (by omega) (by decide) (by omega)]
  congr 1
  omega

/-- Form the leaf address and choose the guarded or guardless path. -/
theorem select_guard (s : MachineState) (r : Fin 12) (o i : Nat)
    (ho : o < 256) (hi : i < 16) (hpc : s.pc = 0x2c84#64) (hsp : s.getReg .x2 = treeStack)
    (hr : s.getReg .x18 = BitVec.ofNat 64 r.val)
    (hh : s.getMem 0xfff1c8#64 = leafHeader r.val o 0)
    (hiReg : s.getReg .x21 = BitVec.ofNat 64 (1048576 * i)) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 6 ∧
      t.pc = (if rowHasGuard r.val then 0x2c9c#64 else 0x2e18#64) ∧
      t.getReg .x25 = leafHeader r.val o i ∧ t.getReg .x2 = treeStack ∧
      RegsPreserved inputClobbers s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let u := header.res.toState s
  have h₁ := (symRunAux_sound {} signImage s sign_block_2c84 0x2c84#64 5 init
    header.res header codeAt_sign_block_2c84 (by simp [header.res])).1
  rw [init_eq s _ hpc hsp] at h₁
  have huHdr : u.getReg .x25 = leafHeader r.val o i := by
    change s.getMem 0xfff1c8#64 ||| s.getReg .x21 = _
    rw [hh, hiReg, combine _ _ _ r.isLt ho hi]
  have huReg : RegsPreserved inputClobbers s u :=
    Base.SymState.regsPreserved (st := header.res.st) rfl s _
  by_cases he : r.val = 11
  · have hp : u.pc = (if rowHasGuard r.val then 0x2c9c#64 else 0x2e18#64) := by
      simp only [u, Result.toState_pc, header.res, E.eval, CmpOp.eval, hr, he, rowHasGuard]
      decide
    exact ⟨u, 4, h₁, by decide, hp, huHdr, rfl, huReg, fun _ => rfl⟩
  · have hp : u.pc = 0x2c94#64 := by
      simp only [u, Result.toState_pc, header.res, E.eval, CmpOp.eval, hr]
      fin_cases r <;> first | decide | contradiction
    let t := guardBranch.res.toState u
    have h₂ := symRun_sound guardBranch codeAt_sign_block_2c94 u hp
      (by simp [Result.obligs, guardBranch.res, Oblig.all])
    have htPc : t.pc = (if rowHasGuard r.val then 0x2c9c#64 else 0x2e18#64) := by
      have hr' : u.getReg .x18 = BitVec.ofNat 64 r.val := hr
      simp only [t, Result.toState_pc, guardBranch.res, E.eval, CmpOp.eval, hr']
      fin_cases r <;> first | decide | contradiction
    have htReg : RegsPreserved inputClobbers u t :=
      Base.SymState.regsPreserved (st := guardBranch.res.st) rfl u _
    exact ⟨t, 6, h₁.trans h₂, le_rfl, htPc, huHdr, rfl,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), fun _ => rfl⟩

theorem zero_guard (s : MachineState) (hpc : s.pc = 0x2e18#64) :
    let t := noGuard.res.toState s
    Steps signImage s 3 3 t ∧ t.pc = 0x2e24#64 ∧
      t.getReg .x14 = (chainSlot zeroNodeC).1 ∧ t.getReg .x13 = (chainSlot zeroNodeC).2.1 ∧
      t.getReg .x12 = (chainSlot zeroNodeC).2.2 ∧
      RegsPreserved [.x12, .x13, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := (pathRun_sound {} signImage 0x2e24#64 s 4 0x2e18#64 SymState.init
    noGuard.res noGuard (by simp [noGuard.res])).1
  rw [← hpc, SymState.init_toState] at hs
  exact ⟨hs, rfl, rfl, rfl, rfl, Base.SymState.regsPreserved (st := noGuard.res.st) rfl s _, fun _ => rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafInput
