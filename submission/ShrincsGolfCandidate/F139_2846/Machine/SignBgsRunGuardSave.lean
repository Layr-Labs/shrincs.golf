import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardArgs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardSave

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (word_add_cancel_left)
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (guardSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (slot_access slot_addr_nat)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private def init : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c treeStack) }

shrincs_block readNode := symRunAux {} sign_block_2d98 0x2d98#64 7 init
shrincs_block readPtr := pathRun {} signImage 0x2db4#64 2 0x2db0#64 init
shrincs_block leafBranch := symRun {} (sign_block_2db0.drop 2) 0x2db8#64 2
shrincs_block saveNode := symRunAux {} sign_block_2dbc 0x2dbc#64 5 init

private theorem init_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hsp : s.getReg .x2 = treeStack) : init.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    simpa only [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] using hn
  · intro h
    rw [h]

abbrev clobbers : List Reg := [.x2, .x10, .x11, .x12, .x13, .x14]

private theorem store (s : MachineState) (p : Word) (x : NodeC)
    (hpc : s.pc = 0x2dbc#64) (hsp : s.getReg .x2 = treeStack)
    (hp : SlotValid p) (hptr : s.getMem 0xfff1b0#64 = p)
    (hx0 : s.getReg .x10 = (chainSlot x).1) (hx1 : s.getReg .x11 = (chainSlot x).2.1)
    (hx2 : s.getReg .x12 = (chainSlot x).2.2) :
    let t := saveNode.res.toState s
    Steps signImage s 4 4 t ∧ t.pc = 0x2dcc#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x10 = (chainSlot x).1 ∧ t.getReg .x11 = (chainSlot x).2.1 ∧
      t.getReg .x12 = (chainSlot x).2.2 ∧ RegsPreserved clobbers s t ∧
      SlotAt t p x ∧ MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  have h0 := slot_access p hp 0
  have h1 : accessValid (p + 8#64) 8 = true := slot_access p hp 1
  have h2 : accessValid (p + 16#64) 8 = true := slot_access p hp 2
  have hObl : ∀ o ∈ saveNode.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    simp (config := {decide := true}) [saveNode.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      hptr, show accessValid p 8 = true by simpa using h0, h1, h2]
  have hs := (symRunAux_sound {} signImage s sign_block_2dbc 0x2dbc#64 5 init
    saveNode.res saveNode codeAt_sign_block_2dbc hObl).1
  rw [init_eq s _ hpc hsp] at hs
  have he (off off' : Word) : p + off = p + off' ↔ off = off' :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hz (off : Word) : p + off = p ↔ off = 0#64 := by
    simpa only [BitVec.add_zero] using he off 0#64
  have hslot : SlotAt (saveNode.res.toState s) p x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [saveNode.res, memEval, Addr.eval, E.eval, hptr,
        hx0, hx1, hx2, he, hz, eq_comm (a := p)]
  have hm : MemEqOutside [(p.toNat, p.toNat + 24)] s (saveNode.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk a ha heq
    have hout := ha (p.toNat, p.toNat + 24) (by simp)
    rw [heq] at hout
    have hlim := hp.2.2
    unfold MEMORY_BYTES at hlim
    simp only [saveNode.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hptr, BitVec.add_zero, BitVec.toNat_add,
        show (8#64 : Word).toNat = 8 by rfl, show (16#64 : Word).toNat = 16 by rfl] at hout <;> omega
  exact ⟨hs, rfl, rfl, hx0, hx1, hx2,
    Base.SymState.regsPreserved (st := saveNode.res.st) rfl s _, hslot, hm⟩

/-- Reload the first guard-chain result and conditionally write its three
words into the signature before preparing the second chain call. -/
theorem save_prefix (s : MachineState) (r : Fin 12) (o selected i leaf : Nat)
    (p : Word) (x : NodeC) (ho : o < 256) (hos : selected < 256) (hi : i < 16) (hl : leaf < 16)
    (hpc : s.pc = 0x2d98#64) (hsp : s.getReg .x2 = treeStack)
    (hslot : SlotAt s guardSlot x) (hvalid : SlotValid p)
    (hOwner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o)
    (hSelected : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected)
    (hLeafReg : s.getReg .x19 = BitVec.ofNat 64 i)
    (hLeafBase : s.getMem 0xfff1b8#64 = digest + BitVec.ofNat 64 r.val)
    (hLeafByte : s.getByte (leafAddr r.val) = BitVec.ofNat 8 leaf)
    (hSave : s.getMem 0xfff1b0#64 = p) :
    ∃ t n, Steps signImage s n n t ∧ n ≤ 13 ∧ t.pc = 0x2dcc#64 ∧ t.getReg .x2 = treeStack ∧
      t.getReg .x10 = (chainSlot x).1 ∧ t.getReg .x11 = (chainSlot x).2.1 ∧
      t.getReg .x12 = (chainSlot x).2.2 ∧ RegsPreserved clobbers s t ∧
      (if o = selected ∧ i = leaf then SlotAt t p x ∧
        MemEqOutside [(p.toNat, p.toNat + 24)] s t else ∀ a, t.getMem a = s.getMem a) := by
  let u := readNode.res.toState s
  have hs₁ := (symRunAux_sound {} signImage s sign_block_2d98 0x2d98#64 7 init
    readNode.res readNode codeAt_sign_block_2d98 (by simp [readNode.res])).1
  rw [init_eq s _ hpc hsp] at hs₁
  have huPc : u.pc = if o = selected then 0x2db0#64 else 0x2dcc#64 := by
    simp [u, readNode.res, Result.toState_pc, E.eval, CmpOp.eval, hOwner, hSelected,
      ofNat_eq (by omega : o < 2 ^ 64) (by omega : selected < 2 ^ 64)]
  have huReg : RegsPreserved clobbers s u :=
    Base.SymState.regsPreserved (st := readNode.res.st) rfl s _
  by_cases how : o = selected
  · rw [if_pos how] at huPc
    let v := readPtr.res.toState u
    have hs₂ := (pathRun_sound {} signImage 0x2db4#64 u 2 0x2db0#64 init
      readPtr.res readPtr (by simp [readPtr.res])).1
    rw [init_eq u _ huPc rfl] at hs₂
    have hvAddr : v.getReg .x13 + signExtend12 24#12 = leafAddr r.val := by
      change s.getMem 0xfff1b8#64 + 24#64 = _
      rw [hLeafBase]
      fin_cases r <;> rfl
    have hvFetch : fetch signImage v = some (.base (.LBU .x13 .x13 24#12)) :=
      CodeAt.fetch_at codeAt_sign_block_2db0 1 0x0186c683#32 rfl v rfl
    have hvAcc : accessValid (v.getReg .x13 + signExtend12 24#12) 1 = true := by
      rw [hvAddr]
      fin_cases r <;> decide
    let w := (v.setReg .x13 ((v.getByte (v.getReg .x13 + signExtend12 24#12)).zeroExtend 64)).setPC
      (v.pc + 4#64)
    have hs₃ : Steps signImage v 1 1 w := Steps.of_lbu hvFetch hvAcc
    have hwLeaf : w.getReg .x13 = BitVec.ofNat 64 leaf := by
      change (v.getByte (v.getReg .x13 + signExtend12 24#12)).zeroExtend 64 = _
      rw [hvAddr]
      change (s.getByte (leafAddr r.val)).zeroExtend 64 = _
      rw [hLeafByte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    let y := leafBranch.res.toState w
    have hc : CodeAt signImage 0x2db8#64 (sign_block_2db0.drop 2) :=
      CodeAt.sub codeAt_sign_block_2db0 2 1 (by decide)
    have hs₄ := symRun_sound leafBranch hc w rfl (by simp [Result.obligs, leafBranch.res, Oblig.all])
    have hyPc : y.pc = if i = leaf then 0x2dbc#64 else 0x2dcc#64 := by
      have hwI : w.getReg .x19 = BitVec.ofNat 64 i := hLeafReg
      simp [y, leafBranch.res, Result.toState_pc, E.eval, CmpOp.eval, hwLeaf, hwI,
        ofNat_eq (by omega : i < 2 ^ 64) (by omega : leaf < 2 ^ 64)]
    have hyReg : RegsPreserved clobbers s y := by
      intro reg hreg
      cases reg <;> first | rfl | exact False.elim (hreg (by decide))
    have hsy : Steps signImage s 9 9 y := ((hs₁.trans hs₂).trans hs₃).trans hs₄
    by_cases h : i = leaf
    · rw [if_pos h] at hyPc
      obtain ⟨ht, htPc, htSp, h0, h1, h2, htReg, htSlot, htMem⟩ :=
        store y p x hyPc rfl hvalid hSave hslot.1 hslot.2.1 hslot.2.2
      simp only [how, h, and_self, if_true]
      exact ⟨_, 13, hsy.trans ht, le_rfl, htPc, htSp, h0, h1, h2,
        hyReg.trans htReg (fun _ x => x) (fun _ x => x), htSlot, htMem⟩
    · rw [if_neg h] at hyPc
      simp only [how, true_and, if_neg h]
      exact ⟨y, 9, hsy, by decide, hyPc, rfl, hslot.1, hslot.2.1, hslot.2.2,
        hyReg, fun _ => rfl⟩
  · rw [if_neg how] at huPc
    simp only [how, false_and, if_false]
    exact ⟨u, 6, hs₁, by decide, huPc, rfl, hslot.1, hslot.2.1, hslot.2.2, huReg, fun _ => rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardSave
