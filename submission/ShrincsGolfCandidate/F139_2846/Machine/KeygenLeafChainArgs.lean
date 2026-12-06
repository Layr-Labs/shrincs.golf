import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafChainArgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup

set_option maxRecDepth 8000

shrincs_block startChain := pathRun {} keygenImage keygen_pc_chain 14 0x11ec#64 SymState.init
shrincs_block startEmpty := pathRun {} keygenImage keygen_pc_chain 13 0x1220#64 SymState.init

private theorem chainHeader (lf ch : Nat) (hc : ch < 20) :
    BitVec.ofNat 64 (ch * 2 ^ 24) ||| w0WotsStep 3 lf 0 0 = w0WotsStep 3 lf ch 0 := by
  have hl := Nat.mod_lt lf (by decide : 0 < 4096)
  have hShift : BitVec.ofNat 64 (ch * 2 ^ 24) = BitVec.ofNat 64 ch <<< 24 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : ch < 2 ^ 64)]
  rw [hShift, BitVec.or_comm]
  unfold w0WotsStep
  rw [bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega),
    Nat.mod_eq_of_lt (by omega : ch < 256)]
  apply congrArg (BitVec.ofNat 64)
  omega

private theorem wordValid (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ha := hp.2.1
  have hr := hp.2.2
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem addZero (p : Word) : p + (0 : Word) = p := BitVec.add_zero p

theorem first (s : MachineState) (p src : Word) (node : NodeC) (lf ch : Nat)
    (hp : StackValid p) (hv : SlotValid src) (hc : ch < 20) (hpc : s.pc = 0x11ec#64)
    (hsp : s.getReg .x2 = p) (hSrc : s.getReg .x19 = src) (hSlot : SlotAt s src node)
    (hCh : s.getReg .x20 = BitVec.ofNat 64 (ch * 2 ^ 24))
    (hBase : s.getReg .x22 = w0WotsStep 3 lf 0 0) :
    ∃ t, Steps keygenImage s 13 13 t ∧ t.pc = keygen_pc_chain ∧ t.getReg .x1 = 0x1220#64 ∧
      t.getReg .x10 = p + 24#64 ∧ t.getReg .x11 = p ∧ t.getReg .x2 = p ∧
      t.getReg .x12 = w0WotsStep 3 lf ch 0 ∧ t.getReg .x13 = 0#64 ∧ SlotAt t p node ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x18] s t ∧
      MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  have hs0 : accessValid src 8 = true := by
    have h := wordValid src hv 0
    change accessValid (src + (0 : Word)) 8 = true at h
    rwa [addZero] at h
  have hs1 : accessValid (src + 8#64) 8 = true := wordValid src hv 1
  have hs2 : accessValid (src + 16#64) 8 = true := wordValid src hv 2
  have hp0 : accessValid p 8 = true := by
    have h := hp.word 0
    change accessValid (p + (0 : Word)) 8 = true at h
    rwa [addZero] at h
  have hp1 : accessValid (p + 8#64) 8 = true := hp.word 1
  have hp2 : accessValid (p + 16#64) 8 = true := hp.word 2
  have ho : ∀ o ∈ startChain.res.st.obl, o.holds s := by
    simp [startChain.res, Oblig.holds, Addr.eval, E.eval, hsp, hSrc, hp0, hp1, hp2, hs0, hs1, hs2]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_chain s 14 0x11ec#64 SymState.init
      startChain.res startChain ho
  rw [← hpc, SymState.init_toState] at hs
  let t := startChain.res.toState s
  have hHeader : t.getReg .x12 = w0WotsStep 3 lf ch 0 := by
    change s.getReg .x20 ||| s.getReg .x22 = _
    rw [hCh, hBase]
    exact chainHeader lf ch hc
  have hOut : t.getReg .x10 = p + 24#64 := congrArg (· + 24#64) hsp
  have hadd (a b : Word) : p + a = p + b ↔ a = b :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hn (a : Word) : p + a = p ↔ a = (0 : Word) := by
    have h := hadd a 0
    rwa [addZero] at h
  refine ⟨t, hs, rfl, rfl, hOut, hsp, hsp, hHeader, rfl, ?_,
    Base.SymState.regsPreserved (st := startChain.res.st) rfl s _, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hSlot
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, startChain.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hsp, hSrc, hadd, hn, eq_comm (a := p), h0, h1, h2]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 24) (by simp)
    have hHigh := hp.2.2
    unfold MEMORY_BYTES at hHigh
    simp only [startChain.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [Addr.eval, E.eval, hsp] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

theorem second (s : MachineState) (p : Word) (node : NodeC)
    (hp : StackValid p) (hpc : s.pc = 0x1220#64)
    (hsp : s.getReg .x2 = p) (hSlot : SlotAt s (p + 24#64) node) :
    ∃ t, Steps keygenImage s 12 12 t ∧ t.pc = keygen_pc_chain ∧ t.getReg .x1 = 0x1250#64 ∧
      t.getReg .x10 = p + 24#64 ∧ t.getReg .x11 = p ∧ t.getReg .x2 = p ∧
      t.getReg .x13 = 69#64 ∧ SlotAt t p node ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13] s t ∧
      MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  have hp0 : accessValid p 8 = true := by
    have h := hp.word 0
    change accessValid (p + (0 : Word)) 8 = true at h
    rwa [addZero] at h
  have hp1 : accessValid (p + 8#64) 8 = true := hp.word 1
  have hp2 : accessValid (p + 16#64) 8 = true := hp.word 2
  have hp3 : accessValid (p + 24#64) 8 = true := hp.word 3
  have hp4 : accessValid (p + 32#64) 8 = true := hp.word 4
  have hp5 : accessValid (p + 40#64) 8 = true := hp.word 5
  have ho : ∀ o ∈ startEmpty.res.st.obl, o.holds s := by
    simp [startEmpty.res, Oblig.holds, Addr.eval, E.eval, hsp, hp0, hp1, hp2, hp3, hp4, hp5]
  obtain ⟨hs, _, _⟩ :=
    pathRun_sound {} keygenImage keygen_pc_chain s 13 0x1220#64 SymState.init
      startEmpty.res startEmpty ho
  rw [← hpc, SymState.init_toState] at hs
  let t := startEmpty.res.toState s
  have hOut : t.getReg .x10 = p + 24#64 := congrArg (· + 24#64) hsp
  have hadd (a b : Word) : p + a = p + b ↔ a = b :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hn (a : Word) : p + a = p ↔ a = (0 : Word) := by
    have h := hadd a 0
    rwa [addZero] at h
  refine ⟨t, hs, rfl, rfl, hOut, hsp, hsp, rfl, ?_,
    Base.SymState.regsPreserved (st := startEmpty.res.st) rfl s _, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hSlot
    rw [BitVec.add_assoc] at h1 h2
    change s.getMem (p + 32#64) = _ at h1
    change s.getMem (p + 40#64) = _ at h2
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, startEmpty.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hsp, hadd, hn, eq_comm (a := p), h0, h1, h2]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 24) (by simp)
    have hHigh := hp.2.2
    unfold MEMORY_BYTES at hHigh
    simp only [startEmpty.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [Addr.eval, E.eval, hsp] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafChainArgs
