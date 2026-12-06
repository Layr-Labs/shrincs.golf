import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeNodesEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private abbrev word := BitVec.ofNat 64

def input (i : Nat) : Word := word (80 + 15 * i)
def output (i : Nat) : Word := word (0x2010 + 24 * i)
def shift (i : Nat) : Word := word (640 + 120 * i)
def bitAddr (i : Nat) : Word := word (2675 + i / 8)

structure At (s : MachineState) (i : Nat) (pc : Word) : Prop where
  pc_eq : s.pc = pc
  mask : s.getReg .x5 = 0x1ff8#64
  digits : s.getReg .x6 = VerifyDecodeFrame.digits
  highMask : s.getReg .x11 = 0x00ffffffffffffff#64
  bitIndex : s.getReg .x12 = word i
  index : s.getReg .x13 = word i
  shiftReg : s.getReg .x14 = shift i
  inputReg : s.getReg .x15 = input i
  count : s.getReg .x16 = 136#64
  outputReg : s.getReg .x17 = output i
  highAlignMask : s.getReg .x19 = 8589934584#64

private def start (i : Fin 136) : SymState :=
  let regs := RegFile.init.set .x5 (.c 0x1ff8#64)
  let regs := regs.set .x6 (.c digits)
  let regs := regs.set .x11 (.c 0x00ffffffffffffff#64)
  let regs := regs.set .x12 (.c (word i.val))
  let regs := regs.set .x13 (.c (word i.val))
  let regs := regs.set .x14 (.c (shift i.val))
  let regs := regs.set .x15 (.c (input i.val))
  let regs := regs.set .x16 (.c 136#64)
  let regs := regs.set .x17 (.c (output i.val))
  { SymState.init with regs := regs.set .x19 (.c 8589934584#64) }

private def path (i : Fin 136) := pathRun {} verifyImage 0x1934#64 44 0x1898#64 (start i)

private def load64 (p : Word) : E :=
  let aligned := alignToDword p
  let shift := 8 * byteOffset p
  if shift = 0 then .ld (.c aligned)
  else .bin .or (.bin .sll (.ld (.c (aligned + 8#64))) (.c (-word shift)))
    (.bin .srl (.ld (.c aligned)) (.c (word shift)))

private def load8 (p : Word) : E := .un (.ld .bu (byteOffset p)) (.ld (.c (alignToDword p)))

private def low (i : Fin 136) : E := load64 (input i.val)
private def high (i : Fin 136) : E :=
  .bin .or (.bin .sll (load8 (addr i.val)) (.c 56#64))
    (.bin .and (load64 (input i.val + 8#64)) (.c 0x00ffffffffffffff#64))

private def extraBit (i : Fin 136) : E :=
  .bin .and (.bin .srl (load8 (bitAddr i.val)) (.c (word (i.val % 8)))) (.c 1#64)

private def stores (i : Fin 136) : SymMem :=
  [(⟨none, output i.val⟩, extraBit i),
   (⟨none, output i.val - 8#64⟩, high i),
   (⟨none, output i.val - 16#64⟩, low i)]

private def storesEq : SymMem → SymMem → Bool
  | [], [] => true
  | (a, v) :: S, (b, w) :: T => a.beq b && E.beq v w && storesEq S T
  | _, _ => false

private theorem storesEq_eq {S T : SymMem} (h : storesEq S T = true) : S = T := by
  induction S generalizing T with
  | nil => cases T <;> first | rfl | cases h
  | cons p S ih =>
    cases T with
    | nil => cases p; cases h
    | cons q T =>
      obtain ⟨a, v⟩ := p
      obtain ⟨b, w⟩ := q
      simp only [storesEq, Bool.and_eq_true] at h
      rw [Addr.beq_eq h.1.1, E.beq_eq h.1.2, ih h.2]

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19,
  .x28, .x29, .x30, .x31]

private def check (i : Fin 136) (r : Result) : Bool :=
  r.st.obl.isEmpty &&
  decide (r.steps = r.cycles ∧ r.cycles ≤ 40) &&
  E.beq r.pc (.c 0x1934#64) &&
  storesEq r.st.mem (stores i) &&
  regFilePreserved clobbers r.st.regs &&
  E.beq (r.st.regs.get .x5) (.c 0x1ff8#64) &&
  E.beq (r.st.regs.get .x6) (.c digits) &&
  E.beq (r.st.regs.get .x11) (.c 0x00ffffffffffffff#64) &&
  E.beq (r.st.regs.get .x12) (.c (word (i.val + 1))) &&
  E.beq (r.st.regs.get .x13) (.c (word (i.val + 1))) &&
  E.beq (r.st.regs.get .x14) (.c (shift (i.val + 1))) &&
  E.beq (r.st.regs.get .x15) (.c (input (i.val + 1))) &&
  E.beq (r.st.regs.get .x16) (.c 136#64) &&
  E.beq (r.st.regs.get .x17) (.c (output (i.val + 1))) &&
  E.beq (r.st.regs.get .x19) (.c 8589934584#64)

private theorem checked : (List.finRange 136).all (fun i => (path i).any (check i)) = true := by
  decide

private theorem result_exists (i : Fin 136) : ∃ r, path i = some r ∧ check i r = true := by
  have hi := List.all_eq_true.mp checked i (List.mem_finRange i)
  cases h : path i with
  | none => simp [h] at hi
  | some r => exact ⟨r, rfl, by simpa only [h, Option.any_some] using hi⟩

theorem output_eq (i : Fin 136) : output i.val = WireSlots.chainAddr i + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  have hi := i.isLt
  simp only [output, WireSlots.chainAddr, WireSlots.base, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def ranges (i : Fin 136) : List (Nat × Nat) := [(0x2000 + 24 * i.val, 0x2000 + 24 * (i.val + 1))]

def Unpacked (s t : MachineState) (i : Fin 136) : Prop :=
  t.getMem (WireSlots.chainAddr i) = (low i).eval s ∧
  t.getMem (WireSlots.chainAddr i + 8#64) = (high i).eval s ∧
  t.getMem (WireSlots.chainAddr i + 16#64) = (extraBit i).eval s

/-- Certify the read alignment, three stores and register advance at
    each of the 136 chain slots. -/
theorem run (s : MachineState) (i : Fin 136) (hs : At s i.val 0x1898#64) :
    ∃ k t, k ≤ 40 ∧ Steps verifyImage s k k t ∧ At t (i.val + 1) 0x1934#64 ∧
      Unpacked s t i ∧ MemEqOutside (ranges i) s t ∧ RegsPreserved clobbers s t := by
  obtain ⟨r, hr, hc⟩ := result_exists i
  let t := r.toState s
  simp only [check, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hob, ⟨hsc, hcMax⟩, hpc, hmem, hregs, h5, h6, h11, h12, h13, h14,
    h15, h16, h17, h19⟩ := hc
  have hStart : (start i).toState s 0x1898#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hs.pc_eq.symm rfl rfl rfl rfl
    funext g
    cases g <;> first
      | rfl
      | exact hs.mask.symm
      | exact hs.digits.symm
      | exact hs.highMask.symm
      | exact hs.bitIndex.symm
      | exact hs.index.symm
      | exact hs.shiftReg.symm
      | exact hs.inputReg.symm
      | exact hs.count.symm
      | exact hs.outputReg.symm
      | exact hs.highAlignMask.symm
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    cases h : r.st.obl with
    | nil => simp
    | cons o os => simp [h] at hob
  have hst := (pathRun_sound {} verifyImage 0x1934#64 s 44 0x1898#64 (start i) r hr ho).1
  rw [hStart] at hst
  have pc := congrArg (E.eval s) (E.beq_eq hpc)
  have hreg (g : Reg) (val : Word) (h : E.beq (r.st.regs.get g) (.c val) = true) : t.getReg g = val :=
    (Result.toState_getReg r s g).trans (congrArg (E.eval s) (E.beq_eq h))
  have htMem : r.st.mem = stores i := storesEq_eq hmem
  have ha := output_eq i
  have h0 : output i.val - 16#64 = WireSlots.chainAddr i := by
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (WireSlots.chainAddr i).isLt
    omega
  have h1 : output i.val - 8#64 = WireSlots.chainAddr i + 8#64 := by
    rw [ha]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (WireSlots.chainAddr i).isLt
    omega
  have hb (p : Word) (off : Nat) (hf : off = 0 ∨ off = 8 ∨ off = 16)
      (hp : p = WireSlots.chainAddr i + word off) : p.toNat = 0x2000 + 24 * i.val + off := by
    have hi := i.isLt
    rw [hp]
    rcases hf with h | h | h <;> subst off <;>
      simp only [WireSlots.chainAddr, WireSlots.base, word, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  refine ⟨r.steps, t, by omega, hst.of_eq rfl hsc.symm,
    ⟨pc, hreg _ _ h5, hreg _ _ h6, hreg _ _ h11, hreg _ _ h12, hreg _ _ h13,
      hreg _ _ h14, hreg _ _ h15, hreg _ _ h16, hreg _ _ h17, hreg _ _ h19⟩,
    ?_, ?_, SymState.regsPreserved hregs s _⟩
  ·
    rw [ha] at h0 h1
    have hn0 : WireSlots.chainAddr i ≠ WireSlots.chainAddr i + 16#64 := by
      intro he
      have h := hb (WireSlots.chainAddr i) 0 (Or.inl rfl) (by simp)
      rw [he, hb _ 16 (Or.inr (Or.inr rfl)) rfl] at h
      omega
    have hn1 : WireSlots.chainAddr i + 8#64 ≠ WireSlots.chainAddr i + 16#64 := by
      intro he
      have h := hb _ 8 (Or.inr (Or.inl rfl)) rfl
      rw [he, hb _ 16 (Or.inr (Or.inr rfl)) rfl] at h
      omega
    have hn2 : WireSlots.chainAddr i ≠ WireSlots.chainAddr i + 8#64 := by
      intro he
      have h := hb (WireSlots.chainAddr i) 0 (Or.inl rfl) (by simp)
      rw [he, hb _ 8 (Or.inr (Or.inl rfl)) rfl] at h
      omega
    simp only [Unpacked, t, Result.toState_getMem, htMem, stores, memEval, Addr.eval, ha, h0, h1,
      hn0, hn1, hn2, if_false, if_true, and_self]
  · apply SymState.memEqOutside
    intro kv hk p hp
    have hh := hp (0x2000 + 24 * i.val, 0x2000 + 24 * (i.val + 1)) (by simp [ranges])
    simp only [htMem, stores, List.mem_cons, List.not_mem_nil, or_false] at hk
    have hn : p.toNat < 0x2000 + 24 * i.val ∨ 0x2000 + 24 * (i.val + 1) ≤ p.toNat := hh
    rcases hk with rfl | rfl | rfl <;> intro he
    · have h := hb p 16 (by simp) (he.trans ha)
      omega
    · have he' : p = WireSlots.chainAddr i + 8#64 := he.trans h1
      have h := hb p 8 (by simp) he'
      omega
    · have he' : p = WireSlots.chainAddr i + 0#64 := by simpa using he.trans h0
      have h := hb p 0 (by simp) he'
      omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert
