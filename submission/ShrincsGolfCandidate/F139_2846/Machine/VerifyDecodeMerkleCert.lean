import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainWords

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleCert

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open private load64 load8 storesEq storesEq_eq from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private abbrev word := BitVec.ofNat 64

def input (i : Nat) : Word := word (2120 + 15 * i)
def output (i : Nat) : Word := word (0x2ce0 + 16 * i)
def shift (i : Nat) : Word := word (16960 + 120 * i)

structure At (s : MachineState) (i : Nat) (pc : Word) : Prop where
  pc_eq : s.pc = pc
  highMask : s.getReg .x11 = 0x00ffffffffffffff#64
  count : s.getReg .x12 = word (36 - i)
  digit : s.getReg .x13 = addr (136 + i)
  shiftReg : s.getReg .x14 = shift i
  inputReg : s.getReg .x15 = input i
  outputReg : s.getReg .x16 = output i
  alignMask : s.getReg .x17 = 4088#64
  highAlignMask : s.getReg .x19 = 8589934584#64

private def start (i : Fin 36) : SymState :=
  let regs := RegFile.init.set .x11 (.c 0x00ffffffffffffff#64)
  let regs := regs.set .x12 (.c (word (36 - i.val)))
  let regs := regs.set .x13 (.c (addr (136 + i.val)))
  let regs := regs.set .x14 (.c (shift i.val))
  let regs := regs.set .x15 (.c (input i.val))
  let regs := regs.set .x16 (.c (output i.val))
  let regs := regs.set .x17 (.c 4088#64)
  { SymState.init with regs := regs.set .x19 (.c 8589934584#64) }

private def path (i : Fin 36) :=
  pathRun {} verifyImage 0x19dc#64 34 0x1960#64 (start i)

private def low (i : Fin 36) : E := load64 (input i.val)
private def high (i : Fin 36) : E :=
  .bin .or (.bin .sll (load8 (addr (136 + i.val))) (.c 56#64))
    (.bin .and (load64 (input i.val + 8#64)) (.c 0x00ffffffffffffff#64))

private def stores (i : Fin 36) : SymMem :=
  [(⟨none, output i.val⟩, high i), (⟨none, output i.val - 8#64⟩, low i)]

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29]

private def check (i : Fin 36) (r : Result) : Bool :=
  r.st.obl.isEmpty &&
  decide (r.steps = r.cycles ∧ r.cycles ≤ 31) &&
  E.beq r.pc (.c 0x19dc#64) &&
  storesEq r.st.mem (stores i) &&
  regFilePreserved clobbers r.st.regs &&
  E.beq (r.st.regs.get .x11) (.c 0x00ffffffffffffff#64) &&
  E.beq (r.st.regs.get .x12) (.c (word (36 - (i.val + 1)))) &&
  E.beq (r.st.regs.get .x13) (.c (addr (136 + (i.val + 1)))) &&
  E.beq (r.st.regs.get .x14) (.c (shift (i.val + 1))) &&
  E.beq (r.st.regs.get .x15) (.c (input (i.val + 1))) &&
  E.beq (r.st.regs.get .x16) (.c (output (i.val + 1))) &&
  E.beq (r.st.regs.get .x17) (.c 4088#64) &&
  E.beq (r.st.regs.get .x19) (.c 8589934584#64)

private theorem checked : (List.finRange 36).all (fun i => (path i).any (check i)) = true := by decide

private theorem result_exists (i : Fin 36) : ∃ r, path i = some r ∧ check i r = true := by
  have hi := List.all_eq_true.mp checked i (List.mem_finRange i)
  cases h : path i with
  | none => simp [h] at hi
  | some r => exact ⟨r, rfl, by simpa only [h, Option.any_some] using hi⟩

theorem slot_addr (i : Fin 36) (off : Nat) (ho : off ≤ 8) :
    (WireSlots.merkleAddr i + word off).toNat = 0x2cd8 + 16 * i.val + off := by
  have hi := i.isLt
  simp only [WireSlots.merkleAddr, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem output_eq (i : Fin 36) : output i.val = WireSlots.merkleAddr i + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [slot_addr i 8 (by decide)]
  have hi := i.isLt
  simp only [output, word, BitVec.toNat_ofNat]
  omega

def ranges (i : Fin 36) : List (Nat × Nat) := [(0x2cd8 + 16 * i.val, 0x2cd8 + 16 * (i.val + 1))]

def Unpacked (s t : MachineState) (i : Fin 36) : Prop :=
  t.getMem (WireSlots.merkleAddr i) = (low i).eval s ∧
  t.getMem (WireSlots.merkleAddr i + 8#64) = (high i).eval s

/-- Certify the read alignment and two stores for each Merkle slot. -/
theorem run (s : MachineState) (i : Fin 36) (hs : At s i.val 0x1960#64) :
    ∃ k t, k ≤ 31 ∧ Steps verifyImage s k k t ∧ At t (i.val + 1) 0x19dc#64 ∧
      Unpacked s t i ∧ MemEqOutside (ranges i) s t ∧ RegsPreserved clobbers s t := by
  obtain ⟨r, hr, hc⟩ := result_exists i
  let t := r.toState s
  simp only [check, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hob, ⟨hsc, hcMax⟩, hpc, hmem, hregs, h11, h12, h13, h14, h15, h16, h17, h19⟩ := hc
  have hStart : (start i).toState s 0x1960#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hs.pc_eq.symm rfl rfl rfl rfl
    funext g
    cases g <;> first
      | rfl
      | exact hs.highMask.symm
      | exact hs.count.symm
      | exact hs.digit.symm
      | exact hs.shiftReg.symm
      | exact hs.inputReg.symm
      | exact hs.outputReg.symm
      | exact hs.alignMask.symm
      | exact hs.highAlignMask.symm
  have ho : ∀ o ∈ r.st.obl, o.holds s := by
    cases h : r.st.obl with
    | nil => simp
    | cons o os => simp [h] at hob
  have hst := (pathRun_sound {} verifyImage 0x19dc#64 s 34 0x1960#64 (start i) r hr ho).1
  rw [hStart] at hst
  have pc := congrArg (E.eval s) (E.beq_eq hpc)
  have hreg (g : Reg) (val : Word) (h : E.beq (r.st.regs.get g) (.c val) = true) : t.getReg g = val :=
    (Result.toState_getReg r s g).trans (congrArg (E.eval s) (E.beq_eq h))
  have htMem : r.st.mem = stores i := storesEq_eq hmem
  have ha := output_eq i
  have h0 : WireSlots.merkleAddr i + 8#64 - 8#64 = WireSlots.merkleAddr i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (WireSlots.merkleAddr i).isLt
    omega
  refine ⟨r.steps, t, by omega, hst.of_eq rfl hsc.symm,
    ⟨pc, hreg _ _ h11, hreg _ _ h12, hreg _ _ h13, hreg _ _ h14, hreg _ _ h15,
      hreg _ _ h16, hreg _ _ h17, hreg _ _ h19⟩, ?_, ?_, SymState.regsPreserved hregs s _⟩
  · have hn : WireSlots.merkleAddr i ≠ WireSlots.merkleAddr i + 8#64 := by
      intro he
      have h := congrArg BitVec.toNat he
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
      have := (WireSlots.merkleAddr i).isLt
      omega
    simp only [Unpacked, t, Result.toState_getMem, htMem, stores, memEval, Addr.eval, ha, h0,
      hn, if_false, if_true, and_self]
  · apply SymState.memEqOutside
    intro kv hk p hp
    have hh : p.toNat < 0x2cd8 + 16 * i.val ∨ 0x2cd8 + 16 * (i.val + 1) ≤ p.toNat :=
      hp (0x2cd8 + 16 * i.val, 0x2cd8 + 16 * (i.val + 1)) (by simp [ranges])
    simp only [htMem, stores, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> intro he
    · change p = output i.val at he
      rw [he, ha, slot_addr i 8 (by decide)] at hh
      omega
    · change p = output i.val - 8#64 at he
      rw [he, ha, h0, ← BitVec.add_zero (WireSlots.merkleAddr i), slot_addr i 0 (by decide)] at hh
      omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleCert
