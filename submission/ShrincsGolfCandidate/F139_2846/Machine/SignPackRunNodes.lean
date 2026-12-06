import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCopy
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodes

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCopy

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

inductive Kind where
  | chain | merkle
  deriving DecidableEq

def Kind.count : Kind → Nat
  | .chain => 136
  | .merkle => 36
def Kind.start : Kind → Nat
  | .chain => 80
  | .merkle => 2120
def Kind.headPC : Kind → Word
  | .chain => 0x2900#64
  | .merkle => 0x29a0#64
private def Kind.lowCopy : Kind → Mode
  | .chain => .chainLo
  | .merkle => .merkleLo
private def Kind.highCopy : Kind → Mode
  | .chain => .chainHi
  | .merkle => .merkleHi
def Kind.sourceReg : Kind → Word
  | .chain => 24#64
  | .merkle => 0x2cd8#64
def Kind.slot (kind : Kind) (i : Nat) : Nat :=
  match kind with
  | .chain => 24 * (i + 341)
  | .merkle => 0x2cd8 + 16 * i
private def Kind.offset : Kind → Nat
  | .chain => 8
  | .merkle => 0

def Kind.out (kind : Kind) (i : Nat) : Nat := kind.start + 15 * i
def Kind.addr (kind : Kind) (i : Nat) : Word := word (kind.slot i + kind.offset)

structure Cursor (s : MachineState) (kind : Kind) (i : Nat) : Prop where
  pc : s.pc = kind.headPC
  index : s.getReg .x10 = word i
  lo : s.getReg .x11 = word (kind.out i)
  hi : s.getReg .x12 = word (kind.out i + 8)
  count : s.getReg .x13 = word kind.count
  source : s.getReg .x14 = kind.sourceReg

shrincs_block chainHead := symRun {} sign_block_2900 0x2900#64 7
shrincs_block merkleHead := symRun {} sign_block_29a0 0x29a0#64 7
shrincs_block chainMiddle := symRun {} sign_block_292c 0x292c#64 5
shrincs_block merkleMiddle := symRun {} sign_block_29cc 0x29cc#64 5

private def head : Kind → Result
  | .chain => chainHead.res
  | .merkle => merkleHead.res

private def middle : Kind → Result
  | .chain => chainMiddle.res
  | .merkle => merkleMiddle.res

private theorem slot_reg (kind : Kind) (i : Nat) (s : MachineState) (hc : Cursor s kind i) :
    (match kind with
      | .chain => (s.getReg .x10 + 341#64) * s.getReg .x14
      | .merkle => (s.getReg .x10 <<< 4) + s.getReg .x14) = word (kind.slot i) := by
  rw [hc.index, hc.source]
  cases kind
  · change (word i + word 341) * word 24 = word (24 * (i + 341))
    rw [bv_ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]
  · change (word i <<< 4) + word 0x2cd8 = word (0x2cd8 + 16 * i)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

private theorem access_slot (kind : Kind) (i off : Nat) (hi : i < kind.count)
    (hoff : off ≤ 16) (hal : off % 8 = 0) : accessValid (word (kind.slot i + off)) 8 = true := by
  have hw : (word (kind.slot i + off)).toNat = kind.slot i + off := by
    apply bv_ofNat_toNat_of_lt
    cases kind <;> simp only [Kind.slot, Kind.count] at * <;> omega
  apply accessValid_of_nat <;> rw [hw]
  all_goals cases kind <;> simp only [Kind.slot, Kind.count, MEMORY_BYTES] at * <;> omega

private theorem head_steps (kind : Kind) (i : Nat) (s : MachineState)
    (hc : Cursor s kind i) (hi : i < kind.count) :
    Steps signImage s 6 (if kind = .chain then 9 else 6)
      ((head kind).toState s) := by
  have hAddr := slot_reg kind i s hc
  cases kind
  · have hh : chainHead.res.obligs s := by
      change accessValid ((s.getReg .x10 + 341#64) * s.getReg .x14 + 8#64) 8 = true
      change (s.getReg .x10 + 341#64) * s.getReg .x14 = _ at hAddr
      rw [hAddr, bv_ofNat_add]
      exact access_slot .chain i 8 hi (by decide) (by decide)
    exact symRun_sound chainHead codeAt_sign_block_2900 s hc.pc hh
  · have hh : merkleHead.res.obligs s := by
      simp only [Result.obligs, merkleHead.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        BinOp.eval, BitVec.add_zero]
      change (s.getReg .x10 <<< 4) + s.getReg .x14 = _ at hAddr
      change accessValid ((s.getReg .x10 <<< 4) + s.getReg .x14) 8 = true
      rw [hAddr]
      simpa only [Nat.add_zero] using access_slot .merkle i 0 hi (by decide) (by decide)
    exact symRun_sound merkleHead codeAt_sign_block_29a0 s hc.pc hh

private theorem mid_steps (kind : Kind) (i : Nat) (s : MachineState)
    (hp : s.pc = kind.lowCopy.pc + 20#64) (hi : i < kind.count)
    (h15 : s.getReg .x15 = word (kind.slot i)) :
    Steps signImage s 4 4 ((middle kind).toState s) := by
  cases kind
  · have hh : chainMiddle.res.obligs s := by
      change accessValid (s.getReg .x15 + 16#64) 8 = true
      rw [h15, bv_ofNat_add]
      exact access_slot .chain i 16 hi (by decide) (by decide)
    exact symRun_sound chainMiddle codeAt_sign_block_292c s hp hh
  · have hh : merkleMiddle.res.obligs s := by
      change accessValid (s.getReg .x15 + 8#64) 8 = true
      rw [h15, bv_ofNat_add]
      exact access_slot .merkle i 8 hi (by decide) (by decide)
    exact symRun_sound merkleMiddle codeAt_sign_block_29cc s hp hh

abbrev payloadClobbers : List Reg := [.x5, .x15, .x16, .x17]

/-- Copy the 15-byte payload of one chain node or one authentication-path node. -/
theorem copyPayload (kind : Kind) (i : Nat) (s : MachineState) (hc : Cursor s kind i)
    (hi : i < kind.count) :
    ∃ t, Steps signImage s 85 (if kind = .chain then 88 else 85) t ∧
      t.pc = kind.highCopy.pc + 20#64 ∧
      (∀ j < 15, t.getByte (word (kind.out i + j)) =
        if j < 8 then extractByte (s.getMem (kind.addr i)) j
        else extractByte (s.getMem (kind.addr i + 8#64)) (j - 8)) ∧
      ByteFrame [(kind.out i, kind.out i + 15)] s t ∧
      RegsPreserved payloadClobbers s t ∧
      (kind = .chain → t.getReg .x15 = word (kind.slot i)) := by
  let u := (head kind).toState s
  have hSlot := slot_reg kind i s hc
  have h15 : u.getReg .x15 = word (kind.slot i) := by cases kind <;> exact hSlot
  have hLo : u.getReg kind.lowCopy.data = s.getMem (kind.addr i) := by
    cases kind
    · change s.getMem (((s.getReg .x10 + 341#64) * s.getReg .x14) + 8#64) = _
      change (s.getReg .x10 + 341#64) * s.getReg .x14 = _ at hSlot
      rw [hSlot, bv_ofNat_add]
      rfl
    · change s.getMem ((s.getReg .x10 <<< 4) + s.getReg .x14) = _
      change (s.getReg .x10 <<< 4) + s.getReg .x14 = _ at hSlot
      rw [hSlot]
      simp only [Kind.addr, Kind.offset, Nat.add_zero]
  have hPC : u.pc = kind.lowCopy.pc := by cases kind <;> rfl
  have hA : u.getReg kind.lowCopy.addr = word (kind.out i) := by cases kind <;> exact hc.lo
  have hN : u.getReg kind.lowCopy.count = 8#64 := by cases kind <;> rfl
  have hb : kind.out i + 15 ≤ MEMORY_BYTES := by
    cases kind <;> simp only [Kind.out, Kind.start, Kind.count, MEMORY_BYTES] at * <;> omega
  obtain ⟨v, hstep, hp, hbytes, hf, hr⟩ :=
    SignPackRunCopy.run kind.lowCopy 8 (kind.out i) u _ hPC hA hLo hN (by omega)
  have hvSlot : v.getReg .x15 = word (kind.slot i) :=
    (hr _ (by cases kind <;> decide)).trans h15
  let w := (middle kind).toState v
  have hw : Steps signImage v 4 4 w := mid_steps kind i v hp hi hvSlot
  have hMemOK : v.getMem (kind.addr i + 8#64) = s.getMem (kind.addr i + 8#64) := by
    have hu : u.mem = s.mem := by cases kind <;> rfl
    rw [hf.getMem _ ?_ ?_]
    · simp only [MachineState.getMem, hu]
    · cases kind <;> simp only [Kind.addr, Kind.slot, Kind.offset, BitVec.toNat_add,
        BitVec.toNat_ofNat] <;> omega
    · intro j hj r hr
      simp only [List.mem_singleton] at hr
      subst r
      right
      change kind.out i + 8 ≤ (word (kind.slot i + kind.offset) + word 8 + word j).toNat
      rw [bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by
        cases kind <;> simp only [Kind.slot, Kind.count, Kind.offset] at * <;> omega)]
      cases kind <;> simp only [Kind.slot, Kind.offset, Kind.out, Kind.start, Kind.count] at * <;> omega
  have hHi : w.getReg kind.highCopy.data = s.getMem (kind.addr i + 8#64) := by
    rw [← hMemOK]
    cases kind
    · change v.getMem (v.getReg .x15 + 16#64) = _
      rw [hvSlot, bv_ofNat_add, Kind.addr, bv_ofNat_add]
      rfl
    · change v.getMem (v.getReg .x15 + 8#64) = _
      rw [hvSlot]
      simp only [Kind.addr, Kind.offset, Nat.add_zero]
  have hwPC : w.pc = kind.highCopy.pc := by cases kind <;> rfl
  have hwN : w.getReg kind.highCopy.count = 7#64 := by cases kind <;> rfl
  have hwA : w.getReg kind.highCopy.addr = word (kind.out i + 8) := by
    cases kind <;> exact (hr .x12 (by decide)).trans hc.hi
  obtain ⟨t, ht, htPC, htBytes, htFrame, htRegs⟩ :=
    SignPackRunCopy.run kind.highCopy 7 (kind.out i + 8) w _ hwPC hwA hHi hwN (by omega)
  have hMem (a : Word) : w.getByte a = v.getByte a := by cases kind <;> rfl
  have tMem (a : Word) : u.getByte a = s.getByte a := by cases kind <;> rfl
  have htAll : RegsPreserved payloadClobbers s t := by
    have h₁ : RegsPreserved payloadClobbers s u := by
      cases kind <;> exact Base.SymState.regsPreserved rfl s _
    have h₂ : RegsPreserved payloadClobbers u v :=
      hr.mono (by
        intro r h
        cases kind <;> simp only [Kind.lowCopy, Mode.addr, Mode.count, Mode.data, payloadClobbers,
          List.mem_cons, List.mem_singleton] at h ⊢ <;> tauto)
    have h₃ : RegsPreserved payloadClobbers v w := by
      cases kind <;> exact Base.SymState.regsPreserved rfl v _
    have h₄ : RegsPreserved payloadClobbers w t := by
      apply htRegs.mono
      intro r h
      cases kind <;> simp only [Kind.highCopy, Mode.addr, Mode.count, Mode.data, payloadClobbers,
        List.mem_cons, List.mem_singleton] at h ⊢ <;> tauto
    exact ((h₁.trans h₂ (fun _ h => h) (fun _ h => h)).trans h₃ (fun _ h => h) (fun _ h => h)).trans
      h₄ (fun _ h => h) (fun _ h => h)
  refine ⟨t, ?_, htPC, ?_, ?_, htAll, ?_⟩
  · have hstep' := (((head_steps kind i s hc hi).trans hstep).trans hw).trans ht
    cases kind <;> exact hstep'
  · intro j hj
    by_cases h : j < 8
    · rw [if_pos h, htFrame _ ?_, hMem, hbytes j h]
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      left
      rw [bv_ofNat_toNat_of_lt (by have := (by decide : MEMORY_BYTES < 2 ^ 64); omega)]
      omega
    · rw [if_neg h, show kind.out i + j = kind.out i + 8 + (j - 8) by omega]
      exact htBytes _ (by omega)
  · intro a ha
    have h := ha (kind.out i, kind.out i + 15) (by simp)
    rw [htFrame _ ?_, hMem, hf _ ?_, tMem]
    all_goals
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      omega
  · rintro rfl
    exact (htRegs .x15 (by decide)).trans hvSlot

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodes
