import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedQuery
import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedStore

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private seedSlot from ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance

set_option maxRecDepth 8000
set_option maxHeartbeats 550000

shrincs_block firstBlock := symRun {} sign_block_3518 0x3518#64 14
shrincs_block secondBlock := symRun {} sign_block_3550 0x3550#64 14

structure Layout (s : MachineState) : Prop where
  queryPtr : s.getReg .x6 = 0x1000#64
  digitMask : s.getReg .x16 = 0x7f00000000000000#64
  lowMask : s.getReg .x17 = 0x00ffffffffffffff#64

private theorem slot_offset {p : Word} (hp : SlotValid p) (j : Fin 3) :
    (p + BitVec.ofNat 64 (8 * j.val)).toNat = p.toNat + 8 * j.val := by
  have hh := hp.2.2
  have hj := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at *
  omega

private theorem slot_valid {p : Word} (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have hh := hp.2.2
  have ha := hp.2.1
  have hj := j.isLt
  apply accessValid_of_nat <;> rw [slot_offset hp j] <;> omega

private theorem slot_distinct (p x y : Word) :
    p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩

private theorem slot_zero (p x : Word) : p + x = p ↔ x = 0#64 := by
  have h := slot_distinct p x (0 : Word)
  rw [show p + (0 : Word) = p from BitVec.add_zero p] at h
  exact h

private theorem bump (j : Nat) (hj : j < 12) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 (2 * j)) 1#64 = BitVec.ofNat 64 (2 * j + 1) := by
  interval_cases j <;> decide

private theorem oddOffset (j : Nat) (hj : j < 12) :
    BinOp.eval .mulhu (BitVec.ofNat 64 (2 * j + 1) <<< 32) (3#64 <<< 35) =
      BitVec.ofNat 64 (48 * j + 24) := by
  interval_cases j <;> decide

abbrev firstClobbers : List Reg := [.x5, .x10, .x11, .x29, .x30, .x31]
abbrev secondClobbers : List Reg := [.x5, .x10, .x11, .x30, .x31]

/-- Store the first PRF seed. The last pair in an odd-length layer skips the
    second store. -/
theorem first (s : MachineState) (p : Word) (j : Nat) (len : Word) (ans : BitVec 256)
    (hj : j < 12) (hp : SlotValid p) (hpc : s.pc = 0x3518#64) (h : Layout s)
    (hPtr : s.getReg .x14 + s.getReg .x30 = p)
    (hIndex : s.getReg .x29 = BitVec.ofNat 64 (2 * j)) (hLen : s.getReg .x13 = len)
    (ha : AnswerAt s ans) :
    ∃ t, Steps signImage s 14 14 t ∧
      t.pc = (if len ≤ BitVec.ofNat 64 (2 * j + 1) then 0x3588#64 else 0x3550#64) ∧
      t.getReg .x29 = BitVec.ofNat 64 (2 * j + 1) ∧
      SlotAt t p (seedNodeCFromPair ans 0) ∧ RegsPreserved firstClobbers s t ∧
      MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  let t := firstBlock.res.toState s
  have hv0 : accessValid p 8 = true := by simpa using slot_valid hp 0
  have hv1 : accessValid (p + 8#64) 8 = true := slot_valid hp 1
  have hv2 : accessValid (p + 16#64) 8 = true := slot_valid hp 2
  have ho : firstBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, firstBlock.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, BinOp.eval, h.queryPtr, hPtr, hv0, hv1, hv2]
  have hcnt : t.getReg .x29 = BitVec.ofNat 64 (2 * j + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x29) 1#64 = _
    rw [hIndex, bump j hj]
  refine ⟨t, symRun_sound firstBlock codeAt_sign_block_3518 s hpc ho, ?_, hcnt, ?_,
    SymState.regsPreserved (st := firstBlock.res.st) rfl s _, ?_⟩
  · have hc : CmpOp.eval .geu (t.getReg .x29) (s.getReg .x13) =
        decide (len ≤ BitVec.ofNat 64 (2 * j + 1)) := by
      rw [hcnt, hLen]
      exact bv_uge_eq _ _
    change (if CmpOp.eval .geu (t.getReg .x29) (s.getReg .x13) then _ else _) = _
    simp [hc, E.eval]
  · unfold SlotAt
    rw [seedSlot]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, firstBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hPtr, h.queryPtr, slot_distinct, slot_zero, eq_comm (a := p), h.digitMask, h.lowMask,
        ha.1, ha.2.1, BitVec.or_comm]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have hh := hw (p.toNat, p.toNat + 24) (by simp)
    simp only [firstBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, BinOp.eval, hPtr] <;> intro he
    · rw [he, (show (p + 16#64).toNat = p.toNat + 16 from slot_offset hp 2)] at hh
      omega
    · rw [he, (show (p + 8#64).toNat = p.toNat + 8 from slot_offset hp 1)] at hh
      omega
    · rw [he] at hh
      omega

/-- Store the second PRF seed when the layer has a chain at that index. -/
theorem second (s : MachineState) (base p : Word) (j : Nat) (ans : BitVec 256)
    (hj : j < 12) (hp : SlotValid p) (hpc : s.pc = 0x3550#64) (h : Layout s)
    (hBase : s.getReg .x14 = base) (hPtr : base + BitVec.ofNat 64 (48 * j + 24) = p)
    (hIndex : s.getReg .x29 = BitVec.ofNat 64 (2 * j + 1))
    (hFactor : s.getReg .x28 = (3#64 <<< 35)) (ha : AnswerAt s ans) :
    ∃ t, Steps signImage s 14 17 t ∧ t.pc = 0x3588#64 ∧
      SlotAt t p (seedNodeCFromPair ans 1) ∧ RegsPreserved secondClobbers s t ∧
      MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  let t := secondBlock.res.toState s
  have hv0 : accessValid p 8 = true := by simpa using slot_valid hp 0
  have hv1 : accessValid (p + 8#64) 8 = true := slot_valid hp 1
  have hv2 : accessValid (p + 16#64) 8 = true := slot_valid hp 2
  have hAddr : s.getReg .x14 + BinOp.eval .mulhu (s.getReg .x29 <<< 32) (s.getReg .x28) = p := by
    rw [hBase, hIndex, hFactor, oddOffset j hj, hPtr]
  have hAddrSym : BinOp.eval .add (s.getReg .x14)
      (BinOp.eval .mulhu (BinOp.eval .sll (s.getReg .x29) 32#64) (s.getReg .x28)) = p := hAddr
  have hAddrEval : s.getReg .x14 + rv64_mulhu (s.getReg .x29 <<< 32) (s.getReg .x28) = p := hAddr
  have ho : secondBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, secondBlock.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, h.queryPtr, hAddrSym, hv0, hv1, hv2]
  refine ⟨t, symRun_sound secondBlock codeAt_sign_block_3550 s hpc ho, rfl, ?_,
    SymState.regsPreserved (st := secondBlock.res.st) rfl s _, ?_⟩
  · unfold SlotAt
    rw [seedSlot]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, secondBlock.res, memEval, Addr.eval, E.eval, hAddrSym, hAddrEval,
        h.queryPtr, slot_distinct, slot_zero, eq_comm (a := p), h.digitMask, h.lowMask,
        ha.2.2.1, ha.2.2.2, BitVec.or_comm, BinOp.eval]
  · apply SymState.memEqOutside
    intro kv hk w hw
    have hh := hw (p.toNat, p.toNat + 24) (by simp)
    simp only [secondBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hAddrSym] <;> intro he
    · rw [he, (show (p + 16#64).toNat = p.toNat + 16 from slot_offset hp 2)] at hh
      omega
    · rw [he, (show (p + 8#64).toNat = p.toNat + 8 from slot_offset hp 1)] at hh
      omega
    · rw [he] at hh
      omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedStore
