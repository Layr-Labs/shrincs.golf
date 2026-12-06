import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOwnerSlot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (rootBuffer signStack)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

shrincs_block storeBlock := symRun {} sign_block_1b54 0x1b54#64 11

abbrev storeClobbers : List Reg := [.x10, .x11, .x12, .x19, .x23, .x25]

private theorem slot_valid (p : Word) (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  obtain ⟨_, ha, hb⟩ := hp
  have hj := j.isLt
  have hm : MEMORY_BYTES < 2 ^ 64 := by decide
  apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- Move the hidden RV64 return object into the current owner-row slot,
then advance the loop registers and select the next call or the row exit. -/
theorem store_owner (s : MachineState) (p : Word) (node : NodeC) (owner remaining : Nat)
    (hpc : s.pc = 0x1b54#64) (hsp : s.getReg .x2 = signStack)
    (hptr : s.getReg .x25 = p) (hp : SlotValid p)
    (hroot : SlotAt s rootBuffer node) (hown : s.getReg .x19 = BitVec.ofNat 64 owner)
    (hrem : s.getReg .x23 = BitVec.ofNat 64 (remaining + 1))
    (ho : owner < 256) (hr : remaining < 256) :
    let t := storeBlock.res.toState s
    Steps signImage s 10 10 t ∧
      t.pc = (if remaining = 0 then 0x1b7c#64 else 0x1b34#64) ∧
      SlotAt t p node ∧ t.getReg .x25 = p + 24#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 (owner + 1) ∧ t.getReg .x23 = BitVec.ofNat 64 remaining ∧
      RegsPreserved storeClobbers s t ∧ MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
  have h0 : accessValid p 8 = true := by simpa using slot_valid p hp 0
  have h1 : accessValid (p + 8#64) 8 = true := slot_valid p hp 1
  have h2 : accessValid (p + 16#64) 8 = true := slot_valid p hp 2
  have hObl : storeBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, storeBlock.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, hsp, hptr, h0, h1, h2]
  let t := storeBlock.res.toState s
  have hcounter : t.getReg .x23 = BitVec.ofNat 64 remaining := by
    change s.getReg .x23 + 0xffffffffffffffff#64 = _
    rw [hrem, bv_add_neg_one (by omega)]
  have howner : t.getReg .x19 = BitVec.ofNat 64 (owner + 1) := by
    change (wordResult .add ((s.getReg .x19).truncate 32) 1#32).signExtend 64 = _
    rw [hown]
    interval_cases owner <;> rfl
  have hframe : MemEqOutside [(p.toNat, p.toNat + 24)] s t := by
    apply SymState.memEqOutside s
    intro kv hk a ha he
    have hh := ha (p.toNat, p.toNat + 24) (by simp)
    have hbound := hp.2.2
    change p.toNat + 24 ≤ 2 ^ 24 at hbound
    simp only [storeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      rw [he] at hh <;>
      simp only [Addr.eval, E.eval, hptr, BitVec.toNat_add, BitVec.add_zero,
        show (8#64 : Word).toNat = 8 by rfl, show (16#64 : Word).toNat = 16 by rfl] at hh <;> omega
  have hstep : Steps signImage s 10 10 t := symRun_sound storeBlock codeAt_sign_block_1b54 s hpc hObl
  have hpExpr : storeBlock.res.pc = .ite .ne
      (.bin .add (.reg .x23) (.c 0xffffffffffffffff#64)) (.c 0#64)
      (.c 0x1b34#64) (.c 0x1b7c#64) := rfl
  have hpEval := (Result.toState_pc storeBlock.res s).trans (congrArg (E.eval s) hpExpr)
  have hc' : s.getReg .x23 + 0xffffffffffffffff#64 = BitVec.ofNat 64 remaining := hcounter
  simp only [E.eval, CmpOp.eval, BinOp.eval, hc'] at hpEval
  have hbranch : t.pc = if remaining = 0 then 0x1b7c#64 else 0x1b34#64 := by
    rw [hpEval]
    have he : BitVec.ofNat 64 remaining = 0#64 ↔ remaining = 0 := by
      constructor
      · intro hh
        have hn := congrArg BitVec.toNat hh
        rw [bv_ofNat_toNat_of_lt (by omega)] at hn
        exact hn
      · intro hh
        rw [hh]
    by_cases h : remaining = 0 <;> simp [h, he]
  have hslot : SlotAt t p node := by
    obtain ⟨hL, hH, hB⟩ := hroot
    have hlim := p.isLt
    have hp8 : p ≠ p + 8#64 := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, show (8#64 : Word).toNat = 8 by rfl] at hn
      omega
    have hp16 : p ≠ p + 16#64 := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, show (16#64 : Word).toNat = 16 by rfl] at hn
      omega
    have hd : p + 8#64 ≠ p + 16#64 := by
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, show (8#64 : Word).toNat = 8 by rfl,
        show (16#64 : Word).toNat = 16 by rfl] at hn
      omega
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, storeBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hsp, hptr, hp8, hp16, hd,
        show signStack + 56#64 = rootBuffer by rfl,
        show signStack + 64#64 = rootBuffer + 8#64 by rfl,
        show signStack + 72#64 = rootBuffer + 16#64 by rfl, hL, hH, hB]
  exact ⟨hstep, hbranch, hslot, congrArg (· + 24#64) hptr, howner, hcounter,
    Base.SymState.regsPreserved rfl s _, hframe⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOwnerSlot
