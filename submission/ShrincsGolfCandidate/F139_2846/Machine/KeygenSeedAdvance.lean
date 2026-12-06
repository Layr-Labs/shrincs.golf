import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeeds
import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

set_option maxRecDepth 8000

def PairValid (p : Word) : Prop :=
  SlotValid p ∧ p.toNat + 48 ≤ MEMORY_BYTES

private theorem pairWord {p : Word} (hp : PairValid p) (j : Fin 6) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ha := hp.1.2.1
  have hr := hp.2
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem extractHalf (a : BitVec 256) (base off : Nat) (hoff : off + 64 ≤ 128) :
    (a.extractLsb' base 128).extractLsb' off 64 = a.extractLsb' (base + off) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show off + i < 128 by omega, Nat.add_assoc]

private theorem seedSlot (a : BitVec 256) (i : Nat) :
    let b := 128 * (i % 2)
    chainSlot (seedNodeCFromPair a i) =
      (a.extractLsb' b 64, (a.extractLsb' (b + 64) 64 &&& 0x00ffffffffffffff#64) |||
        ((a.extractLsb' (b + 64) 64 >>> 1) &&& 0x7f00000000000000#64),
        (a.extractLsb' (b + 64) 64 <<< 7) >>> 63) := by
  simp only [seedNodeCFromPair, chainSlot_seed, extractHalf a _ 0 (by decide),
    extractHalf a _ 64 (by decide), Nat.add_zero]

shrincs_block storePair := symRun { noAlias := true } keygen_block_15dc 0x15dc#64 27

/-- Lay out both halves of a seed answer in the seed array and advance the
    pointer and pair counters. -/
theorem store (s : MachineState) (p counter pair : Word) (a : BitVec 256)
    (hp : PairValid p) (hpc : s.pc = 0x15dc#64)
    (hPtr : s.getReg .x7 = p + 24#64) (hReq : s.getReg .x17 = 0x1000#64)
    (hMask : s.getReg .x16 = 0x00ffffffffffffff#64)
    (hDigitMask : s.getReg .x15 = 0x7f00000000000000#64)
    (hCtr : s.getReg .x14 = counter) (hPair : s.getReg .x13 = pair)
    (hStride : s.getReg .x29 = 0x1000000#64) (hEnd : s.getReg .x28 = 20#64)
    (h0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (h1 : s.getMem 0x1188#64 = a.extractLsb' 64 64)
    (h2 : s.getMem 0x1190#64 = a.extractLsb' 128 64)
    (h3 : s.getMem 0x1198#64 = a.extractLsb' 192 64) :
    ∃ t, Steps keygenImage s 26 26 t ∧
      t.pc = (if (counter + 2#64).ult 20#64 then 0x15a0#64 else 0x1644#64) ∧
      SlotAt t p (seedNodeCFromPair a 0) ∧ SlotAt t (p + 24#64) (seedNodeCFromPair a 1) ∧
      t.getReg .x7 = p + 72#64 ∧ t.getReg .x13 = pair + 0x1000000#64 ∧
      t.getReg .x14 = counter + 2#64 ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x13, .x14, .x30] s t ∧
      MemEqOutside [(p.toNat, p.toNat + 48)] s t := by
  have hv0 : accessValid p 8 = true := by simpa using pairWord hp 0
  have hv1 : accessValid (p + 8#64) 8 = true := pairWord hp 1
  have hv2 : accessValid (p + 16#64) 8 = true := pairWord hp 2
  have hv3 : accessValid (p + 24#64) 8 = true := pairWord hp 3
  have hv4 : accessValid (p + 32#64) 8 = true := pairWord hp 4
  have hv5 : accessValid (p + 40#64) 8 = true := pairWord hp 5
  have hl := hp.1.1
  have hr := hp.2
  unfold MEMORY_BYTES at hr
  have hNe (w d : Word) (hw : w.toNat < 0x1320) (hd : d.toNat < 48) : w ≠ p + d := by
    intro he
    simp only [he, BitVec.toNat_add] at hw
    omega
  have hn0 (w : Word) (hw : w.toNat < 0x1320) : w ≠ p := by
    intro he
    rw [he] at hw
    omega
  have ha0 : (0x1190#64 : Word).toNat < 0x1320 := by decide
  have ha1 : (0x1198#64 : Word).toNat < 0x1320 := by decide
  have hAddr (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hZero (d : Word) : p + d = p ↔ d = (0 : Word) := by
    have h := hAddr d 0
    rw [show p + (0 : Word) = p from BitVec.add_zero p] at h
    exact h
  have ho : storePair.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, storePair.res, Oblig.all, Oblig.holds, Addr.eval,
      E.eval, hPtr, hReq, BitVec.add_assoc, hv0, hv1, hv2, hv3, hv4, hv5, hn0 _ ha0, hn0 _ ha1,
      hNe _ _ ha0 (by decide : (8#64 : Word).toNat < 48),
      hNe _ _ ha0 (by decide : (16#64 : Word).toNat < 48),
      hNe _ _ ha1 (by decide : (8#64 : Word).toNat < 48),
      hNe _ _ ha1 (by decide : (16#64 : Word).toNat < 48)]
  let t := storePair.res.toState s
  refine ⟨t, symRun_sound storePair codeAt_keygen_block_15dc s hpc ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [t, storePair.res, E.eval, BinOp.eval, CmpOp.eval, hCtr, hEnd]
  · unfold SlotAt
    rw [seedSlot]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, storePair.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hPtr, hReq, BitVec.add_assoc, hZero, hAddr, eq_comm (a := p), hMask, hDigitMask, h0, h1,
        BitVec.or_comm]
  · unfold SlotAt
    rw [seedSlot]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [t, storePair.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hPtr, hReq, BitVec.add_assoc, hAddr, hMask, hDigitMask, h2, h3, BitVec.or_comm]
  · change s.getReg .x7 + 48#64 = _
    rw [hPtr, BitVec.add_assoc]
    rfl
  · change s.getReg .x13 + s.getReg .x29 = _
    rw [hPair, hStride]
  · change s.getReg .x14 + 2#64 = _
    rw [hCtr]
  · exact Base.SymState.regsPreserved (st := storePair.res.st) rfl s _
  · apply SymState.memEqOutside
    intro kv hk w hw
    have h := hw (p.toNat, p.toNat + 48) (by simp)
    simp only [storePair.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval, E.eval, hPtr, BitVec.add_assoc] <;> intro he <;>
      simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance
