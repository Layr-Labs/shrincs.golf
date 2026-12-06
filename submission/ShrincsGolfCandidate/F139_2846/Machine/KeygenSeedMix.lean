import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedExtension
import ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

shrincs_block mixBlock := symRun {} keygen_block_13bc 0x13bc#64 19

private def wordIndex (c : Word) : Word :=
  BinOp.eval (.w .divu) (c &&& 255#64) 6#64

private def wordAddress (c : Word) : Word :=
  (wordIndex c <<< 3) + 0x1180#64

private def wordShift (c : Word) : Word :=
  (c - wordIndex c * 6#64) * 10#64

private theorem answerWord (s : MachineState) (ext : BitVec 256) (ch : Nat) (hc : ch < 20)
    (h : AnswerAt s ext) :
    s.getMem (wordAddress (BitVec.ofNat 64 ch)) = ext.extractLsb' (64 * (ch / 6)) 64 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  interval_cases ch <;> first | exact h0 | exact h1 | exact h2 | exact h3

private theorem word_address_valid (ch : Nat) (hc : ch < 20) :
    accessValid (wordAddress (BitVec.ofNat 64 ch)) 8 = true := by
  interval_cases ch <;> decide

private theorem word_shift (ch : Nat) (hc : ch < 20) :
    (wordShift (BitVec.ofNat 64 ch)).toNat % 64 = 10 * (ch % 6) := by
  interval_cases ch <;> decide

private theorem replaceSeedHigh (payload : BitVec 56) (before after : BitVec 64) :
    replaceByte (payload.zeroExtend 64 ||| (before <<< 56)) 7 (after.truncate 8) =
      payload.zeroExtend 64 ||| (after <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [replaceByte_getLsbD _ 7 _ (by decide) i hi]
  by_cases hlo : i < 56
  · simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, hlo, show ¬ 56 ≤ i by omega]
  · have hh : i - 56 < 8 := by omega
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.zeroExtend, BitVec.truncate_eq_setWidth, hi, hlo, hh, show 56 ≤ i by omega]
    rfl

/-- Extending a seed updates the digit byte and preserves the 121 payload bits. -/
private theorem chainSlot_extend (a : BitVec 128) (e : BitVec 10) :
    let raw := chainSlot (seedNodeC a)
    chainSlot (seedNodeCExt a e) =
      (raw.1, replaceByte raw.2.1 7
        ((BitVec.ofNat 64 (((a.extractLsb' 121 7).toNat + 128 * e.toNat) % 139)).truncate 8),
        raw.2.2) := by
  dsimp only
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  let low := (a.extractLsb' 64 57).extractLsb' 0 56
  let before := BitVec.ofNat 64 (a.extractLsb' 121 7).toNat
  let after := BitVec.ofNat 64 (((a.extractLsb' 121 7).toNat + 128 * e.toNat) % 139)
  change (packNodeM (a.extractLsb' 0 64, low, (seedNodeCExt a e).2.2)).2 =
    replaceByte (packNodeM (a.extractLsb' 0 64, low, (seedNodeC a).2.2)).2 7 (after.truncate 8)
  rw [packNodeM_high, packNodeM_high]
  exact (replaceSeedHigh low before after).symm

private theorem extractByte_seed_digit (a : BitVec 128) :
    extractByte (chainSlot (seedNodeC a)).2.1 7 = (a.extractLsb' 121 7).zeroExtend 8 := by
  rw [chainSlot_seed]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMask₀ : (0x00ffffffffffffff#64).getLsbD (56 + i) = false := by
    interval_cases i <;> decide
  have hMask₁ : (0x7f00000000000000#64).getLsbD (56 + i) = decide (i < 7) := by
    interval_cases i <;> decide
  simp only [extractByte_getLsbD, BitVec.getLsbD_or, BitVec.getLsbD_and,
    hMask₀, hMask₁, Bool.and_false, Bool.false_or, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.zeroExtend,
    BitVec.getLsbD_setWidth]
  by_cases h : i < 7
  · simp [h, show 1 + (56 + i) < 64 by omega, show 64 + (1 + (56 + i)) = 121 + i by omega]
  · simp [h]

private theorem seedExt10_word (ext : BitVec 256) (ch : Nat) :
    seedExt10 ext ch = (ext.extractLsb' (64 * (ch / 6)) 64).extractLsb' (10 * (ch % 6)) 10 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : 10 * (ch % 6) + i < 64 := by omega
  simp [seedExt10, BitVec.getLsbD_extractLsb', hi, hs, Nat.add_assoc]

/-- The RISC-V remainder fits in one byte and uses both portions of the seed. -/
private theorem seedExtension_rem (lo : BitVec 7) (hi : BitVec 10) :
    (((lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 7)).truncate 32 % 139#32).truncate 8) =
      (BitVec.ofNat 64 ((lo.toNat + 128 * hi.toNat) % 139)).truncate 8 := by
  have hl := lo.isLt
  have hh := hi.isLt
  have hOr := bv_or_shift_eq_add (b := hi.toNat) (k := 7) hl (by decide)
    (by omega : hi.toNat * 2 ^ 7 < 2 ^ 64)
  have hLo : lo.zeroExtend 64 = BitVec.ofNat 64 lo.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hHi : hi.zeroExtend 64 = BitVec.ofNat 64 hi.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [hLo, hHi, hOr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_umod]
  change ((lo.toNat + hi.toNat * 128) % 2 ^ 64 % 2 ^ 32 % 139) % 256 =
    ((lo.toNat + 128 * hi.toNat) % 139 % 2 ^ 64) % 256
  rw [Nat.mul_comm hi.toNat 128]
  have hb : lo.toNat + 128 * hi.toNat < 2 ^ 32 := by omega
  have hc : lo.toNat + 128 * hi.toNat < 2 ^ 64 := by omega
  have hd : (lo.toNat + 128 * hi.toNat) % 139 < 2 ^ 64 := by omega
  simp only [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hd]

private theorem shiftExtension (a : Word) :
    (a <<< 54) >>> 47 = ((a.extractLsb' 0 10).zeroExtend 64 <<< 7) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hl : i < 7
  · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hl, show 47 + i < 54 by omega]
  · by_cases hh : i < 17
    · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, show 47 + i < 64 by omega,
        show ¬ 47 + i < 54 by omega, show i - 7 < 10 by omega, show 47 + i - 54 = i - 7 by omega, hl]
      rfl
    · simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, show ¬ 47 + i < 64 by omega,
        show ¬ i - 7 < 10 by omega]

private theorem extractShift (a : Word) (k : Nat) :
    (a >>> k).extractLsb' 0 10 = a.extractLsb' k 10 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, hi, Nat.add_comm]

private theorem mixDigit (lo : BitVec 7) (ext : BitVec 256) (ch : Nat) :
    let a := ext.extractLsb' (64 * (ch / 6)) 64 >>> (10 * (ch % 6))
    (BinOp.eval (.w .remu) (((a <<< 54) >>> 47) ||| lo.zeroExtend 64) 139#64).truncate 8 =
      (BitVec.ofNat 64 ((lo.toNat + 128 * (seedExt10 ext ch).toNat) % 139)).truncate 8 := by
  dsimp only
  rw [shiftExtension, extractShift, ← seedExt10_word, BitVec.or_comm]
  let w := lo.zeroExtend 64 ||| ((seedExt10 ext ch).zeroExtend 64 <<< 7)
  have hc (z : BitVec 32) : (z.signExtend 64).truncate 8 = z.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_signExtend]
    simp [show i < 32 by omega, show i < 64 by omega]
  change (((w.truncate 32 % 139#32).signExtend 64).truncate 8) = _
  rw [hc]
  exact seedExtension_rem lo (seedExt10 ext ch)

abbrev clobbers : List Reg := [.x5, .x8, .x13, .x16, .x17]

private theorem mixFrame (s : MachineState) (p : Word) (hp : SlotValid p)
    (hPtr : s.getReg .x8 = p + 8#64) :
    MemEqOutside [(p.toNat + 8, p.toNat + 16)] s (mixBlock.res.toState s) := by
  apply SymState.memEqOutside
  intro kv hk w hw
  have h := hw (p.toNat + 8, p.toNat + 16) (by simp)
  simp only [mixBlock.res, List.mem_singleton] at hk
  subst kv
  simp [Addr.eval, E.eval, hPtr]
  intro he
  have hh := hp.2.2
  unfold MEMORY_BYTES at hh
  simp only [he, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  omega

private theorem mixStored (s : MachineState) (p : Word) (ch : Nat)
    (hPtr : s.getReg .x8 = p + 8#64)
    (hCount : s.getReg .x13 = BitVec.ofNat 64 ch)
    (hSix : s.getReg .x11 = 6#64) (hTen : s.getReg .x12 = 10#64)
    (hBase : s.getReg .x14 = 0x1000#64) (hRadix : s.getReg .x15 = 139#64) :
    let ctr := BitVec.ofNat 64 ch
    let a := s.getMem (((wordIndex ctr <<< 3) + 0x1000#64) + 0x180#64)
    let e := a >>> ((wordShift ctr).toNat % 64)
    let lo := (extractByte (s.getMem (p + 8#64)) 7).zeroExtend 64
    let digit := (BinOp.eval (.w .remu) (((e <<< 54) >>> 47) ||| lo) 139#64).truncate 8
    (mixBlock.res.toState s).getMem (p + 8#64) = replaceByte (s.getMem (p + 8#64)) 7 digit := by
  simp only [mixBlock.res, memEval, Addr.eval, E.eval, hPtr, hCount, hSix, hBase, hTen, hRadix,
    BinOp.eval, UnOp.eval, StoreKind.merge, LoadKind.fromWord, Result.toState_getMem,
    BitVec.add_zero, if_true, wordIndex, wordShift]
  rfl

private theorem mixHigh (s : MachineState) (p : Word) (raw : BitVec 128) (ext : BitVec 256) (ch : Nat)
    (hc : ch < 20) (hPtr : s.getReg .x8 = p + 8#64)
    (hCount : s.getReg .x13 = BitVec.ofNat 64 ch)
    (hSix : s.getReg .x11 = 6#64) (hTen : s.getReg .x12 = 10#64)
    (hBase : s.getReg .x14 = 0x1000#64) (hRadix : s.getReg .x15 = 139#64)
    (hAnswer : AnswerAt s ext) (ha : s.getMem (p + 8#64) = (chainSlot (seedNodeC raw)).2.1) :
    (mixBlock.res.toState s).getMem (p + 8#64) =
      (chainSlot (seedNodeCExt raw (seedExt10 ext ch))).2.1 := by
  have hLow : (extractByte (s.getMem (p + 8#64)) 7).zeroExtend 64 =
      (raw.extractLsb' 121 7).zeroExtend 64 := by
    rw [ha, extractByte_seed_digit]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hAddr : s.getMem (((wordIndex (BitVec.ofNat 64 ch) <<< 3) + 0x1000#64) + 0x180#64) =
      ext.extractLsb' (64 * (ch / 6)) 64 := by
    rw [BitVec.add_assoc]
    exact answerWord s ext ch hc hAnswer
  have hh := mixStored s p ch hPtr hCount hSix hTen hBase hRadix
  dsimp only at hh
  rw [hAddr, word_shift ch hc, hLow, ha, mixDigit] at hh
  exact hh.trans (congrArg (fun n : Word × Word × Word => n.2.1)
    (chainSlot_extend raw (seedExt10 ext ch))).symm

private theorem mixLowWord (s : MachineState) (p : Word) (hp : SlotValid p)
    (hPtr : s.getReg .x8 = p + 8#64) :
    (mixBlock.res.toState s).getMem p = s.getMem p := by
  apply mixFrame s p hp hPtr
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact .inl (by simp)

private theorem mixOverflowWord (s : MachineState) (p : Word) (hp : SlotValid p)
    (hPtr : s.getReg .x8 = p + 8#64) :
    (mixBlock.res.toState s).getMem (p + 16#64) = s.getMem (p + 16#64) := by
  have hh := hp.2.2
  unfold MEMORY_BYTES at hh
  have hp16 : (p + 16#64).toNat = p.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  apply mixFrame s p hp hPtr
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact .inr hp16.ge

private theorem mixSlot (s : MachineState) (p : Word) (raw : BitVec 128) (ext : BitVec 256) (ch : Nat)
    (hp : SlotValid p) (hc : ch < 20) (hPtr : s.getReg .x8 = p + 8#64)
    (hCount : s.getReg .x13 = BitVec.ofNat 64 ch)
    (hSix : s.getReg .x11 = 6#64) (hTen : s.getReg .x12 = 10#64)
    (hBase : s.getReg .x14 = 0x1000#64) (hRadix : s.getReg .x15 = 139#64)
    (hAnswer : AnswerAt s ext) (hRaw : SlotAt s p (seedNodeC raw)) :
    SlotAt (mixBlock.res.toState s) p (seedNodeCExt raw (seedExt10 ext ch)) := by
  have hLow : (chainSlot (seedNodeC raw)).1 =
      (chainSlot (seedNodeCExt raw (seedExt10 ext ch))).1 := by
    simp only [chainSlot, nodeCWords, packNodeM, seedNodeC, seedNodeCExt]
  have hBit : (chainSlot (seedNodeC raw)).2.2 =
      (chainSlot (seedNodeCExt raw (seedExt10 ext ch))).2.2 := by
    simp only [chainSlot, nodeCBit120, seedNodeC, seedNodeCExt]
  refine ⟨?_, mixHigh s p raw ext ch hc hPtr hCount hSix hTen hBase hRadix hAnswer hRaw.2.1, ?_⟩
  · exact (mixLowWord s p hp hPtr).trans (hRaw.1.trans hLow)
  · exact (mixOverflowWord s p hp hPtr).trans (hRaw.2.2.trans hBit)

/-- Consume one ten-bit slice and update the digit at the corresponding
    seed slot. The answer buffer and other seed slots survive the step. -/
theorem step (s : MachineState) (p : Word) (raw : BitVec 128) (ext : BitVec 256) (ch : Nat)
    (hp : SlotValid p) (hc : ch < 20) (hpc : s.pc = 0x13bc#64)
    (hPtr : s.getReg .x8 = p + 8#64) (hCount : s.getReg .x13 = BitVec.ofNat 64 ch)
    (hLen : s.getReg .x10 = 20#64) (hSix : s.getReg .x11 = 6#64)
    (hTen : s.getReg .x12 = 10#64) (hBase : s.getReg .x14 = 0x1000#64)
    (hRadix : s.getReg .x15 = 139#64) (hAnswer : AnswerAt s ext)
    (hRaw : SlotAt s p (seedNodeC raw)) :
    ∃ t, Steps keygenImage s 18 30 t ∧
      t.pc = (if ch + 1 = 20 then 0x1404#64 else 0x13bc#64) ∧
      t.getReg .x8 = p + 8#64 + 24#64 ∧ t.getReg .x13 = BitVec.ofNat 64 (ch + 1) ∧
      SlotAt t p (seedNodeCExt raw (seedExt10 ext ch)) ∧ RegsPreserved clobbers s t ∧
      MemEqOutside [(p.toNat + 8, p.toNat + 16)] s t := by
  let t := mixBlock.res.toState s
  have hp0 : (p + 8#64).toNat % 8 = 0 := by
    have ha := hp.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hp1 : accessValid (p + 8#64 + 7#64) 1 = true := by
    have hh := hp.2.2
    apply accessValid_of_nat <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at * <;> omega
  have hAddrValid : accessValid (wordAddress (BitVec.ofNat 64 ch)) 8 = true :=
    word_address_valid ch hc
  have ho : mixBlock.res.obligs s := by
    simp only [Result.obligs, mixBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hCount, hSix, hBase, hPtr, BinOp.eval, BitVec.add_assoc] at *
    tauto
  have hCounter : t.getReg .x13 = BitVec.ofNat 64 (ch + 1) := by
    change s.getReg .x13 + 1#64 = _
    rw [hCount, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hTpc : t.pc = (if ch + 1 = 20 then 0x1404#64 else 0x13bc#64) := by
    have h : (BitVec.ofNat 64 (ch + 1) = (20#64 : Word)) ↔ ch + 1 = 20 := by
      interval_cases ch <;> decide
    simp [t, mixBlock.res, E.eval, CmpOp.eval, BinOp.eval, hCount, hLen,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, h]
  have hPtr' : t.getReg .x8 = p + 8#64 + 24#64 := congrArg (· + 24#64) hPtr
  exact ⟨t, symRun_sound mixBlock codeAt_keygen_block_13bc s hpc ho, hTpc, hPtr', hCounter,
    mixSlot s p raw ext ch hp hc hPtr hCount hSix hTen hBase hRadix hAnswer hRaw,
    Base.SymState.regsPreserved (st := mixBlock.res.st) rfl s _, mixFrame s p hp hPtr⟩

def seedHalf (pairs : Fin 10 → BitVec 256) (ch : Nat) : BitVec 128 :=
  let pair := pairs ⟨ch / 2 % 10, by omega⟩
  if ch % 2 = 0 then pair.extractLsb' 0 128 else pair.extractLsb' 128 128

def SeedsAt (s : MachineState) (p : Word) (ch n : Nat) (nodes : Nat → NodeC) : Prop :=
  ∀ i : Fin n, SlotAt s (p + BitVec.ofNat 64 (24 * i.val)) (nodes (ch + i.val))

structure MixRegs (s : MachineState) (p : Word) (ch : Nat) : Prop where
  ptr : s.getReg .x8 = p + 8#64
  count : s.getReg .x13 = BitVec.ofNat 64 ch
  len : s.getReg .x10 = 20#64
  six : s.getReg .x11 = 6#64
  ten : s.getReg .x12 = 10#64
  base : s.getReg .x14 = 0x1000#64
  radix : s.getReg .x15 = 139#64

private theorem slotAddress (p : Word) (i k : Nat) :
    p + 24#64 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * k) =
      p + BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 (8 * k) := by
  rw [BitVec.add_assoc p, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]
  exact congrArg (fun n => p + BitVec.ofNat 64 n + BitVec.ofNat 64 (8 * k)) (by omega)

private theorem slotAt_frame {s t : MachineState} {p : Word} {node : NodeC}
    (hm : ∀ k : Fin 3, t.getMem (p + BitVec.ofNat 64 (8 * k.val)) =
      s.getMem (p + BitVec.ofNat 64 (8 * k.val))) (h : SlotAt s p node) : SlotAt t p node := by
  have h0 := hm 0
  change t.getMem (p + (0 : Word)) = s.getMem (p + (0 : Word)) at h0
  rw [show p + (0 : Word) = p from BitVec.add_zero p] at h0
  exact ⟨h0.trans h.1, (hm 1).trans h.2.1, (hm 2).trans h.2.2⟩

/-- Extend the suffix of the seed array. Each step reads the same oracle
    answer and modifies only its own digit byte. -/
theorem loop (s : MachineState) (p : Word) (ch n : Nat) (pairs : Fin 10 → BitVec 256) (ext : BitVec 256)
    (hCount : ch + n = 20) (hLow : 0x1320 ≤ p.toNat) (hAlign : p.toNat % 8 = 0)
    (hHigh : p.toNat + 24 * n ≤ MEMORY_BYTES)
    (hpc : s.pc = (if n = 0 then 0x1404#64 else 0x13bc#64)) (h : MixRegs s p ch)
    (hAnswer : AnswerAt s ext) (hSeeds : SeedsAt s p ch n (fun c => seedNodeC (seedHalf pairs c))) :
    ∃ t, Steps keygenImage s (18 * n) (30 * n) t ∧ t.pc = 0x1404#64 ∧
      SeedsAt t p ch n (fun c => seedNodeCExt (seedHalf pairs c) (seedExt10 ext c)) ∧
      RegsPreserved clobbers s t ∧ MemEqOutside [(p.toNat, p.toNat + 24 * n)] s t := by
  induction n generalizing s p ch with
  | zero =>
    exact ⟨s, Steps.refl s, by simpa using hpc, fun i => Fin.elim0 i,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  | succ n ih =>
    have hp : SlotValid p := ⟨hLow, hAlign, by omega⟩
    have hNext : (p + 24#64).toNat = p.toNat + 24 := by
      unfold MEMORY_BYTES at hHigh
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hSeed : SlotAt s p (seedNodeC (seedHalf pairs ch)) := by
      have h := hSeeds 0
      change SlotAt s (p + (0 : Word)) (seedNodeC (seedHalf pairs ch)) at h
      rwa [show p + (0 : Word) = p from BitVec.add_zero p] at h
    obtain ⟨u, hStep, huPc, huPtr, huCount, huSeed, huReg, huMem⟩ :=
      step s p (seedHalf pairs ch) ext ch hp (by omega) (by simpa using hpc)
        h.ptr h.count h.len h.six h.ten h.base h.radix hAnswer hSeed
    have hu : MixRegs u (p + 24#64) (ch + 1) :=
      ⟨by rw [huPtr]; simp only [BitVec.add_assoc]; rfl,
        huCount, (huReg .x10 (by decide)).trans h.len, (huReg .x11 (by decide)).trans h.six,
        (huReg .x12 (by decide)).trans h.ten, (huReg .x14 (by decide)).trans h.base,
        (huReg .x15 (by decide)).trans h.radix⟩
    have huAnswer : AnswerAt u ext := by
      have keep (a : Word) (ha : a.toNat < 0x1320) : u.getMem a = s.getMem a :=
        huMem a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; simp; omega)
      exact ⟨(keep _ (by decide)).trans hAnswer.1, (keep _ (by decide)).trans hAnswer.2.1,
        (keep _ (by decide)).trans hAnswer.2.2.1, (keep _ (by decide)).trans hAnswer.2.2.2⟩
    have huSeeds : SeedsAt u (p + 24#64) (ch + 1) n
        (fun c => seedNodeC (seedHalf pairs c)) := by
      intro i
      apply slotAt_frame (s := s)
      · intro k
        rw [slotAddress]
        have hi := i.isLt
        have hk := k.isLt
        apply huMem
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        right
        unfold MEMORY_BYTES at hHigh
        simp only [Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have hb := slotAddress p i.val 0
        simp only [Nat.mul_zero, BitVec.add_zero] at hb
        rw [hb]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hSeeds i.succ
    obtain ⟨t, hTail, htPc, htSeeds, htReg, htMem⟩ := ih u (p + 24#64) (ch + 1)
      (by omega) (by rw [hNext]; omega) (by rw [hNext]; omega) (by rw [hNext]; omega)
      (by rw [huPc]; by_cases hz : n = 0 <;> simp [hz] <;> omega) hu huAnswer huSeeds
    refine ⟨t, Steps.of_eq (hStep.trans hTail) (by omega) (by omega), htPc, ?_,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
        refine slotAt_frame (fun k => htMem _ ?_) huSeed
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        have hk := k.isLt
        left
        unfold MEMORY_BYTES at hHigh
        simp only [Prod.fst, hNext, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · have hb := slotAddress p j.val 0
        simp only [Nat.mul_zero, BitVec.add_zero] at hb
        rw [Fin.val_succ, ← hb]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htSeeds j
    · refine (huMem.append htMem).mono (fun a ha r hr => ?_)
      have h := ha (p.toNat, p.toNat + 24 * (n + 1)) (by simp)
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp only [Prod.fst, Prod.snd, hNext] at * <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix
