import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedMix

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

open private chainSlot_extend extractByte_seed_digit mixDigit from
  ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedMix

shrincs_block mixBlock := symRun {} sign_block_33a8 0x33a8#64 18

private def wordIndex (c : Word) : Word :=
  BinOp.eval (.w .divu) c 6#64

private def wordAddress (c : Word) : Word :=
  (wordIndex c <<< 3) + 0x1180#64

private def wordShift (c : Word) : Word :=
  (c - wordIndex c * 6#64) * 10#64

private theorem answerWord (s : MachineState) (ext : BitVec 256) (ch : Nat) (hc : ch < 23)
    (h : AnswerAt s ext) :
    s.getMem (wordAddress (BitVec.ofNat 64 ch)) = ext.extractLsb' (64 * (ch / 6)) 64 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  interval_cases ch <;> first | exact h0 | exact h1 | exact h2 | exact h3

private theorem word_address_valid (ch : Nat) (hc : ch < 23) :
    accessValid (wordAddress (BitVec.ofNat 64 ch)) 8 = true := by
  interval_cases ch <;> decide

private theorem word_shift (ch : Nat) (hc : ch < 23) :
    (wordShift (BitVec.ofNat 64 ch)).toNat % 64 = 10 * (ch % 6) := by
  interval_cases ch <;> decide

abbrev clobbers : List Reg := [.x5, .x8, .x10, .x13, .x16, .x17]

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
    (hc : ch < 23) (hPtr : s.getReg .x8 = p + 8#64)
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
    (hp : SlotValid p) (hc : ch < 23) (hPtr : s.getReg .x8 = p + 8#64)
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
theorem step (s : MachineState) (p : Word) (raw : BitVec 128) (ext : BitVec 256) (ch n : Nat)
    (hp : SlotValid p) (hc : ch < 23) (hn : 0 < n) (hnMax : n ≤ 23) (hpc : s.pc = 0x33a8#64)
    (hPtr : s.getReg .x8 = p + 8#64) (hCount : s.getReg .x13 = BitVec.ofNat 64 ch)
    (hLen : s.getReg .x10 = BitVec.ofNat 64 n) (hSix : s.getReg .x11 = 6#64)
    (hTen : s.getReg .x12 = 10#64) (hBase : s.getReg .x14 = 0x1000#64)
    (hRadix : s.getReg .x15 = 139#64) (hAnswer : AnswerAt s ext)
    (hRaw : SlotAt s p (seedNodeC raw)) :
    ∃ t, Steps signImage s 18 30 t ∧
      t.pc = (if n = 1 then 0x33f0#64 else 0x33a8#64) ∧
      t.getReg .x10 = BitVec.ofNat 64 (n - 1) ∧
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
  have hRemaining : t.getReg .x10 = BitVec.ofNat 64 (n - 1) := by
    change s.getReg .x10 + 0xffffffffffffffff#64 = _
    rw [hLen, show (0xffffffffffffffff#64 : Word) = -BitVec.ofNat 64 1 from rfl,
      ← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega)]
  have hZero : (BitVec.ofNat 64 (n - 1) = 0#64) ↔ n = 1 := by
    interval_cases n <;> decide
  have hTpc : t.pc = (if n = 1 then 0x33f0#64 else 0x33a8#64) := by
    have hr : s.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := hRemaining
    simp [t, mixBlock.res, E.eval, CmpOp.eval, BinOp.eval, hr, hZero]
  have hPtr' : t.getReg .x8 = p + 8#64 + 24#64 := congrArg (· + 24#64) hPtr
  exact ⟨t, symRun_sound mixBlock codeAt_sign_block_33a8 s hpc ho, hTpc, hRemaining, hPtr', hCounter,
    mixSlot s p raw ext ch hp hc hPtr hCount hSix hTen hBase hRadix hAnswer hRaw,
    Base.SymState.regsPreserved (st := mixBlock.res.st) rfl s _, mixFrame s p hp hPtr⟩

def SeedsAt (s : MachineState) (p : Word) (ch n : Nat) (nodes : Nat → NodeC) : Prop :=
  ∀ i : Fin n, SlotAt s (p + BitVec.ofNat 64 (24 * i.val)) (nodes (ch + i.val))

structure MixRegs (s : MachineState) (p : Word) (ch n : Nat) : Prop where
  ptr : s.getReg .x8 = p + 8#64
  count : s.getReg .x13 = BitVec.ofNat 64 ch
  len : s.getReg .x10 = BitVec.ofNat 64 n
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
theorem loop (s : MachineState) (p : Word) (ch n : Nat) (raw : Nat → BitVec 128) (ext : BitVec 256)
    (hCount : ch + n ≤ 23) (hLow : 0x1320 ≤ p.toNat) (hAlign : p.toNat % 8 = 0)
    (hHigh : p.toNat + 24 * n ≤ MEMORY_BYTES)
    (hpc : s.pc = (if n = 0 then 0x33f0#64 else 0x33a8#64)) (h : MixRegs s p ch n)
    (hAnswer : AnswerAt s ext) (hSeeds : SeedsAt s p ch n (fun c => seedNodeC (raw c))) :
    ∃ t, Steps signImage s (18 * n) (30 * n) t ∧ t.pc = 0x33f0#64 ∧
      SeedsAt t p ch n (fun c => seedNodeCExt (raw c) (seedExt10 ext c)) ∧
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
    have hSeed : SlotAt s p (seedNodeC (raw ch)) := by
      have h := hSeeds 0
      change SlotAt s (p + (0 : Word)) (seedNodeC (raw ch)) at h
      rwa [show p + (0 : Word) = p from BitVec.add_zero p] at h
    obtain ⟨u, hStep, huPc, huRemaining, huPtr, huCount, huSeed, huReg, huMem⟩ :=
      step s p (raw ch) ext ch (n + 1) hp (by omega) (by omega) (by omega) (by simpa using hpc)
        h.ptr h.count h.len h.six h.ten h.base h.radix hAnswer hSeed
    have hu : MixRegs u (p + 24#64) (ch + 1) n :=
      ⟨by rw [huPtr]; simp only [BitVec.add_assoc]; rfl,
        huCount, huRemaining, (huReg .x11 (by decide)).trans h.six,
        (huReg .x12 (by decide)).trans h.ten, (huReg .x14 (by decide)).trans h.base,
        (huReg .x15 (by decide)).trans h.radix⟩
    have huAnswer : AnswerAt u ext := by
      have keep (a : Word) (ha : a.toNat < 0x1320) : u.getMem a = s.getMem a :=
        huMem a (fun r hr => by rcases List.mem_singleton.mp hr with rfl; left; simp; omega)
      exact ⟨(keep _ (by decide)).trans hAnswer.1, (keep _ (by decide)).trans hAnswer.2.1,
        (keep _ (by decide)).trans hAnswer.2.2.1, (keep _ (by decide)).trans hAnswer.2.2.2⟩
    have huSeeds : SeedsAt u (p + 24#64) (ch + 1) n
        (fun c => seedNodeC (raw c)) := by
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

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedMix
