import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
import ShrincsGolfCandidate.F139_2846.Machine.SignChain
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint (EndpointAt endpointAddress)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots (chainSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)
open private endpointsFrom from ShrincsGolfCandidate.F139_2846.Machine.VerifyHtIdeal
open private maskAfter addEndpoint shift_or shift_shift from
  ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev last (l : Fin 4) := htW l - 1

structure LoopRegs (s : MachineState) (p : Word) (l : Fin 4) (lf ch : Nat)
    (tree mask : Word) (digitsPtr : Word := 0#64) : Prop where
  stack : s.getReg .x2 = p
  treeWord : s.getReg .x8 = tree
  lenReg : s.getReg .x9 = BitVec.ofNat 64 (htL l)
  counter : s.getReg .x18 = BitVec.ofNat 64 ch
  full : s.getReg .x19 = 0#64
  base : s.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24)
  digits : s.getReg .x22 = digitsPtr
  lastReg : s.getReg .x23 = BitVec.ofNat 64 (last l)
  bits : s.getReg .x24 = mask
  stride : s.getReg .x25 = 0x100000000#64

abbrev storeClobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x18, .x24]
abbrev clobbers : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x21, .x22, .x24, .x26, .x27, .x28, .x29, .x30, .x31]
abbrev frame (p : Word) (ch n : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat - 8, p.toNat), (p.toNat + 32, p.toNat + 80),
    (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + n))]

private theorem frame_subset {s t : MachineState} {rs : List (Nat × Nat)}
    (p : Word) (ch n : Nat) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1040) ∨ (0x1180 ≤ r.1 ∧ r.2 ≤ 0x11a0) ∨
      (p.toNat - 8 ≤ r.1 ∧ r.2 ≤ p.toNat) ∨ (p.toNat + 32 ≤ r.1 ∧ r.2 ≤ p.toNat + 80) ∨
      (0x11a8 + 16 * ch ≤ r.1 ∧ r.2 ≤ 0x11a8 + 16 * (ch + n))) :
    MemEqOutside (frame p ch n) s t := by
  apply hm.mono
  intro a ha r hir
  rcases hr r hir with h | h | h | h | h
  · have hh := ha (0x1000, 0x1040) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (0x1180, 0x11a0) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (p.toNat - 8, p.toNat) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (p.toNat + 32, p.toNat + 80) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + n)) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega

private theorem chain_frame {s t : MachineState} (p : Word) (ch : Nat) (hp : StackValid p)
    (hm : MemEqOutside (SignChain.frame (source p) (target p) p) s t) :
    MemEqOutside (frame p ch 1) s t := by
  have hh := hp.2.2
  have hl := hp.1
  have hs := SignChainEnter.saved_toNat p (by omega)
  apply frame_subset p ch 1 hm
  intro r hr
  simp only [SignChain.frame, SignChainSetup.setupRanges, SignChainLoop.workRanges, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · simp only [SignChainEnter.savedRange, Prod.fst, Prod.snd, hs]
    exact Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩))
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)
  · simp only [Prod.fst, Prod.snd, address_toNat p 32 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩)))
  · simp only [Prod.fst, Prod.snd, address_toNat p 56 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))

private theorem call_frame {s t : MachineState} (p : Word) (ch : Nat)
    (hm : MemEqOutside (writes p) s t) : MemEqOutside (frame p ch 1) s t := by
  apply frame_subset p ch 1 hm
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, by simp⟩)))

private def storeCode := sign_block_201c ++ sign_block_2060
shrincs_block storeBlock := symRun {} storeCode 0x201c#64 19

private theorem store (s : MachineState) (p : Word) (l : Fin 4) (lf ch : Nat)
    (tree mask : Word) {digitsPtr : Word} (node : NodeC) (hp : StackValid p) (hc : ch < htL l)
    (hpc : s.pc = 0x201c#64) (h : LoopRegs s p l lf ch tree mask digitsPtr) (hs : SlotAt s (target p) node) :
    ∃ t, Steps signImage s 19 19 t ∧
      t.pc = (if ch + 1 = htL l then 0x2068#64 else 0x1f50#64) ∧
      LoopRegs t p l lf (ch + 1) tree ((chainSlot node).2.2 <<< ch ||| mask) digitsPtr ∧
      EndpointAt t ch node ∧ RegsPreserved storeClobbers s t ∧
      MemEqOutside [(0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + 1))] s t := by
  let t := storeBlock.res.toState s
  have hL := htL_le_23 l
  have hch : ch < 23 := by omega
  have hCode : CodeAt signImage 0x201c#64 storeCode := by
    apply CodeAt.of_take (by decide) (by decide) (by decide)
    rfl
  have hAddr (d : Nat) (hd : d = 1 ∨ d = 2) :
      (((BitVec.ofNat 64 ch <<< 1) + BitVec.ofNat 64 d) <<< 32 >>> 29) + 0x1000#64 + 416#64 =
        endpointAddress ch + BitVec.ofNat 64 (8 * (d - 1)) := by
    interval_cases ch <;> rcases hd with rfl | rfl <;> decide
  have hAddr1 : (((BitVec.ofNat 64 ch <<< 1) + 1#64) <<< 32 >>> 29) + 0x1000#64 + 416#64 =
      endpointAddress ch := by
    simpa only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero] using hAddr 1 (by decide)
  have hAddr2 : (((BitVec.ofNat 64 ch <<< 1) + 2#64) <<< 32 >>> 29) + 0x1000#64 + 416#64 =
      endpointAddress ch + 8#64 := hAddr 2 (by decide)
  have hAddr1flat : (((BitVec.ofNat 64 ch <<< 1) + 1#64) <<< 32 >>> 29) + 4512#64 =
      endpointAddress ch := by
    rw [← hAddr1, BitVec.add_assoc]
    rfl
  have hAddr2flat : (((BitVec.ofNat 64 ch <<< 1) + 2#64) <<< 32 >>> 29) + 4512#64 =
      endpointAddress ch + 8#64 := by
    rw [← hAddr2, BitVec.add_assoc]
    rfl
  have hAddr1simp : (BitVec.ofNat 64 ch <<< 33 + 4294967296#64) >>> 29 + 4512#64 =
      endpointAddress ch := by interval_cases ch <;> decide
  have hAddr2simp : (BitVec.ofNat 64 ch <<< 33 + 8589934592#64) >>> 29 + 4512#64 =
      endpointAddress ch + 8#64 := by interval_cases ch <;> decide
  have hEnd1 : accessValid (endpointAddress ch) 8 = true := by interval_cases ch <;> decide
  have hEnd2 : accessValid (endpointAddress ch + 8#64) 8 = true := by interval_cases ch <;> decide
  have h0 := word_valid p hp 56 (by decide) (by decide)
  have h1 := word_valid p hp 64 (by decide) (by decide)
  have h2 := word_valid p hp 72 (by decide) (by decide)
  have ho : storeBlock.res.obligs s := by
    simp [Result.obligs, storeBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h.stack, h.counter, hAddr1simp, hAddr2simp, h0, h1, h2, hEnd1, hEnd2]
  have hCtr : t.getReg .x18 = BitVec.ofNat 64 (ch + 1) := by
    change s.getReg .x18 + 1#64 = _
    rw [h.counter, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hBits : t.getReg .x24 = ((chainSlot node).2.2 <<< ch ||| mask) := by
    change s.getMem (s.getReg .x2 + 72#64) <<< ((s.getReg .x18).toNat % 64) ||| s.getReg .x24 = _
    rw [h.stack, h.counter, h.bits, show p + 72#64 = (p + 56#64) + 16#64 from by rw [BitVec.add_assoc]; rfl,
      hs.2.2, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega : ch < 64)]
  have hBranch : BitVec.ofNat 64 (ch + 1) = BitVec.ofNat 64 (htL l) ↔ ch + 1 = htL l := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hh
      exact hh
    · intro he
      rw [he]
  refine ⟨t, symRun_sound storeBlock hCode s hpc ho, ?_,
    ⟨h.stack, h.treeWord, h.lenReg, hCtr, h.full, h.base, h.digits, h.lastReg, hBits, h.stride⟩,
    ?_, SymState.regsPreserved (st := storeBlock.res.st) rfl s _, ?_⟩
  · have hPc : t.pc = (if t.getReg .x18 = s.getReg .x9 then 0x2068#64 else 0x1f50#64) := by
      simp [t, storeBlock.res, RegFile.get, E.eval, CmpOp.eval] <;> rfl
    simp only [hPc, hCtr, h.lenReg, hBranch]
  · have heNe : endpointAddress ch ≠ endpointAddress ch + 8#64 := by interval_cases ch <;> decide
    obtain ⟨hs0, hs1, _⟩ := hs
    rw [BitVec.add_assoc] at hs1
    change s.getMem (p + 64#64) = _ at hs1
    simp (config := {decide := true}) [EndpointAt, t, storeBlock.res, Result.toState_getMem,
      memEval, Addr.eval, E.eval, BinOp.eval, h.stack, h.counter, hAddr1, hAddr2, hAddr1flat, hAddr2flat, hAddr1simp, hAddr2simp,
      heNe, Ne.symm heNe, hs0, hs1, chainSlot]
  · apply SymState.memEqOutside
    intro kv hk w hw he
    have hout := hw (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + 1)) (by simp)
    simp only [storeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · change w = (((s.getReg .x18 <<< 1) + 2#64) <<< 32 >>> 29) + 4512#64 at he
      rw [h.counter, hAddr2flat] at he
      rw [he] at hout
      simp only [endpointAddress, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat] at hout
      omega
    · change w = (((s.getReg .x18 <<< 1) + 1#64) <<< 32 >>> 29) + 4512#64 at he
      rw [h.counter, hAddr1flat] at he
      rw [he] at hout
      simp only [endpointAddress, Prod.fst, Prod.snd, BitVec.toNat_ofNat] at hout
      omega

abbrev stepBound (l : Fin 4) := 97 + 35 * last l
abbrev cycleBound (l : Fin 4) := 110 + 173 * last l

structure StepPost (s t : MachineState) (p : Word) (l : Fin 4) (lf ch : Nat)
    (tree mask : Word) (node : NodeC) (c : ExecCost) : Prop where
  pc : t.pc = (if ch + 1 = htL l then 0x2068#64 else 0x1f50#64)
  loop : LoopRegs t p l lf (ch + 1) tree (addEndpoint node ch mask)
  out : EndpointAt t ch node
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (frame p ch 1) s t
  time : c.cycles ≤ cycleBound l
  blocks : c.blocks = last l
  calls : c.calls = last l

theorem step (s : MachineState) (p : Word) (l : Fin 4) (lf ch : Nat)
    (tree mask : Word) (node : NodeC) (hp : StackValid p) (hlo : 0x1320 + 8 ≤ p.toNat)
    (hlf : lf < 4096) (hc : ch < htL l) (hpc : s.pc = 0x1f50#64)
    (h : LoopRegs s p l lf ch tree mask) (hs : SlotAt s (seedSlot p ch) node) :
    SimRun signImage s (VerifyHtIdeal.chain l lf ch tree 0 node (last l)) (stepBound l)
      (fun t x c => StepPost s t p l lf ch tree mask x c) := by
  have hL := htL_le_23 l
  have hStop : last l ≤ 70 := by fin_cases l <;> decide
  have hp0 := slotted p hp 32 (by decide) (by decide)
  have hp1 := slotted p hp 56 (by decide) (by decide)
  have ⟨hv, hvLo, hvSep⟩ := chainSaved p hp hlo
  obtain ⟨u, hsu, huPc, huRa, huSplit, huHeader, huDigits, huArgs, huReg, huMem⟩ :=
    first s p l lf ch (last l) tree node hp hlf (by omega) hpc h.stack h.counter h.base
      h.lastReg h.treeWord h.stride h.digits hs
  have hChain := SignChain.wots u (source p) (target p) p l lf ch tree 0 (last l) node hp0 hp1
    hv hvLo (.inl hvSep) (Nat.zero_le _) hStop huPc huArgs
  simp only [Nat.sub_zero] at hChain
  have hTail := hChain.then_steps_var (M := 46)
    (Q := fun t x c => StepPost s t p l lf ch tree mask x ((ExecCost.mk 23 26 0 0).add c)) (by
    rintro v x c ⟨hvPost, hvTime, hvBlocks, hvCalls⟩ _
    have hvPc : v.pc = 0x1fb8#64 := by rw [hvPost.pc, huRa]; rfl
    have huFull := (huReg .x19 (by decide)).trans h.full
    obtain ⟨w, hvw, hwPc, hwRa, hwDigits, hwFull, hwArgs, hwReg, hwMem⟩ :=
      second v p (w0WotsStep l.val lf ch 0) tree (last l) x hp hvPc
        ((hvPost.regs .x2 (by decide)).trans huArgs.stack)
        ((hvPost.regs .x27 (by decide)).trans huHeader)
        ((hvPost.regs .x8 (by decide)).trans ((huReg .x8 (by decide)).trans h.treeWord))
        ((hvPost.regs .x23 (by decide)).trans ((huReg .x23 (by decide)).trans h.lastReg))
        ((hvPost.regs .x26 (by decide)).trans huSplit)
        ((hvPost.regs .x25 (by decide)).trans ((huReg .x25 (by decide)).trans h.stride))
        ((hvPost.regs .x22 (by decide)).trans huDigits)
        ((hvPost.regs .x19 (by decide)).trans huFull) hvPost.slot
    obtain ⟨y, hwy, hyPost⟩ := SignChain.empty_steps w (source p) (target p) p _ _ tree (last l) x
      hwPc hp0 hp1 hStop hwArgs
    have hyPc : y.pc = 0x201c#64 := by rw [hyPost.pc, hwRa]; rfl
    have hvRegs : RegsPreserved clobbers s v :=
      huReg.trans hvPost.regs (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x)
    have hyRegs : RegsPreserved clobbers s y :=
      (hvRegs.trans hwReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans
        hyPost.regs (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)
    have hyLoop : LoopRegs y p l lf ch tree mask :=
      ⟨(hyRegs .x2 (by decide)).trans h.stack, (hyRegs .x8 (by decide)).trans h.treeWord,
        (hyRegs .x9 (by decide)).trans h.lenReg,
        (hyPost.regs .x18 (by decide)).trans ((hwReg .x18 (by decide)).trans
          ((hvPost.regs .x18 (by decide)).trans ((huReg .x18 (by decide)).trans h.counter))),
        (hyPost.regs .x19 (by decide)).trans hwFull,
        (hyRegs .x20 (by decide)).trans h.base,
        (hyPost.regs .x22 (by decide)).trans hwDigits,
        (hyRegs .x23 (by decide)).trans h.lastReg,
        (hyPost.regs .x24 (by decide)).trans ((hwReg .x24 (by decide)).trans
          ((hvPost.regs .x24 (by decide)).trans ((huReg .x24 (by decide)).trans h.bits))),
        (hyRegs .x25 (by decide)).trans h.stride⟩
    obtain ⟨t, hyt, htPc, htLoop, htAt, htReg, htMem⟩ :=
      store y p l lf ch tree mask x hp hc hyPc hyLoop hyPost.slot
    have hMem := ((((call_frame p ch huMem).trans (chain_frame p ch hp hvPost.mem)).trans
      (call_frame p ch hwMem)).trans (chain_frame p ch hp hyPost.mem)).trans
        (frame_subset p ch 1 htMem (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)))))
    refine ⟨46, 46, t, le_rfl, hvw.trans (hwy.trans hyt), htPc, htLoop, htAt,
      hyRegs.trans htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x),
      hMem, ?_, by simpa [ExecCost.add] using hvBlocks, by simpa [ExecCost.add] using hvCalls⟩
    change 26 + (c.cycles + 46) ≤ cycleBound l
    unfold cycleBound at *
    omega)
  refine (SimRun.steps_then hsu hTail).conseq (by
    change 23 + (28 + 35 * last l + 46) ≤ 97 + 35 * last l
    omega) ?_
  rintro t x c ⟨_, ht, _, rfl⟩ _
  exact ht

private theorem seed_kept {s t : MachineState} {p : Word} {ch n i : Nat} {node : NodeC}
    (hp : StackValid p) (hi : i < 23) (hm : MemEqOutside (frame p ch n) s t)
    (hb : ch + n ≤ 23) (hs : SlotAt s (seedSlot p i) node) :
    SlotAt t (seedSlot p i) node := by
  apply slotAt_of_mem _ hs
  intro k
  have ⟨hlo, _, hhi⟩ := hp
  have hk := k.isLt
  apply hm
  rw [BitVec.add_assoc, bv_ofNat_add, address_toNat p _ (by omega)]
  intro r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

private theorem endpoint_kept {s t : MachineState} {p : Word} {ch n : Nat} {node : NodeC}
    (hp : StackValid p) (hlo : 0x1320 + 8 ≤ p.toNat) (hb : ch + n + 1 ≤ 23)
    (hm : MemEqOutside (frame p (ch + 1) n) s t) (hs : EndpointAt s ch node) :
    EndpointAt t ch node := by
  have keep (d : Nat) (hd : d ≤ 8) :
      t.getMem (endpointAddress ch + BitVec.ofNat 64 d) =
        s.getMem (endpointAddress ch + BitVec.ofNat 64 d) := by
    apply hm
    rw [endpointAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.fst, Prod.snd] <;> omega
  have h0 := keep 0 (by decide)
  rw [show endpointAddress ch + BitVec.ofNat 64 0 = endpointAddress ch from BitVec.add_zero _] at h0
  exact ⟨h0.trans hs.1, (keep 8 (by decide)).trans hs.2⟩

private theorem extend_frame {s u t : MachineState} (p : Word) (ch n : Nat)
    (hu : MemEqOutside (frame p ch 1) s u) (ht : MemEqOutside (frame p (ch + 1) n) u t) :
    MemEqOutside (frame p ch (n + 1)) s t := by
  refine (frame_subset p ch (n + 1) hu ?_).trans (frame_subset p ch (n + 1) ht ?_)
  all_goals
    intro r hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨le_rfl, le_rfl⟩
    · exact Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp <;> omega, by simp <;> omega⟩)))

private theorem mask_cons_wots {ch n : Nat} (hn : ch + n + 1 ≤ 23) (node : NodeC)
    (tail : Fin n → NodeC) (mask : Word) :
    maskAfter (ch + 1) (addEndpoint node ch mask) tail = maskAfter ch mask (Fin.cons node tail) := by
  have hTail : (∑ i : Fin n, nodeCBit120 (tail i) * 2 ^ i.val) < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h := ih (by omega) (fun i => tail i.castSucc)
      have hd := nodeCBit120_lt (tail (Fin.last n))
      have hm := Nat.mul_le_mul_right (2 ^ n) (show nodeCBit120 (tail (Fin.last n)) ≤ 1 by omega)
      simp only [one_mul] at hm
      rw [pow_succ]
      omega
  have hB := nodeCBit120_lt node
  have hWord : wotsOverflowMask (Fin.cons node tail) =
      (chainSlot node).2.2 ||| (wotsOverflowMask tail <<< 1) := by
    simp only [wotsOverflowMask, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ, pow_zero, Nat.mul_one, pow_succ, chainSlot]
    rw [show (∑ i : Fin n, nodeCBit120 (tail i) * (2 ^ i.val * 2)) =
        (∑ i : Fin n, nodeCBit120 (tail i) * 2 ^ i.val) * 2 by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring]
    symm
    apply bv_or_shift_eq_add (k := 1) hB (by decide)
    have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 23 by omega)
    omega
  simp only [maskAfter, addEndpoint, hWord, shift_or, shift_shift]
  rw [Nat.add_comm 1 ch]
  ac_rfl

structure Post (s t : MachineState) (p : Word) (l : Fin 4) (lf ch n : Nat)
    (tree mask : Word) (ends : Fin n → NodeC) (c : ExecCost) : Prop where
  pc : t.pc = 0x2068#64
  loop : LoopRegs t p l lf (htL l) tree (maskAfter ch mask ends)
  out : ∀ i : Fin n, EndpointAt t (ch + i.val) (ends i)
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (frame p ch n) s t
  time : c.cycles ≤ cycleBound l * n
  blocks : c.blocks = last l * n
  calls : c.calls = last l * n

/-- Process the unsigned leaf's chains in order and accumulate its compression inputs. -/
theorem loop (s : MachineState) (p : Word) (l : Fin 4) (lf ch n : Nat)
    (tree mask : Word) (nodes : Fin (htL l) → NodeC) (hp : StackValid p)
    (hlo : 0x1320 + 8 ≤ p.toNat) (hlf : lf < 4096) (hN : ch + n = htL l)
    (hpc : s.pc = (if n = 0 then 0x2068#64 else 0x1f50#64))
    (h : LoopRegs s p l lf ch tree mask)
    (hs : ∀ i : Fin (htL l), SlotAt s (seedSlot p i.val) (nodes i)) :
    SimRun signImage s (endpointsFrom l lf tree (htL l) n ch (by omega) (fun _ => last l) nodes)
      (stepBound l * n) (fun t ends c => Post s t p l lf ch n tree mask ends c) := by
  have hL := htL_le_23 l
  induction n generalizing ch s mask with
  | zero =>
    rw [endpointsFrom]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq (by simp) ?_
    rintro t ends c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa using hpc, ?_, fun i => Fin.elim0 i,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp, by simp⟩
    simpa [maskAfter, wotsOverflowMask, show ch = htL l by omega] using h
  | succ n ih =>
    let i : Fin (htL l) := ⟨ch, by omega⟩
    have hStep := step s p l lf ch tree mask (nodes i) hp hlo hlf (by omega) (by simpa using hpc) h (hs i)
    let rest (node : NodeC) : OracleComp HashSpec (Fin (n + 1) → NodeC) :=
      (fun (tail : Fin n → NodeC) => Fin.cons node tail) <$>
        endpointsFrom l lf tree (htL l) n (ch + 1) (by omega) (fun _ => last l) nodes
    have hRun := hStep.bind (ideal₂ := rest) (m₂ := stepBound l * n) (by
      intro u node c hu _
      apply SimRun.map
      refine ih u (ch + 1) (addEndpoint node ch mask) (by omega) ?_ hu.loop
        (fun j => seed_kept hp (by have := j.isLt; omega) hu.mem (by omega) (hs j))
      rw [hu.pc]
      by_cases hz : n = 0
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by omega)])
    rw [show endpointsFrom l lf tree (htL l) (n + 1) ch (by omega) (fun _ => last l) nodes =
      (VerifyHtIdeal.chain l lf ch tree 0 (nodes i) (last l) >>= rest) by
        simp only [endpointsFrom, Nat.sub_self, rest, i, map_eq_bind_pure_comp, Function.comp_def]]
    refine hRun.conseq (by rw [Nat.mul_succ]; omega) ?_
    rintro t ends c ⟨u, node, c₁, c₂, hu, _, ⟨tail, ht, rfl⟩, _, rfl⟩ _
    refine ⟨ht.pc, ?_, ?_, hu.regs.trans ht.regs (fun _ x => x) (fun _ x => x),
      extend_frame p ch n hu.mem ht.mem, ?_, ?_, ?_⟩
    · have hMask := mask_cons_wots (ch := ch) (n := n) (by omega) node tail mask
      have hLoop := ht.loop
      rw [hMask] at hLoop
      exact hLoop
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          endpoint_kept hp hlo (by omega) ht.mem hu.out
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht.out k
    · change c₁.cycles + c₂.cycles ≤ cycleBound l * (n + 1)
      rw [Nat.mul_succ]
      exact (Nat.add_le_add hu.time ht.time).trans_eq (Nat.add_comm _ _)
    · change c₁.blocks + c₂.blocks = last l * (n + 1)
      rw [hu.blocks, ht.blocks, Nat.mul_succ, Nat.add_comm]
    · change c₁.calls + c₂.calls = last l * (n + 1)
      rw [hu.calls, ht.calls, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop
