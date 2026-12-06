import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafChainArgs
import ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint
import ShrincsGolfCandidate.F139_2846.Machine.KeygenChain

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainSetup
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint

set_option maxRecDepth 8000

private abbrev clobbers : List Reg := [.x1, .x18] ++ KeygenChain.clobbers

private abbrev advanceClobbers : List Reg := [.x9, .x10, .x11, .x12, .x19, .x20, .x21, .x23]

abbrev chainClobbers : List Reg := advanceClobbers ++ clobbers

def frame (p : Word) (ch n : Nat) : List (Nat × Nat) :=
  KeygenChain.frame p ++ [(0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + n))]

private theorem regs_kept {s t : MachineState} {p : Word} {lf ch : Nat} {mask : Word}
    (h : LoopRegs s p lf ch mask) (hr : RegsPreserved clobbers s t) :
    LoopRegs t p lf ch mask :=
  ⟨(hr .x2 (by decide)).trans h.stack, (hr .x8 (by decide)).trans h.leaf,
    (hr .x9 (by decide)).trans h.bits, (hr .x19 (by decide)).trans h.seed,
    (hr .x20 (by decide)).trans h.offset, (hr .x21 (by decide)).trans h.counter,
    (hr .x22 (by decide)).trans h.base, (hr .x23 (by decide)).trans h.endpoint,
    (hr .x24 (by decide)).trans h.limit, (hr .x25 (by decide)).trans h.stride⟩

private theorem argument_frame {p : Word} {s t : MachineState}
    (h : MemEqOutside [(p.toNat, p.toNat + 24)] s t) :
    MemEqOutside (KeygenChain.frame p) s t := by
  refine h.mono (fun w hw r hr => ?_)
  rcases List.mem_singleton.mp hr with rfl
  have hb := hw (p.toNat - 8, p.toNat + 48) (by simp)
  simp only [Prod.fst, Prod.snd] at *
  omega

/-- Run one chain and append its endpoint and overflow bit to the pending
    WOTS compression input. -/
theorem step (s : MachineState) (p : Word) (lf ch : Nat) (mask : Word) (node : NodeC)
    (hp : StackValid p) (hv : SlotValid (seedAddress p ch)) (hc : ch < 20)
    (hpc : s.pc = 0x11ec#64) (h : LoopRegs s p lf ch mask)
    (hSeed : SlotAt s (seedAddress p ch) node) :
    SimRun keygenImage s (KeygenIdeal.chain lf ch 0 node 69) 2491 (fun t endpoint c =>
      t.pc = (if ch + 1 = 20 then 0x1280#64 else 0x11ec#64) ∧
      LoopRegs t p lf (ch + 1) ((chainSlot endpoint).2.2 <<< ch ||| mask) ∧
      EndpointAt t ch endpoint ∧ RegsPreserved chainClobbers s t ∧
      MemEqOutside (frame p ch 1) s t ∧ c = ⟨2491, 12013, 69, 69⟩) := by
  obtain ⟨u, huSteps, huPc, huRa, huOut, huIn, huSp, huHeader, huStart, huSlot, huReg, huMem⟩ :=
    KeygenLeafChainArgs.first s p (seedAddress p ch) node lf ch hp hv hc hpc h.stack
      h.seed hSeed h.offset h.base
  have huReg' : RegsPreserved clobbers s u := huReg.mono (fun _ x => reg_mem_of_subset (by decide) x)
  have hChain := KeygenChain.full u p lf ch node hp huPc huIn huOut huSp huHeader huStart huSlot
  have hAfter := hChain.then_steps_var (M := 35) (Q := fun t endpoint c =>
      t.pc = (if ch + 1 = 20 then 0x1280#64 else 0x11ec#64) ∧
      LoopRegs t p lf (ch + 1) ((chainSlot endpoint).2.2 <<< ch ||| mask) ∧
      EndpointAt t ch endpoint ∧ RegsPreserved chainClobbers s t ∧
      MemEqOutside (frame p ch 1) s t ∧ c = ⟨2478, 12000, 69, 69⟩) (by
    rintro v endpoint c ⟨hvPc, hvSlot, hvReg, hvMem, rfl⟩ _
    have hvPc' : v.pc = 0x1220#64 := by rw [hvPc, huRa]; rfl
    have hvReg' : RegsPreserved clobbers s v :=
      huReg'.trans hvReg (fun _ x => x)
        (fun _ x => reg_mem_of_subset (by decide) x)
    have hvLoop := regs_kept h hvReg'
    obtain ⟨w, hwSteps, hwPc, hwRa, hwOut, hwIn, hwSp, hwStart, hwSlot, hwReg, hwMem⟩ :=
      KeygenLeafChainArgs.second v p endpoint hp hvPc' hvLoop.stack hvSlot
    obtain ⟨z, hzSteps, hzPc, hzSlot, hzReg, hzMem⟩ :=
      KeygenChain.empty_steps w p endpoint hp hwPc hwIn hwOut hwStart hwSlot
    have hzPc' : z.pc = 0x1250#64 := by rw [hzPc, hwRa]; rfl
    have hzReg' : RegsPreserved clobbers s z := hvReg'.trans
      (hwReg.trans hzReg (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x))
      (fun _ x => x) (fun _ x => x)
    obtain ⟨t, htSteps, htPc, htLoop, htAt, htReg, htMem⟩ :=
      store z p lf ch mask endpoint hp hc hzPc' (regs_kept h hzReg') hzSlot
    refine ⟨35, 35, t, le_rfl, hwSteps.trans (hzSteps.trans htSteps),
      htPc, htLoop, htAt, hzReg'.trans htReg
        (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x), ?_, rfl⟩
    exact (((argument_frame huMem).trans hvMem).trans
      ((argument_frame hwMem).trans hzMem)).append htMem)
  refine (SimRun.steps_then huSteps hAfter).conseq le_rfl ?_
  rintro t endpoint c ⟨_, ⟨htPc, htLoop, htAt, htReg, htMem, rfl⟩, _, rfl⟩ _
  exact ⟨htPc, htLoop, htAt, htReg, htMem, rfl⟩

def SeedsAt (s : MachineState) (p : Word) (pairs : Fin 10 → BitVec 256) (ext : BitVec 256) : Prop :=
  ∀ c : Fin 20, SlotAt s (seedAddress p c.val)
    (seedNodeCFromPairExt (pairs ⟨c.val / 2 % 10, by omega⟩) ext c.val)

private theorem seedAddress_toNat (p : Word) (hp : StackValid p) (ch k : Nat)
    (hc : ch < 20) (hk : k < 3) :
    (seedAddress p ch + BitVec.ofNat 64 (8 * k)).toNat = p.toNat + 48 + 24 * ch + 8 * k := by
  have hh := hp.2.2
  unfold MEMORY_BYTES at hh
  simp only [seedAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_zero_offset (p : Word) : p + BitVec.ofNat 64 (8 * 0) = p :=
  BitVec.add_zero p

private theorem seedValid (p : Word) (hp : StackValid p) (ch : Nat) (hc : ch < 20)
    (hHigh : p.toNat + 528 ≤ MEMORY_BYTES) : SlotValid (seedAddress p ch) := by
  have h := seedAddress_toNat p hp ch 0 hc (by decide)
  rw [add_zero_offset] at h
  have ha := hp.2.1
  have hl := hp.1
  unfold SlotValid
  rw [h]
  omega

private theorem seeds_preserved {s t : MachineState} {p : Word} (hp : StackValid p)
    {ch : Nat} (hc : ch < 20) (hm : MemEqOutside (frame p ch 1) s t)
    {pairs : Fin 10 → BitVec 256} {ext : BitVec 256} (h : SeedsAt s p pairs ext) :
    SeedsAt t p pairs ext := by
  intro c
  obtain ⟨h0, h1, h2⟩ := h c
  have keep (k : Nat) (hk : k < 3) :
      t.getMem (seedAddress p c.val + BitVec.ofNat 64 (8 * k)) =
        s.getMem (seedAddress p c.val + BitVec.ofNat 64 (8 * k)) := by
    apply hm
    rw [seedAddress_toNat p hp c.val k c.isLt hk]
    intro r hr
    simp only [frame, KeygenChain.frame, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    have hl := hp.1
    rcases hr with rfl | rfl | rfl | rfl <;> simp <;> omega
  have h0' := keep 0 (by decide)
  rw [add_zero_offset] at h0'
  exact ⟨h0'.trans h0, (keep 1 (by decide)).trans h1, (keep 2 (by decide)).trans h2⟩

private theorem oldEndpoint {s t : MachineState} {p : Word} (hp : StackValid p)
    {ch n : Nat} (hCount : ch + 1 + n = 20) (hm : MemEqOutside (frame p (ch + 1) n) s t)
    {node : NodeC} (h : EndpointAt s ch node) : EndpointAt t ch node := by
  have keep (k : Nat) (hk : k < 2) :
      t.getMem (endpointAddress ch + BitVec.ofNat 64 (8 * k)) =
        s.getMem (endpointAddress ch + BitVec.ofNat 64 (8 * k)) := by
    have hAddr : (endpointAddress ch + BitVec.ofNat 64 (8 * k)).toNat = 0x11a8 + 16 * ch + 8 * k := by
      simp only [endpointAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    apply hm
    rw [hAddr]
    intro r hr
    have hl := hp.1
    simp only [frame, KeygenChain.frame, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp <;> omega
  have h0 := keep 0 (by decide)
  rw [add_zero_offset] at h0
  exact ⟨h0.trans h.1, (keep 1 (by decide)).trans h.2⟩

private theorem extendFrame {s t u : MachineState} {p : Word} (ch n : Nat)
    (h₁ : MemEqOutside (frame p ch 1) s t) (h₂ : MemEqOutside (frame p (ch + 1) n) t u) :
    MemEqOutside (frame p ch (n + 1)) s u := by
  apply (h₁.append h₂).mono
  intro w hw r hr
  have h := hw (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + (n + 1))) (by simp [frame])
  simp only [List.mem_append, frame] at hr
  rcases hr with (hr | hr) | (hr | hr)
  · exact hw _ (List.mem_append.mpr (.inl hr))
  · rcases List.mem_singleton.mp hr with rfl
    simp only [Prod.fst, Prod.snd] at *
    omega
  · exact hw _ (List.mem_append.mpr (.inl hr))
  · rcases List.mem_singleton.mp hr with rfl
    simp only [Prod.fst, Prod.snd] at *
    omega

private def addEndpoint (node : NodeC) (ch : Nat) (mask : Word) : Word :=
  (chainSlot node).2.2 <<< ch ||| mask

private def maskAfter (ch : Nat) (mask : Word) {n : Nat} (ends : Fin n → NodeC) : Word :=
  mask ||| (wotsOverflowMask ends <<< ch)

theorem maskAfter_zero {n : Nat} (ends : Fin n → NodeC) :
    maskAfter 0 0#64 ends = wotsOverflowMask ends := by
  simp [maskAfter]

private theorem shift_or (a b : Word) (n : Nat) :
    (a ||| b) <<< n = (a <<< n) ||| (b <<< n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < n
  · simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, hi, h]
  · simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, hi, h, show i - n < 64 by omega]

private theorem shift_shift (a : Word) (n m : Nat) :
    (a <<< n) <<< m = a <<< (n + m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < m
  · simp [BitVec.getLsbD_shiftLeft, hi, h, show i < n + m by omega]
  · by_cases h' : i < n + m
    · simp [BitVec.getLsbD_shiftLeft, hi, h, h', show i - m < n by omega]
    · simp [BitVec.getLsbD_shiftLeft, hi, h, h', show ¬ i - m < n by omega,
        show i - m < 64 by omega, show i - m - n = i - (n + m) by omega]

private theorem mask_cons {ch n : Nat} (hn : ch + n + 1 ≤ 20) (node : NodeC)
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
    have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 20 by omega)
    omega
  simp only [maskAfter, addEndpoint, hWord, shift_or, shift_shift]
  rw [Nat.add_comm 1 ch]
  ac_rfl

/-- Process the twenty seeds in order, preserving earlier endpoint words
    and recording their extra payload bits in the compression mask. -/
theorem loop (p : Word) (lf ch n : Nat) (s : MachineState) (mask : Word)
    (pairs : Fin 10 → BitVec 256) (ext : BitVec 256)
    (hp : StackValid p) (hHigh : p.toNat + 528 ≤ MEMORY_BYTES) (hCount : ch + n = 20)
    (hpc : s.pc = (if n = 0 then 0x1280#64 else 0x11ec#64))
    (h : LoopRegs s p lf ch mask) (hs : SeedsAt s p pairs ext) :
    SimRun keygenImage s (KeygenIdeal.endpoints lf pairs ext n ch) (2491 * n)
      (fun t ends c => t.pc = 0x1280#64 ∧ LoopRegs t p lf 20 (maskAfter ch mask ends) ∧
        (∀ i : Fin n, EndpointAt t (ch + i.val) (ends i)) ∧ RegsPreserved chainClobbers s t ∧
        MemEqOutside (frame p ch n) s t ∧ c = ⟨2491 * n, 12013 * n, 69 * n, 69 * n⟩) := by
  induction n generalizing s ch mask with
  | zero =>
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t ends c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa using hpc, ?_, fun i => Fin.elim0 i,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl⟩
    simpa [maskAfter, wotsOverflowMask, show ch = 20 by omega] using h
  | succ n ih =>
    let i : Fin 20 := ⟨ch, by omega⟩
    let seed := seedNodeCFromPairExt (pairs ⟨ch / 2 % 10, by omega⟩) ext ch
    have hstep := step s p lf ch mask seed hp (seedValid p hp ch (by omega) hHigh)
      (by omega) (by simpa using hpc) h (hs i)
    let rest (node : NodeC) : OracleComp HashSpec (Fin (n + 1) → NodeC) :=
      (fun (tail : Fin n → NodeC) => Fin.cons node tail) <$> KeygenIdeal.endpoints lf pairs ext n (ch + 1)
    have hRun := hstep.bind (ideal₂ := rest) (m₂ := 2491 * n) (by
      rintro u node c ⟨huPc, huLoop, _, _, huMem, _⟩ _
      apply SimRun.map
      refine ih (ch + 1) u (addEndpoint node ch mask) (by omega) ?_ huLoop
        (seeds_preserved hp (by omega) huMem hs)
      rw [huPc]
      by_cases h : n = 0 <;> simp [h] <;> omega)
    rw [show KeygenIdeal.endpoints lf pairs ext (n + 1) ch =
        (KeygenIdeal.chain lf ch 0 seed 69 >>= rest) by
      simp only [KeygenIdeal.endpoints, seed, rest, map_eq_bind_pure_comp, Function.comp_def]]
    refine hRun.conseq (by omega) ?_
    rintro t ends c ⟨u, node, c₁, c₂, ⟨_, _, huAt, huReg, huMem, rfl⟩, _,
      ⟨tail, ⟨htPc, htLoop, htAt, htReg, htMem, rfl⟩, rfl⟩, _, rfl⟩ _
    refine ⟨htPc, by rwa [mask_cons (by omega)] at htLoop, ?_,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), extendFrame ch n huMem htMem, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          oldEndpoint hp (by omega) htMem huAt
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htAt j
    · simp [ExecCost.add, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop
