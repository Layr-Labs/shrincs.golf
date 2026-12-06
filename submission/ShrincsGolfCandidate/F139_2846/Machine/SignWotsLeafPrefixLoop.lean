import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (seedSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (last)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private collect from ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

structure Layout (p digits sig : Word) (l : Fin 4) : Prop where
  stack : StackValid p
  lower : 0x1320 + 48 ≤ p.toNat
  sigLo : 0x1320 ≤ sig.toNat
  sigAligned : sig.toNat % 8 = 0
  sigHi : sig.toNat + 24 * htL l ≤ p.toNat - 48
  digitsLo : p.toNat + 736 ≤ digits.toNat
  digitsHi : digits.toNat + htL l ≤ MEMORY_BYTES

abbrev loopFrame (p sig : Word) (ch n : Nat) :=
  [(0x1000, 0x1320), (p.toNat - 8, p.toNat + 80), (sig.toNat + 24 * ch, sig.toNat + 24 * (ch + n))]

abbrev count (l : Fin 4) (ds : Fin (htL l) → Nat) (ch n : Nat) (hn : ch + n ≤ htL l) :=
  ∑ i : Fin n, (last l - ds ⟨ch + i.val, by have := i.isLt; omega⟩)

private theorem slot_toNat {p digits sig : Word} {l : Fin 4} (h : Layout p digits sig l)
    (j : Nat) (hj : j ≤ htL l) : (writesSlot sig j).toNat = sig.toNat + 24 * j := by
  have hh := h.stack.2.2
  have hs := h.sigHi
  exact address_toNat sig _ (by omega)

private theorem subset {s t : MachineState} {rs : List (Nat × Nat)}
    (p sig : Word) (ch n : Nat) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1320) ∨
      (p.toNat - 8 ≤ r.1 ∧ r.2 ≤ p.toNat + 80) ∨
      (sig.toNat + 24 * ch ≤ r.1 ∧ r.2 ≤ sig.toNat + 24 * (ch + n))) :
    MemEqOutside (loopFrame p sig ch n) s t := by
  apply hm.mono
  intro a ha r hir
  rcases hr r hir with h | h | h
  · have hh := ha (0x1000, 0x1320) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (p.toNat - 8, p.toNat + 80) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (sig.toNat + 24 * ch, sig.toNat + 24 * (ch + n)) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega

private theorem step_frame {s t : MachineState} {p digits sig : Word} {l : Fin 4}
    {ch : Nat} (h : Layout p digits sig l) (hc : ch < htL l)
    (hm : MemEqOutside (frame p sig ch) s t) : MemEqOutside (loopFrame p sig ch 1) s t := by
  have hn := slot_toNat h ch hc.le
  have hL := htL_le_23 l
  apply subset _ _ _ _ hm
  intro r hr
  simp only [frame, SignWotsLeafLoop.frame, SignWotsLeafSigned.slotRange, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl ⟨le_rfl, by simp⟩)
  · exact Or.inr (Or.inl ⟨by omega, le_rfl⟩)
  · exact Or.inl ⟨by simp; omega, by simp; omega⟩
  · exact Or.inr (Or.inr (by simp only [Prod.fst, Prod.snd, hn]; omega))

private theorem frame_window {s t : MachineState} (p sig : Word) {ch n shift len : Nat}
    (hl : ch ≤ shift) (hh : shift + len ≤ ch + n) (hm : MemEqOutside (loopFrame p sig shift len) s t) :
    MemEqOutside (loopFrame p sig ch n) s t := by
  apply subset _ _ _ _ hm
  intro r hr
  simp only [loopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl ⟨le_rfl, le_rfl⟩
  · exact Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)
  · exact Or.inr (Or.inr (by simp only [Prod.fst, Prod.snd]; omega))

private theorem keep_seed {s t : MachineState} {p digits sig : Word} {l : Fin 4} {ch n j : Nat}
    (h : Layout p digits sig l) (hj : j < htL l) (hn : ch + n ≤ htL l)
    (hm : MemEqOutside (loopFrame p sig ch n) s t) (node : NodeC) (hs : SlotAt s (seedSlot p j) node) :
    SlotAt t (seedSlot p j) node := by
  apply slotAt_of_mem _ hs
  intro k
  have hp := h.stack.2.2
  have hlo := h.lower
  have hsig := h.sigHi
  have hlen := htL_le_23 l
  have hk := k.isLt
  apply hm
  rw [BitVec.add_assoc, bv_ofNat_add, address_toNat p _ (by omega)]
  intro r hr
  simp only [loopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

private theorem keep_digit {s t : MachineState} {p digits sig : Word} {l : Fin 4} {ch n j : Nat}
    (h : Layout p digits sig l) (hj : j < htL l) (hn : ch + n ≤ htL l)
    (hm : MemEqOutside (loopFrame p sig ch n) s t) :
    t.getByte (digits + BitVec.ofNat 64 j) = s.getByte (digits + BitVec.ofNat 64 j) := by
  have hd := h.digitsHi
  have hlo := h.digitsLo
  have hsig := h.sigHi
  have hp := h.lower
  unfold MachineState.getByte
  rw [hm (alignToDword (digits + BitVec.ofNat 64 j)) ?_]
  rw [alignToDword_toNat, address_toNat digits j (by omega)]
  intro r hr
  simp only [loopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

private theorem keep_prefix {s t : MachineState} {p digits sig : Word} {l : Fin 4} {ch n : Nat}
    (h : Layout p digits sig l) (hn : ch + 1 + n ≤ htL l)
    (hm : MemEqOutside (loopFrame p sig (ch + 1) n) s t) (node : NodeC)
    (hs : SlotAt s (writesSlot sig ch) node) : SlotAt t (writesSlot sig ch) node := by
  apply slotAt_of_mem _ hs
  intro j
  have hj := j.isLt
  have hh := h.stack.2.2
  have hS := h.sigHi
  have hL := h.sigLo
  have hAddr := slot_toNat h ch (by omega)
  apply hm
  rw [address_toNat _ _ (by rw [hAddr]; omega), hAddr]
  intro r hr
  simp only [loopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · right; simp only [Prod.snd]; omega
  · left; simp only [Prod.fst]; omega
  · left; simp only [Prod.fst]; omega

structure Post (s t : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch n : Nat)
    (tree : Word) (nodes : Fin n → NodeC × NodeC) (bill : Nat) (c : ExecCost) : Prop where
  pc : t.pc = (if ch + n = htL l then 0x2068#64 else 0x1f50#64)
  loop : LoopRegs t p digits sig l lf (ch + n) tree
  slots : ∀ i : Fin n, SlotAt t (writesSlot sig (ch + i.val)) (nodes i).1
  regs : RegsPreserved stepClobbers s t
  mem : MemEqOutside (loopFrame p sig ch n) s t
  cycles : c.cycles ≤ 72 * n + 173 * bill
  blocks : c.blocks = bill
  calls : c.calls = bill

/-- Run all remaining prefix-only chains in digit order, writing their
    exact outputs to the corresponding WOTS signature slots. -/
theorem loop (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch n : Nat)
    (tree : Word) (ds : Fin (htL l) → Nat) (seeds : Fin (htL l) → NodeC)
    (layout : Layout p digits sig l) (hlf : lf < 4096) (hn : ch + n ≤ htL l)
    (h : LoopRegs s p digits sig l lf ch tree)
    (hpc : s.pc = (if ch = htL l then 0x2068#64 else 0x1f50#64))
    (hSeeds : ∀ i : Fin (htL l), SlotAt s (seedSlot p i.val) (seeds i))
    (hDigits : ∀ i : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 i.val) = BitVec.ofNat 8 (ds i))
    (hd : ∀ i, ds i ≤ last l) :
    SimRun signImage s (collect l lf tree false ds seeds n ch hn) ((66 + 35 * last l) * n)
      (fun t nodes c => Post s t p digits sig l lf ch n tree nodes (count l ds ch n hn) c) := by
  induction n generalizing ch s with
  | zero =>
    simp only [collect, Nat.mul_zero]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t ns c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa only [Nat.add_zero] using hpc, by simpa only [Nat.add_zero] using h,
      fun i => Fin.elim0 i, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [count],
      by simp [ExecCost.zero, count], by simp [ExecCost.zero, count]⟩
  | succ n ih =>
    have hc : ch < htL l := by omega
    let i : Fin (htL l) := ⟨ch, hc⟩
    let d := ds i
    let stop := last l - d
    have hsNat := slot_toNat layout ch hc.le
    have hsHi := layout.sigHi
    have hsLo := layout.sigLo
    have hsAl := layout.sigAligned
    have hdHi := layout.digitsHi
    have hdLo := layout.digitsLo
    have hpHi := layout.stack.2.2
    have hpLo := layout.lower
    have hSig : SlotValid (writesSlot sig ch) := by
      unfold SlotValid
      rw [hsNat]
      omega
    have hStep := step s p digits sig l lf ch d tree (seeds i) layout.stack (by omega) hlf hc
      (by simpa only [if_neg hc.ne] using hpc) h (hSeeds i)
      (by intro he; simp [he] at hdLo)
      (by apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega)
      (hDigits i) (hd i) hSig (Or.inl (by rw [hsNat]; omega))
    let tail (x : NodeC) := Fin.cons (α := fun _ : Fin (n + 1) => NodeC × NodeC) (x, x) <$>
      collect l lf tree false ds seeds n (ch + 1) (by omega)
    have hBound : 66 + 35 * stop + ((66 + 35 * last l) * n) ≤ (66 + 35 * last l) * (n + 1) := by
      rw [Nat.mul_succ]
      have hStop : stop ≤ last l := Nat.sub_le ..
      omega
    have hRun := hStep.bind (ideal₂ := tail) (m₂ := (66 + 35 * last l) * n) (by
      intro u x c hu _
      have hMem := step_frame layout hc hu.mem
      apply SimRun.map
      exact ih u (ch + 1) (by omega) hu.loop hu.pc
        (fun j => keep_seed layout j.isLt (by omega) hMem _ (hSeeds j))
        (fun j => (keep_digit layout j.isLt (by omega) hMem).trans (hDigits j)))
    have hIdeal : collect l lf tree false ds seeds (n + 1) ch hn =
        (VerifyHtIdeal.chain l lf ch tree 0 (seeds i) stop >>= tail) := by
      simp only [collect, Bool.false_eq_true, if_false, VerifyHtIdeal.chain, pure_bind, tail,
        map_eq_bind_pure_comp, Function.comp_def]
      rfl
    rw [hIdeal]
    refine hRun.conseq hBound ?_
    rintro t ns c ⟨u, x, c₁, c₂, hu, _, ⟨rest, ht, rfl⟩, _, rfl⟩ _
    have hCh : ch + (n + 1) = ch + 1 + n := by omega
    have hCount : count l ds ch (n + 1) hn = stop + count l ds (ch + 1) n (by omega) := by
      simp only [count, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, i, d, stop]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun x : Fin (htL l) => last l - ds x)
      apply Fin.ext
      change ch + (j.val + 1) = ch + 1 + j.val
      omega
    refine ⟨by simpa only [hCh] using ht.pc, by simpa only [hCh] using ht.loop, ?_,
      hu.regs.trans ht.regs (fun _ x => x) (fun _ x => x),
      (frame_window _ _ (by omega) (by omega) (step_frame layout hc hu.mem)).trans
        (frame_window p sig (ch := ch) (n := n + 1) (by omega) (by omega) ht.mem), ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using keep_prefix (ch := ch) (n := n) layout (by omega) ht.mem x hu.slot
      · simp only [Fin.val_succ, Fin.cons_succ, show ch + (k.val + 1) = ch + 1 + k.val by omega]
        exact ht.slots k
    · change c₁.cycles + c₂.cycles ≤ 72 * (n + 1) + 173 * count l ds ch (n + 1) hn
      rw [hCount]
      have huC := hu.cycles
      have htC := ht.cycles
      change c₁.cycles ≤ 72 + 173 * stop at huC
      omega
    · change c₁.blocks + c₂.blocks = count l ds ch (n + 1) hn
      rw [hCount, hu.blocks, ht.blocks]
    · change c₁.calls + c₂.calls = count l ds ch (n + 1) hn
      rw [hCount, hu.calls, ht.calls]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop
