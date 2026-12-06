import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFull
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (seedSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (LoopRegs last)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFull (stepClobbers writesSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop (Layout loopFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafEndpoint (EndpointAt endpointAddress)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

open private collect from ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes
open private slot_toNat keep_seed keep_digit keep_prefix step_frame subset from
  ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop
open private maskAfter addEndpoint from ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop
open private mask_cons_wots from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev sigRange (sig : Word) (ch n : Nat) : List (Nat × Nat) :=
  [(sig.toNat + 24 * ch, sig.toNat + 24 * (ch + n))]

abbrev frame (p sig : Word) (ch n : Nat) := SignWotsLeafLoop.frame p ch n ++ sigRange sig ch n

private theorem enlarge {s t : MachineState} {p sig : Word} {lo len ch n : Nat}
    (hm : MemEqOutside (frame p sig lo len) s t) (ha : ch ≤ lo) (hb : lo + len ≤ ch + n) :
    MemEqOutside (frame p sig ch n) s t := by
  apply hm.mono
  intro a hout r hr
  simp only [frame, SignWotsLeafLoop.frame, sigRange, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hout _ (by simp)
  · exact hout _ (by simp)
  · exact hout _ (by simp)
  · exact hout _ (by simp)
  · have hh := hout (0x11a8 + 16 * ch, 0x11a8 + 16 * (ch + n)) (by simp)
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega
  · have hh := hout (sig.toNat + 24 * ch, sig.toNat + 24 * (ch + n)) (by simp)
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega

private theorem coarse {s t : MachineState} {p sig : Word} {ch n : Nat} (hn : ch + n ≤ 23)
    (hm : MemEqOutside (frame p sig ch n) s t) :
    MemEqOutside (loopFrame p sig ch n) s t := by
  apply subset _ _ _ _ hm
  intro r hr
  simp only [frame, SignWotsLeafLoop.frame, sigRange, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl ⟨le_rfl, by simp⟩)
  · exact Or.inr (Or.inl ⟨by omega, le_rfl⟩)
  · exact Or.inl ⟨by simp; omega, by simp; omega⟩
  · exact Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)

private theorem step_frame_exact {s t : MachineState} {p digits sig : Word} {l : Fin 4} {ch : Nat}
    (h : Layout p digits sig l) (hc : ch < htL l)
    (hm : MemEqOutside (SignWotsLeafFull.frame p sig ch) s t) : MemEqOutside (frame p sig ch 1) s t := by
  have hn := slot_toNat h ch hc.le
  unfold SignWotsLeafFull.frame SignWotsLeafSigned.slotRange at hm
  simpa only [frame, sigRange, writesSlot, hn, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hm

private theorem keep_endpoint {s t : MachineState} {p sig : Word} {ch n : Nat} (node : NodeC)
    (h : EndpointAt s ch node) (hn : ch + n + 1 ≤ 23)
    (hlo : 0x1320 + 8 ≤ p.toNat) (hSig : 0x1320 ≤ sig.toNat)
    (hm : MemEqOutside (frame p sig (ch + 1) n) s t) : EndpointAt t ch node := by
  have keep (d : Nat) (hd : d ≤ 8) :
      t.getMem (endpointAddress ch + BitVec.ofNat 64 d) =
        s.getMem (endpointAddress ch + BitVec.ofNat 64 d) := by
    apply hm
    rw [endpointAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr
    simp only [frame, SignWotsLeafLoop.frame, sigRange, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
  have h0 := keep 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans h.1, (keep 8 (by decide)).trans h.2⟩

abbrev steps (l : Fin 4) := 126 + 35 * last l
abbrev cycles (l : Fin 4) := 135 + 173 * last l

structure Post (s t : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch n : Nat)
    (tree mask : Word) (nodes : Fin n → NodeC × NodeC) (c : ExecCost) : Prop where
  pc : t.pc = (if ch + n = htL l then 0x2068#64 else 0x1f50#64)
  loop : LoopRegs t p l lf (ch + n) tree (maskAfter ch mask (fun i => (nodes i).2)) digits
  sigBase : t.getMem (p + 24#64) = sig
  slots : ∀ i : Fin n, SlotAt t (writesSlot sig (ch + i.val)) (nodes i).1
  endpoints : ∀ i : Fin n, EndpointAt t (ch + i.val) (nodes i).2
  regs : RegsPreserved stepClobbers s t
  mem : MemEqOutside (frame p sig ch n) s t
  time : c.cycles ≤ cycles l * n
  blocks : c.blocks = last l * n
  calls : c.calls = last l * n

/-- Run all remaining chains of the selected leaf, retaining both the
    signature prefixes and the compression endpoints. -/
theorem loop (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf ch n : Nat)
    (tree mask : Word) (ds : Fin (htL l) → Nat) (seeds : Fin (htL l) → NodeC)
    (layout : Layout p digits sig l) (hlf : lf < 4096) (hn : ch + n ≤ htL l)
    (h : LoopRegs s p l lf ch tree mask digits) (hSigBase : s.getMem (p + 24#64) = sig)
    (hpc : s.pc = (if ch = htL l then 0x2068#64 else 0x1f50#64))
    (hSeeds : ∀ i : Fin (htL l), SlotAt s (seedSlot p i.val) (seeds i))
    (hDigits : ∀ i : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 i.val) = BitVec.ofNat 8 (ds i))
    (hd : ∀ i, ds i ≤ last l) :
    SimRun signImage s (collect l lf tree true ds seeds n ch hn) (steps l * n)
      (fun t nodes c => Post s t p digits sig l lf ch n tree mask nodes c) := by
  have hLen := htL_le_23 l
  induction n generalizing s ch mask with
  | zero =>
    simp only [collect, Nat.mul_zero]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t ns c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa only [Nat.add_zero] using hpc, ?_, hSigBase,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp,
      by simp [ExecCost.zero], by simp [ExecCost.zero]⟩
    simpa [Nat.add_zero, maskAfter, wotsOverflowMask] using h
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
    have hStep := SignWotsLeafFull.step s p digits sig l lf ch d tree mask (seeds i)
      layout.stack (by omega) hlf hc (by simpa only [if_neg hc.ne] using hpc) h (hSeeds i) hSigBase
      (by intro he; simp [he] at hdLo)
      (by apply accessValid_of_nat <;> rw [address_toNat _ _ (by omega)] <;> omega)
      (hDigits i) (hd i) hSig (by rw [hsNat]; omega) (by rw [hsNat]; omega)
    let tail (a : NodeC × NodeC) := Fin.cons (α := fun _ : Fin (n + 1) => NodeC × NodeC) a <$>
      collect l lf tree true ds seeds n (ch + 1) (by omega)
    have hRun := hStep.bind (ideal₂ := tail) (m₂ := steps l * n) (by
      intro u a c hu _
      have hMem := coarse (by omega : ch + 1 ≤ 23) (step_frame_exact layout hc hu.mem)
      apply SimRun.map
      exact ih u (ch + 1) (addEndpoint a.2 ch mask) (by omega) hu.loop hu.sigBase hu.pc
        (fun j => keep_seed layout j.isLt (by omega) hMem _ (hSeeds j))
        (fun j => (keep_digit layout j.isLt (by omega) hMem).trans (hDigits j)))
    have hIdeal : collect l lf tree true ds seeds (n + 1) ch hn =
        ((do
          let x ← VerifyHtIdeal.chain l lf ch tree 0 (seeds i) stop
          let y ← VerifyHtIdeal.chain l lf ch tree stop x d
          return (x, y)) >>= tail) := by
      simp only [collect, if_true, tail, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
      rfl
    rw [hIdeal]
    refine hRun.conseq (m₂ := steps l * (n + 1)) (by rw [Nat.mul_succ]; exact (Nat.add_comm _ _).le) ?_
    rintro t ns c ⟨u, a, c₁, c₂, hu, _, ⟨rest, ht, rfl⟩, _, rfl⟩ _
    have hCh : ch + (n + 1) = ch + 1 + n := by omega
    have hMask := mask_cons_wots (ch := ch) (n := n) (by omega) a.2 (fun i => (rest i).2) mask
    have hEnds : (fun i => ((Fin.cons (α := fun _ : Fin (n + 1) => NodeC × NodeC) a rest) i).2) =
        Fin.cons (α := fun _ : Fin (n + 1) => NodeC) a.2 (fun i => (rest i).2) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    refine ⟨by simpa only [hCh] using ht.pc, ?_, ht.sigBase, ?_, ?_,
      hu.regs.trans ht.regs (fun _ x => x) (fun _ x => x), ?_, ?_, ?_, ?_⟩
    · simpa only [hCh, hEnds, ← hMask] using ht.loop
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          keep_prefix (ch := ch) (n := n) layout (by omega) (coarse (by omega) ht.mem) a.1 hu.slot
      · simpa only [Fin.val_succ, Fin.cons_succ, show ch + (k.val + 1) = ch + 1 + k.val by omega] using ht.slots k
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [Fin.val_zero, Nat.add_zero, Fin.cons_zero] using
          keep_endpoint (ch := ch) a.2 hu.endpoint (by omega) (by omega) hsLo ht.mem
      · simpa only [Fin.val_succ, Fin.cons_succ, show ch + (k.val + 1) = ch + 1 + k.val by omega] using ht.endpoints k
    · exact (enlarge (step_frame_exact layout hc hu.mem) (ch := ch) (n := n + 1) le_rfl (by omega)).trans
        (enlarge ht.mem (by omega) (by omega))
    · change c₁.cycles + c₂.cycles ≤ cycles l * (n + 1)
      rw [Nat.mul_succ]
      exact (Nat.add_le_add hu.cycles ht.time).trans_eq (Nat.add_comm _ _)
    · change c₁.blocks + c₂.blocks = last l * (n + 1)
      rw [hu.blocks, ht.blocks, Nat.mul_succ, Nat.add_comm]
    · change c₁.calls + c₂.calls = last l * (n + 1)
      rw [hu.calls, ht.calls, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullLoop
