import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterLayer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits Simplex Spec Wire
open Rv Base Images AutoLayout SignGlue SignHtOuter
open SignStart (stack)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 18000
set_option maxHeartbeats 900000

attribute [local irreducible] SimRun SignHtOuter.layer SignHtPhase.layer SignHtTop.layer

abbrev OuterSubroutines := SignHtOuter.OuterSubroutines

private structure Returned (t : MachineState) (a : Accepted) (b : BgsSig)
    (res : Option SignHtSchedule.Layers) (c : ExecCost) (budget : Nat) : Prop where
  time : c.cycles ≤ budget
  sp : t.getReg .x2 = stack
  savedReturn : t.getMem 0xfff718#64 = 0x1008#64
  result : match res with
    | none => t.pc = 0x1564#64
    | some layers =>
      let sig := assemble a b layers
      t.pc = 0x1554#64 ∧ WireSlots.At t (sigParts sig) ∧ CtrInBounds sig ∧ RodataAt signImage t

private structure Fixed (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted) (b : BgsSig) : Prop where
  frame : MainFrame s sk msg
  bgs : BgsSlots s b

private abbrev tail (l : Fin 4) (f : HtLayerSig l → BitVec 256 → OracleComp HashSpec (Option SignHtSchedule.Layers)) :
    Option (HtLayerSig l × BitVec 256) → OracleComp HashSpec (Option SignHtSchedule.Layers)
  | none => pure none
  | some (sig, root) => f sig root

private theorem run_then (hSub : OuterSubroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (m cycles : Nat) (hUsed : used ≤ Kq) (h : Cursor s (skSeedOf sk) a l used child)
    (hs : Fixed s sk msg a b)
    (f : HtLayerSig l → BitVec 256 → OracleComp HashSpec (Option SignHtSchedule.Layers))
    (next : ∀ t sig root,
      Advanced t (skSeedOf sk) a l used sig root → used + sig.ctr / step l ≤ Kq →
      LayerChange l s t → Fixed t sk msg a b →
      SimRun signImage t (f sig root) m (fun u out d => Returned u a b out d cycles)) :
    SimRun signImage s (layer (skSeedOf sk) a l used child >>= tail l f) (layerBudget + m)
      (fun t out c => Returned t a b out c (3_300_000_000 + cycles)) := by
  refine (run_layer hSub s (skSeedOf sk) a l used child hUsed h).bind_accumulate (m₂ := m) ?_
  intro t r c hr _
  have mem := layer_outer hr.effects.mem
  have hsave := (mem _ (by decide)).trans hs.frame.savedReturn
  cases r with
  | none =>
    obtain ⟨hp, hl⟩ := hr.result
    refine (SimRun.of_steps_val (none : Option SignHtSchedule.Layers) (Steps.refl t)).conseq (Nat.zero_le _) ?_
    rintro u out d ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, hl.sp, hsave, hp⟩
    have := hr.time
    simp only [ExecCost.add]
    omega
  | some value =>
    obtain ⟨sig, root⟩ := value
    obtain ⟨ha, hu⟩ := hr.result
    obtain ⟨hf, _, hb, _⟩ := global_frame hs.frame h.live.cached hs.bgs h.live.pos ha.live.sp ha.live.answerPtr mem
    refine (next t sig root ha hu hr.effects ⟨hf, hb⟩).conseq le_rfl ?_
    intro u out d hd _
    refine ⟨?_, hd.sp, hd.savedReturn, hd.result⟩
    have := hr.time
    have := hd.time
    simp only [ExecCost.add]
    omega

private def last (seed : Node) (a : Accepted) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1)
    (a₂ : HtLayerSig 2) (root : BitVec 256) (q : Nat) :
    OracleComp HashSpec (Option SignHtSchedule.Layers) := do
  let some a₃ ← SignHtTop.layer seed (position a) root q (topAuth a) | return none
  return some (SignHtSchedule.collect a₀ a₁ a₂ a₃)

private def third (seed : Node) (a : Accepted) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1)
    (root : BitVec 256) (q : Nat) : OracleComp HashSpec (Option SignHtSchedule.Layers) :=
  SignHtPhase.layer seed (position a) 2 root q >>= tail 2 (fun a₂ r₂ =>
    last seed a a₀ a₁ a₂ r₂ (q + a₂.ctr / step 2))

private def second (seed : Node) (a : Accepted) (a₀ : HtLayerSig 0) (root : BitVec 256)
    (q : Nat) : OracleComp HashSpec (Option SignHtSchedule.Layers) :=
  SignHtPhase.layer seed (position a) 1 root q >>= tail 1 (fun a₁ r₁ =>
    third seed a a₀ a₁ r₁ (q + a₁.ctr / step 1))

private theorem schedule_eq (seed : Node) (a : Accepted) (child : BitVec 256) :
    ht seed a child = (SignHtPhase.layer seed (position a) 0 child 0 >>= tail 0 (fun a₀ r₀ =>
      second seed a a₀ r₀ (a₀.ctr / step 0))) := by
  dsimp only [ht, SignHtSchedule.schedule]
  apply congrArg (fun k : Option (HtLayerSig 0 × BitVec 256) → OracleComp HashSpec (Option SignHtSchedule.Layers) =>
    SignHtPhase.layer seed (position a) 0 child 0 >>= k)
  funext found
  cases found with
  | none => rfl
  | some p₀ =>
    obtain ⟨a₀, r₀⟩ := p₀
    simp only [tail, second]
    congr 1
    funext found
    cases found with
    | none => rfl
    | some p₁ =>
      obtain ⟨a₁, r₁⟩ := p₁
      simp only [tail, third]
      congr 1
      funext found
      cases found with
      | none => rfl
      | some p₂ =>
        obtain ⟨a₂, r₂⟩ := p₂
        rfl

private theorem last_eq (seed : Node) (a : Accepted) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1)
    (a₂ : HtLayerSig 2) (root : BitVec 256) (q : Nat) :
    last seed a a₀ a₁ a₂ root q = (layer seed a 3 q root >>= tail 3
      (fun a₃ _ => pure (some (SignHtSchedule.collect a₀ a₁ a₂ a₃)))) := by
  rw [layer_eq_top, bind_assoc]
  unfold last
  congr 1
  funext r
  cases r <;> simp only [pure_bind, Option.map_none, Option.map_some, tail]

private theorem run_last (hSub : OuterSubroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1) (a₂ : HtLayerSig 2)
    (root : BitVec 256)
    (h₀ : LayerAt s 0 a₀) (h₁ : LayerAt s 1 a₁) (h₂ : LayerAt s 2 a₂)
    (h : Cursor s (skSeedOf sk) a 3 (a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2) root)
    (hu : a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (last (skSeedOf sk) a a₀ a₁ a₂ root
      (a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2)) layerBudget
      (fun t r c => Returned t a b r c 3_300_000_000) := by
  rw [last_eq]
  refine run_then hSub s sk msg a b 3 _ root 0 0 hu h hf _ ?_
  intro t a₃ r₃ ht hq htChange htF
  let all := SignHtSchedule.collect a₀ a₁ a₂ a₃
  have hLayers (l : Fin 4) : LayerAt t l (all l) := by
    fin_cases l
    · exact h₀.of_change htChange (by decide)
    · exact h₁.of_change htChange (by decide)
    · exact h₂.of_change htChange (by decide)
    · exact ht.slots
  have hCtr : CtrInBounds (assemble a b all) := hq
  refine (SimRun.of_steps_val (some all) (Steps.refl t)).conseq le_rfl ?_
  rintro t' res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨le_rfl, ht.live.sp, htF.frame.savedReturn, ht.pc,
    slots _ a b all ht.live.cached htF.bgs hLayers, hCtr, ht.live.rodata⟩

private theorem run_third (hSub : OuterSubroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1) (root : BitVec 256)
    (h₀ : LayerAt s 0 a₀) (h₁ : LayerAt s 1 a₁)
    (h : Cursor s (skSeedOf sk) a 2 (a₀.ctr / step 0 + a₁.ctr / step 1) root)
    (hu : a₀.ctr / step 0 + a₁.ctr / step 1 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (third (skSeedOf sk) a a₀ a₁ root (a₀.ctr / step 0 + a₁.ctr / step 1))
      (layerBudget + layerBudget) (fun t r c => Returned t a b r c 6_600_000_000) := by
  let q := a₀.ctr / step 0 + a₁.ctr / step 1
  let f := fun (x : HtLayerSig 2) (r : BitVec 256) =>
    last (skSeedOf sk) a a₀ a₁ x r (q + x.ctr / step 2)
  change SimRun signImage s (SignHtPhase.layer (skSeedOf sk) (position a) 2 root q >>= tail 2 f) _ _
  rw [← layer_eq_lower _ a 2 q root (by decide)]
  refine run_then hSub s sk msg a b 2 q root layerBudget 3_300_000_000 hu h hf f ?_
  intro t a₂ r₂ ht hq hc htF
  exact run_last hSub t sk msg a b a₀ a₁ a₂ r₂ (h₀.of_change hc (by decide))
    (h₁.of_change hc (by decide)) ht.slots (ht.cursor (by decide)) hq htF

private theorem run_second (hSub : OuterSubroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (root : BitVec 256) (h₀ : LayerAt s 0 a₀)
    (h : Cursor s (skSeedOf sk) a 1 (a₀.ctr / step 0) root)
    (hu : a₀.ctr / step 0 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (second (skSeedOf sk) a a₀ root (a₀.ctr / step 0))
      (layerBudget + (layerBudget + layerBudget)) (fun t r c => Returned t a b r c 9_900_000_000) := by
  let q := a₀.ctr / step 0
  let f := fun (x : HtLayerSig 1) (r : BitVec 256) =>
    third (skSeedOf sk) a a₀ x r (q + x.ctr / step 1)
  change SimRun signImage s (SignHtPhase.layer (skSeedOf sk) (position a) 1 root q >>= tail 1 f) _ _
  rw [← layer_eq_lower _ a 1 q root (by decide)]
  refine run_then hSub s sk msg a b 1 q root (layerBudget + layerBudget) 6_600_000_000 hu h hf f ?_
  intro t a₁ r₁ ht hq hc htF
  exact run_third hSub t sk msg a b a₀ a₁ r₁ (h₀.of_change hc (by decide))
    ht.slots (ht.cursor (by decide)) hq htF

private theorem schedule_run (hSub : OuterSubroutines) (s : MachineState)
    (sk : SecretKey) (msg : Message) (a : Accepted) (b : BgsSig) (child : BitVec 256)
    (hs : Fixed s sk msg a b) (h : Cursor s (skSeedOf sk) a 0 0 child) :
    SimRun signImage s (ht (skSeedOf sk) a child) (4 * layerBudget)
      (fun t out d => Returned t a b out d 13_200_000_000) := by
  let f := fun (x : HtLayerSig 0) (r : BitVec 256) =>
    second (skSeedOf sk) a x r (x.ctr / step 0)
  rw [schedule_eq, ← layer_eq_lower _ a 0 0 child (by decide)]
  refine run_then hSub s sk msg a b 0 0 child (layerBudget + (layerBudget + layerBudget)) 9_900_000_000
    (by decide) h hs f ?_
  intro t a₀ r₀ ht hq _ htF
  have htC : Cursor t (skSeedOf sk) a 1 (a₀.ctr / step 0) r₀ := by
    simpa only [Nat.zero_add, show nextLayer (0 : Fin 4) = 1 by decide] using ht.cursor (by decide)
  exact run_second hSub t sk msg a b a₀ r₀ ht.slots htC (by simpa only [Nat.zero_add] using hq) htF

private theorem prepare (hSub : OuterSubroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig × BitVec 256) (h : HtEntry s sk msg a b) :
    ∃ k c t, k ≤ 100_023 ∧ c ≤ 100_023 ∧ Steps signImage s k c t ∧ Fixed t sk msg a b.1 ∧
      Cursor t (skSeedOf sk) a 0 0 b.2 := by
  obtain ⟨k, c, u, hk, hc, hsu, hup, huF, huReg, huMem⟩ := hSub.prepare_factorials s h.pc
  have hp : u.pc = 0x1290#64 := hup.trans (by rw [h.link]; rfl)
  have hsp := (huReg _ (by decide)).trans h.frame.sp
  obtain ⟨hst, htHead, htSp, htUsed, htLo, htHi, htReg, htMem⟩ := start u hp hsp
  let t := initBlock.res.toState u
  have huFrame : MainFrame u sk msg := ⟨hsp, (huReg _ (by decide)).trans h.frame.answerPointer,
    h.frame.inputs.of_frame huMem (by decide) (by decide) (by decide),
    (huMem _ (by decide)).trans h.frame.savedReturn⟩
  have huCache : CachedAt u a := by
    apply cache_of_words h.cached <;> intro p hlo hhi <;> apply huMem <;>
      intro r hr <;> simp only [factorialRange, List.mem_singleton] at hr <;> subst r <;> omega
  have huBgs : BgsSlots u b.1 := by
    apply bgs_of_mem h.signature <;> intro p hlo hhi <;> apply huMem <;>
      intro r hr <;> simp only [factorialRange, List.mem_singleton] at hr <;> subst r <;> omega
  have huPos := (huMem _ (by decide : ∀ r ∈ factorialRange, digest.toNat < r.1 ∨ r.2 ≤ digest.toNat)).trans h.pos
  have htFrame := widen htMem (by decide : Covers [(0xfff5e0, 0xfff630)] outerRanges)
  obtain ⟨hf, hCached, htB, hPos⟩ := global_frame huFrame huCache huBgs huPos htSp
    ((htReg _ (by decide)).trans huFrame.answerPointer) htFrame
  have hSeed : SeedAt t (skSeedOf sk) := ⟨hf.inputs.secret 0, hf.inputs.secret 1⟩
  have hCh : ChildAt s b.2 := ⟨h.child₀, h.child₁, h.child₂, h.child₃⟩
  have hChild := (hCh.of_regs huReg (by decide) (by decide) (by decide) (by decide)).of_regs htReg
    (by decide) (by decide) (by decide) (by decide)
  have hlo := (huReg _ (by decide)).trans h.authLow
  have hhi := (huReg _ (by decide)).trans h.authHigh
  refine ⟨k + 23, c + 23, t, by omega, by omega, hsu.trans hst, ⟨hf, htB⟩,
    ⟨htHead, ⟨htSp, hf.answerPointer, htHead.query, hPos, hSeed, hf.inputs.rodata,
      factorials_of_frame huF htFrame, hCached, htUsed, htHead.quotient, htLo.trans hlo, htHi.trans hhi⟩,
      hChild, (htReg _ (by decide)).trans hlo, (htReg _ (by decide)).trans hhi⟩⟩

/-- Refine all four caller iterations, including digest exhaustion and the
    success handoff to the signature packer. -/
theorem ht_run_spec (hSub : OuterSubroutines) : SignGlue.HtRunSpec := by
  intro s sk msg a b hs
  obtain ⟨k, c, t, hk, hc, hst, htF, htC⟩ := prepare hSub s sk msg a b hs
  refine (SimRun.steps_then hst (schedule_run hSub t sk msg a b.1 b.2 htF htC)).conseq
    (by unfold layerBudget; omega) ?_
  rintro u r cost ⟨d, hd, _, rfl⟩ _
  exact ⟨by have := hd.time; simp only [ExecCost.add]; omega, hd.sp, hd.savedReturn, hd.result⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterMain
