import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterFinishLayer

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def completion (seed : Node) (a : Accepted) (l : Fin 4) (node : NodeM)
    (j : Nat) (dig child : BitVec 256) : OracleComp HashSpec (HtLayerSig l × BitVec 256) :=
  if hl : l = 3 then
    by
      subst l
      exact SignHtTop.complete seed (position a) (topAuth a) j dig >>= fun sig => pure (sig, child)
  else SignHtLower.complete seed (position a) l node j dig

def afterTrial (seed : Node) (a : Accepted) (l : Fin 4) (node : NodeM)
    (child : BitVec 256) : Option (Nat × BitVec 256) → OracleComp HashSpec (Option (HtLayerSig l × BitVec 256))
  | none => pure none
  | some (j, dig) => completion seed a l node j dig child >>= fun res => pure (some res)

def layer (seed : Node) (a : Accepted) (l : Fin 4) (used : Nat)
    (child : BitVec 256) : OracleComp HashSpec (Option (HtLayerSig l × BitVec 256)) := do
  let node ← siblingNode seed a l
  let r ← digestSearch a l used child node
  afterTrial seed a l node child r

theorem layer_eq_lower (seed : Node) (a : Accepted) (l : Fin 4) (used : Nat)
    (child : BitVec 256) (hl : l ≠ 3) :
    layer seed a l used child = SignHtPhase.layer seed (position a) l child used := by
  simp only [layer, siblingNode, if_neg hl, SignHtPhase.layer]
  congr 1
  funext node
  change _ >>= _ = _ >>= _
  congr 1
  funext r
  cases r with
  | none => rfl
  | some hit =>
    obtain ⟨j, dig⟩ := hit
    simp only [afterTrial, completion, dif_neg hl]

theorem layer_eq_top (seed : Node) (a : Accepted) (used : Nat) (child : BitVec 256) :
    layer seed a 3 used child =
      (SignHtTop.layer seed (position a) child used (topAuth a) >>= fun opt =>
        pure (opt.map (fun x => (x, child)))) := by
  change (pure (topNode a) >>= fun node =>
      digestSearch a 3 used child node >>= afterTrial seed a 3 node child) = _
  rw [pure_bind, SignHtTop.layer, bind_assoc]
  change (digestSearch a 3 used child (topNode a) >>= _) =
    (digestSearch a 3 used child (topNode a) >>= _)
  congr 1
  funext r
  cases r with
  | none => simp [afterTrial]
  | some hit =>
    obtain ⟨j, dig⟩ := hit
    simp only [afterTrial, completion, dif_pos rfl, dif_pos True.intro, if_true, bind_assoc, pure_bind, Option.map_some]

structure LayerDone (s t : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (r : Option (HtLayerSig l × BitVec 256)) (c : ExecCost) (budget : Nat := 3_300_000_000) : Prop where
  effects : LayerChange l s t
  time : c.cycles ≤ budget
  result : match r with
    | none => t.pc = 0x1564#64 ∧ Persistent t seed a used
    | some (sig, root) => Advanced t seed a l used sig root ∧ used + sig.ctr / step l ≤ Kq

abbrev layerBudget : Nat := 2_250_000_000

private theorem completion_run (hSub : OuterSubroutines) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (node : NodeM) (j : Nat) (dig child : BitVec 256)
    (hn : l = 3 → node = topNode a) (hj : j < 2 ^ 64)
    (h : Unranked s seed a l used node j dig) (hc : ChildAt s child) :
    SimRun signImage s (completion seed a l node j dig child) 2_000_000_050
      (CompletePost s · seed a l used j · ·) := by
  by_cases hl : l = 3
  · subst l
    have hh := hn rfl
    subst node
    exact complete_top hSub s seed a used j dig child hj h hc
  · simpa only [completion, dif_neg hl] using complete_lower hSub s seed a l used node j dig hl hj h

private theorem after_trial_run (hSub : OuterSubroutines) (s t : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (node : NodeM) (child : BitVec 256)
    (r : Option (Nat × BitVec 256)) (d : ExecCost) (hu : used ≤ Kq)
    (hNode : l = 3 → node = topNode a) (h : TrialPost s t seed a l used node child r d) :
    SimRun signImage t (afterTrial seed a l node child r) 2_020_000_000
      (fun v res c => LayerDone s v seed a l used res (d.add c) 3_230_000_000) := by
  have hm := widen h.mem (by fin_cases l <;> decide : Covers (trialFrame l) (layerRanges l))
  have hcounts := counters_of_frame h.mem (by fin_cases l <;> decide)
  cases r with
  | none =>
    refine (SimRun.of_steps_val (none : Option (HtLayerSig l × BitVec 256)) (Steps.refl t)).conseq
      (Nat.zero_le _) ?_
    rintro u out c ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hm, fun i _ => hcounts i⟩, by simp only [ExecCost.add]; have := h.time; omega, h.hit, h.live⟩
  | some found =>
    obtain ⟨j, dig⟩ := found
    have hd := h.hit
    obtain ⟨k, cyc, u, hk, hcy, htu, huU, huChange, huChild⟩ :=
      unrank hSub t seed a l used node j dig hd h.live child h.rolled
    have hlim : digestLimit l used ≤ 7_067_620 := limit_bound l used
    have hj := hd.bound
    have hr := completion_run hSub u seed a l used node j dig child hNode (by omega) huU huChild
    change SimRun signImage t
      (completion seed a l node j dig child >>= (pure ∘ some)) _ _
    rw [← map_eq_bind_pure_comp]
    refine (SimRun.steps_then htu (hr.map some)).conseq (by omega) ?_
    rintro v out c ⟨dc, ⟨res, hc, rfl⟩, _, rfl⟩ _
    refine ⟨⟨(hm.trans huChange.mem).trans hc.mem.mem, ?_⟩, ?_, hc.state, ?_⟩
    · intro i hi
      exact (hc.mem.counter i hi).trans ((huChange.counter i hi).trans (hcounts i))
    · have h₁ := h.time
      have h₂ := hc.time
      simp only [ExecCost.add]
      omega
    · rw [hc.counter]
      exact used_bound _ _ _ hu hj

theorem run_layer (hSub : OuterSubroutines) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (hu : used ≤ Kq) (h : Cursor s seed a l used child) :
    SimRun signImage s (layer seed a l used child) layerBudget (LayerDone s · seed a l used · ·) := by
  unfold layer
  have hr := sibling_run hSub s seed a l used child h
  refine (hr.bind_accumulate (m₂ := trialBudget + 2_020_000_000)
    (P := fun t r c => LayerDone s t seed a l used r c) ?_).conseq (by decide) (fun _ _ _ hh _ => hh)
  rintro t node c ⟨hnode, hm, ht⟩ _
  have hs := search_from t seed a l used node child hu hnode
  refine hs.bind_accumulate (m₂ := 2_020_000_000)
    (P := fun w res d => LayerDone s w seed a l used res (c.add d)) ?_
  intro v r d htrial _
  refine (after_trial_run hSub t v seed a l used node child r d hu hnode.topNode_eq htrial).conseq le_rfl ?_
  intro w res e hout _
  refine ⟨⟨(widen hm (by fin_cases l <;> decide)).trans hout.effects.mem, ?_⟩, ?_, hout.result⟩
  · intro i hi
    exact (hout.effects.counter i hi).trans (counters_of_frame hm (by decide) i)
  · have hh := hout.time
    simp only [ExecCost.add] at *
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
