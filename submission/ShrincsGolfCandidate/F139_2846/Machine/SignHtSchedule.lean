import ShrincsGolfCandidate.F139_2846.Machine.SignHtTop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtSchedule

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

abbrev Layers := (l : Fin 4) → HtLayerSig l

def collect (a : HtLayerSig 0) (b : HtLayerSig 1) (c : HtLayerSig 2) (d : HtLayerSig 3) : Layers
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

/-- Run the layers in order with the shared remaining counter budget. -/
def schedule (seed : Node) (pos : Nat) (child : BitVec 256) (auth : SignHtTop.Auth) :
    OracleComp HashSpec (Option Layers) := do
  let some (a, r₀) ← SignHtPhase.layer seed pos 0 child 0 | return none
  let q₀ := a.ctr / step 0
  let some (b, r₁) ← SignHtPhase.layer seed pos 1 r₀ q₀ | return none
  let q₁ := q₀ + b.ctr / step 1
  let some (c, r₂) ← SignHtPhase.layer seed pos 2 r₁ q₁ | return none
  let q₂ := q₁ + c.ctr / step 2
  let some d ← SignHtTop.layer seed pos r₂ q₂ auth | return none
  return some (collect a b c d)

def spec (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) : Option Layers :=
  match signHtLayerF h seed pos 0 child 0 with
  | none => none
  | some (a, r₀) =>
    let q₀ := a.ctr / step 0
    match signHtLayerF h seed pos 1 r₀ q₀ with
    | none => none
    | some (b, r₁) =>
      let q₁ := q₀ + b.ctr / step 1
      match signHtLayerF h seed pos 2 r₁ q₁ with
      | none => none
      | some (c, r₂) =>
        let q₂ := q₁ + c.ctr / step 2
        (signHtLayerF h seed pos 3 r₂ q₂).map (fun d => collect a b c d.1)

section
attribute [local irreducible] SignHtPhase.layer SignHtTop.layer signHtLayerF

theorem eval_schedule (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) (auth : SignHtTop.Auth)
    (ha : auth = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3)) :
    evalWithAnswerFn h (schedule seed pos child auth) = spec h seed pos child := by
  simp only [schedule, spec, evalWithAnswerFn_bind, SignHtPhase.eval_layer]
  cases signHtLayerF h seed pos 0 child 0 with
  | none => rfl
  | some ar =>
    obtain ⟨a, r₀⟩ := ar
    simp only [evalWithAnswerFn_bind, SignHtPhase.eval_layer]
    cases signHtLayerF h seed pos 1 r₀ (a.ctr / step 0) with
    | none => rfl
    | some br =>
      obtain ⟨b, r₁⟩ := br
      simp only [evalWithAnswerFn_bind, SignHtPhase.eval_layer]
      cases signHtLayerF h seed pos 2 r₁ (a.ctr / step 0 + b.ctr / step 1) with
      | none => rfl
      | some cr =>
        obtain ⟨c, r₂⟩ := cr
        simp only [evalWithAnswerFn_bind, SignHtTop.eval_layer h seed pos _ _ auth ha]
        cases signHtLayerF h seed pos 3 r₂ (a.ctr / step 0 + b.ctr / step 1 + c.ctr / step 2) with
        | none => rfl
        | some dr => obtain ⟨d, r₃⟩ := dr; rfl

end

theorem schedule_bounded (seed : Node) (pos : Nat) (child : BitVec 256) (auth : SignHtTop.Auth) :
    AllQueriesBounded (schedule seed pos child auth) := by
  refine allQueriesBounded_bind (SignHtPhase.layer_bounded seed pos 0 child 0) ?_
  rintro (_ | ⟨a, r₀⟩)
  · trivial
  · refine allQueriesBounded_bind (SignHtPhase.layer_bounded seed pos 1 r₀ _) ?_
    rintro (_ | ⟨b, r₁⟩)
    · trivial
    · refine allQueriesBounded_bind (SignHtPhase.layer_bounded seed pos 2 r₁ _) ?_
      rintro (_ | ⟨c, r₂⟩)
      · trivial
      · refine allQueriesBounded_bind (SignHtTop.layer_bounded seed pos r₂ _ auth) ?_
        rintro (_ | _) <;> trivial

/-- The three tree sweeps and the selected top prefixes account for all
    non-search compressions in the hypertree signing phase. -/
def deterministicBlocks : Nat :=
  SignCosts.layerBlocks 0 + SignCosts.layerBlocks 1 + SignCosts.layerBlocks 2 + SignCosts.topPrefixBlocks

open SignHtPhase (counter trials)

def trialBill (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) : Nat :=
  trials h seed pos 0 child 0 +
    match counter h seed pos 0 child 0 with
    | none => 0
    | some c₀ =>
      let q₀ := c₀ / step 0
      let r₀ := xmssRoot256F h seed 0 (htTreeAddr pos 0)
      trials h seed pos 1 r₀ q₀ +
        match counter h seed pos 1 r₀ q₀ with
        | none => 0
        | some c₁ =>
          let q₁ := q₀ + c₁ / step 1
          let r₁ := xmssRoot256F h seed 1 (htTreeAddr pos 1)
          trials h seed pos 2 r₁ q₁ +
            match counter h seed pos 2 r₁ q₁ with
            | none => 0
            | some c₂ =>
              let q₂ := q₁ + c₂ / step 2
              let r₂ := xmssRoot256F h seed 2 (htTreeAddr pos 2)
              trials h seed pos 3 r₂ q₂

section
attribute [local irreducible] bgsRoot256F findWotsCtrF xmssRoot256F htTargetF

theorem trialBill_bgs (h : Hash) (seed : Node) (pos : Nat) :
    trialBill h seed pos (bgsRoot256F h seed (BitVec.ofNat 64 pos)) = signWotsCallsF h seed pos := by
  unfold trialBill trials counter signWotsCallsF
  rfl

end

section
attribute [local irreducible] SignHtPhase.layer SignHtTop.layer

private theorem eval_layer_counter (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4)
    (child : BitVec 256) (used : Nat) :
    evalWithAnswerFn h (SignHtPhase.layer seed pos l child used) =
      (counter h seed pos l child used).map
        (fun c => (signHtAtF h seed pos l child c, xmssRoot256F h seed l (htTreeAddr pos l))) :=
  SignHtPhase.eval_layer h seed pos l child used

theorem schedule_cost (h : Hash) (seed : Node) (pos : Nat) (child : BitVec 256) (auth : SignHtTop.Auth)
    (ha : auth = xmssAuthF h seed 3 (htTreeAddr pos 3) (htLeafIdx pos 3)) :
    qBlocks h (schedule seed pos child auth) ≤ deterministicBlocks + trialBill h seed pos child ∧
      trialBill h seed pos child ≤ Spec.hashCalls h (schedule seed pos child auth) := by
  have hc₀ := SignHtPhase.layer_cost h seed pos 0 child 0
  simp only [schedule, deterministicBlocks, trialBill, qBlocks_bind, Base.hashCalls_bind, eval_layer_counter]
  cases h₀ : counter h seed pos 0 child 0 with
  | none =>
    simp only [Option.map_none, qBlocks_pure, Base.hashCalls_pure, Nat.add_zero]
    omega
  | some c₀ =>
    let q₀ := c₀ / step 0
    let r₀ := xmssRoot256F h seed 0 (htTreeAddr pos 0)
    have hc₁ := SignHtPhase.layer_cost h seed pos 1 r₀ q₀
    dsimp only [r₀, q₀] at hc₁
    simp only [Option.map_some, signHtAtF, qBlocks_bind, Base.hashCalls_bind, eval_layer_counter]
    have h₁' : counter h seed pos 1 r₀ q₀ = counter h seed pos 1
        (xmssRoot256F h seed 0 (htTreeAddr pos 0)) (c₀ / step 0) := rfl
    rw [← h₁']
    cases h₁ : counter h seed pos 1 r₀ q₀ with
    | none =>
      simp only [Option.map_none, qBlocks_pure, Base.hashCalls_pure, Nat.add_zero]
      omega
    | some c₁ =>
      let q₁ := q₀ + c₁ / step 1
      let r₁ := xmssRoot256F h seed 1 (htTreeAddr pos 1)
      have hc₂ := SignHtPhase.layer_cost h seed pos 2 r₁ q₁
      dsimp only [r₁, q₁, q₀] at hc₂
      simp only [Option.map_some, signHtAtF, qBlocks_bind, Base.hashCalls_bind, eval_layer_counter]
      have h₂' : counter h seed pos 2 r₁ q₁ = counter h seed pos 2
          (xmssRoot256F h seed 1 (htTreeAddr pos 1)) (c₀ / step 0 + c₁ / step 1) := rfl
      rw [← h₂']
      cases h₂ : counter h seed pos 2 r₁ q₁ with
      | none =>
        simp only [Option.map_none, qBlocks_pure, Base.hashCalls_pure, Nat.add_zero]
        omega
      | some c₂ =>
        let q₂ := q₁ + c₂ / step 2
        let r₂ := xmssRoot256F h seed 2 (htTreeAddr pos 2)
        have hc₃ := SignHtTop.layer_cost h seed pos r₂ q₂ auth ha
        dsimp only [r₂, q₂, q₁, q₀] at hc₃
        simp only [Option.map_some, qBlocks_bind, Base.hashCalls_bind]
        cases evalWithAnswerFn h (SignHtTop.layer seed pos r₂ q₂ auth) <;>
          simp only [qBlocks_pure, Base.hashCalls_pure, Nat.add_zero] <;> omega

end

end ShrincsGolfCandidate.F139_2846.Machine.SignHtSchedule
