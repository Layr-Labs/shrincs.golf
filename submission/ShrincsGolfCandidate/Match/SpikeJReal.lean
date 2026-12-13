import ShrincsGolfCandidate.Match.SpikeJLazy
import ShrincsGolfCandidate.Match.RedPkJProj
import ShrincsGolfCandidate.Match.RedPkFPrice

/-!
# Step-J spike, part 3: the real calls at node frames (`SpikeJReal.lean`)

The non-digest part of the projection's player, on the REAL definitions: a forger program asks hash points in the
footprint `D`; each call is answered by the projection's `callT w raw (extend D ∅ t)` on the table `t` (drawn as
`tableDraw D` in `det_law`), which records the real check `(sd, sw, q, t q)`. `playE` flags, at each call, the
output half of the newly recorded check (node frames: `HitNode`, the `T` half of `queryBad`; `bad_node` splits
`Check.bad` into `EarlyNode ∨ HitNode`). `playL` is the same player with lazily drawn answers, memo from the real
check list.

* `playE_eq`: the real eager player is `eager t (playL …)`, step for step (in law).
* `playL_fresh`: `playL` never asks a point twice (the memo is the real `record`).
* `real_node_survival`: over `t ← tableDraw D`, `E[1[output hit] ] + (1 − h)^n ≤ 1` for `mM ≤ h`, i.e. the real
  output hits at node calls are hazards of size `mM` in the joint space (Lemma S with `g* = 0`).
-/

namespace ShrincsGolfCandidate.SpikeJ.Real

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkJ (callT)
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler)
open ShrincsGolfCandidate.SpikeJ
open scoped ENNReal

/-- Hash-only forger programs whose calls stay in the footprint `D`. -/
inductive Prog (D : Finset Query) : Type where
  | ret : Prog D
  | ask (q : D) (k : BitVec 256 → Prog D) : Prog D

section
open Classical

variable (w : Plant) (raw : CtrTab) (D : Finset Query)

/-- The output half of a check (node frames; the other kinds get their own `T` half in J1). -/
def outT (ch : Check) : Prop := frame ch.2.2.1 = none ∧ ∃ c, nodeFrame ch.2.2.1 = some c ∧ HitNode c ch.2.2.2 w

theorem bad_node (tgt : Words) {ch : Check} {c : NodeCall} (hf : frame ch.2.2.1 = none) (hn : nodeFrame ch.2.2.1 = some c) :
    ch.bad tgt w ↔ EarlyNode ch.1 ch.2.1 c w ∨ HitNode c ch.2.2.2 w := by
  unfold Check.bad queryBad; rw [hf, hn]

theorem outT_iff {ch : Check} {c : NodeCall} (hf : frame ch.2.2.1 = none) (hn : nodeFrame ch.2.2.1 = some c) :
    outT w ch ↔ HitNode c ch.2.2.2 w :=
  ⟨fun ⟨_, c', h1, h2⟩ => by rw [hn] at h1; cases h1; exact h2, fun h => ⟨hf, c, hn, h⟩⟩

/-- A fresh answer hits the output half with chance at most `mM`, whatever the secrets and the past. -/
theorem outT_le (sd : List GoodDigest) (sw : Words) (q : Query) : Pr[fun y => outT w (sd, sw, q, y) | ($ᵗ BitVec 256)] ≤ mM := by
  rcases hf : frame q with _ | a
  · rcases hn : nodeFrame q with _ | c
    · rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨_, c, h1, _⟩ := h; simp only at h1; rw [hn] at h1; cases h1]; exact bot_le
    · refine (probEvent_mono fun y _ h => ?_).trans (PkF.hit_le c w)
      exact (outT_iff w (ch := (sd, sw, q, y)) hf hn).1 h
  · rw [probEvent_eq_zero_iff.2 fun y _ h => by obtain ⟨h1, _⟩ := h; simp only at h1; rw [hf] at h1; cases h1]; exact bot_le

/-- The flag of a step: a new check was recorded, and its output half holds. -/
noncomputable def newOut (st st' : DetSt) : Bool :=
  match st'.checks with
  | ch :: _ => decide (st.checks.length < st'.checks.length ∧ outT w ch)
  | [] => false

theorem newOut_self (st : DetSt) : newOut w st st = false := by
  unfold newOut; split <;> simp

/-- The answer that the check list remembers for `q`. -/
noncomputable def memo (st : DetSt) (q : Query) : Option (BitVec 256) :=
  (st.checks.find? fun ch => decide (ch.2.2.1 = q)).map fun ch => ch.2.2.2

/-- **The projection's player on hash programs** (eager table `t`), flagging the real output events. -/
noncomputable def playE (t : D → BitVec 256) : Prog D → DetSt → SAdv
  | .ret, _ => .done
  | .ask q k, st =>
    if hMsgFrameM q.1 = none then
      .node (pure (callT w raw (extend D ∅ t) st q.1).1) (fun _ => newOut w st (callT w raw (extend D ∅ t) st q.1).2) 0
        fun y => playE t (k y) (callT w raw (extend D ∅ t) st q.1).2
    else .done

/-- **The same player with lazy answers**; repeated points are answered from the real check list. -/
noncomputable def playL : Prog D → DetSt → LAdv D
  | .ret, _ => .done
  | .ask q k, st =>
    if hMsgFrameM q.1 = none then
      match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q.1 with
      | some a => .node (pure a) (fun _ => false) 0 fun y => playL (k y) st
      | none => match memo st q.1 with
        | some y0 => .node (pure y0) (fun _ => false) 0 fun y => playL (k y) st
        | none => .call q (fun y => decide (outT w (st.sd, st.sw (wordsOf w.sr raw), q.1, y))) 0
            fun y => playL (k y) (st.record (wordsOf w.sr raw) q.1 y)
    else .done

/-- Every check holds the table's answer at a point of `D`. -/
def Memo (t : D → BitVec 256) (st : DetSt) : Prop := ∀ ch ∈ st.checks, ∃ h : ch.2.2.1 ∈ D, t ⟨_, h⟩ = ch.2.2.2

theorem extend_in (t : D → BitVec 256) (q : D) : extend D ∅ t q.1 = t q := by
  simp [extend, q.2]

theorem memo_none {st : DetSt} {q : Query} (h : memo st q = none) : ¬ ∃ ch ∈ st.checks, ch.2.2.1 = q := by
  rintro ⟨ch, hc, e⟩
  unfold memo at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h ch hc (by simp [e])

theorem memo_some {st : DetSt} {q : Query} {y : BitVec 256} (h : memo st q = some y) : ∃ ch ∈ st.checks, ch.2.2.1 = q ∧ ch.2.2.2 = y := by
  unfold memo at h
  obtain ⟨ch, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨ch, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩

/-- **The real eager player is the eager form of the lazy one.** -/
theorem playE_eq (t : D → BitVec 256) : ∀ (p : Prog D) (st : DetSt), Memo D t st → ∀ (n : ℕ) (F : Bool × ℝ≥0∞ → ℝ≥0∞),
    expectedValue (play (playE w raw D t p st) n) F = expectedValue (play (eager t (playL w raw D p st)) n) F := by
  intro p
  induction p with
  | ret => intro st _ n F; rfl
  | ask q k ih =>
    intro st hM n F
    by_cases hd : hMsgFrameM q.1 = none
    swap
    · simp only [playE, playL, hd, if_false, eager]
    cases n with
    | zero =>
      simp only [playE, playL, hd, if_true]
      rw [ev_play_stop _ 0 (.inr rfl), ev_play_stop _ 0 (.inr rfl)]
    | succ n =>
      simp only [playE, playL, hd, if_true]
      rcases ho : openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q.1 with _ | a
      · have eC : callT w raw (extend D ∅ t) st q.1 = (t q, st.record (wordsOf w.sr raw) q.1 (t q)) := by
          unfold callT; rw [ho]; simp only [extend_in]
        rw [eC]
        rcases hm : memo st q.1 with _ | y0
        · -- fresh point: the new check is recorded, the flag is its output half
          have hn := memo_none hm
          have eR : st.record (wordsOf w.sr raw) q.1 (t q) = { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q.1, t q) :: st.checks } := by
            unfold DetSt.record; rw [hd]; simp only [if_neg hn]
          simp only [eager, ev_play_node, expectedValue_pure]
          have hflag : newOut w st (st.record (wordsOf w.sr raw) q.1 (t q)) = decide (outT w (st.sd, st.sw (wordsOf w.sr raw), q.1, t q)) := by
            rw [eR]; unfold newOut; simp
          rw [hflag]
          refine ih (t q) _ (fun ch hc => ?_) n _
          rw [eR] at hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨q.2, rfl⟩
          · exact hM ch hc
        · -- repeated point: the check list answers, nothing is recorded
          obtain ⟨ch, hc, e1, e2⟩ := memo_some hm
          have ht : t q = y0 := by
            obtain ⟨h, e⟩ := hM ch hc
            have eq : (⟨ch.2.2.1, h⟩ : D) = q := Subtype.ext e1
            rw [← e2, ← e, eq]
          have eR : st.record (wordsOf w.sr raw) q.1 (t q) = st := by
            unfold DetSt.record; rw [hd]; exact if_pos ⟨ch, hc, e1⟩
          simp only [eager, ev_play_node, expectedValue_pure]
          rw [eR, newOut_self, ht]
          exact ih y0 st hM n _
      · -- open point: the signatures answer, nothing is recorded
        have eC : callT w raw (extend D ∅ t) st q.1 = (a, st) := by unfold callT; rw [ho]
        rw [eC]
        simp only [eager, ev_play_node, expectedValue_pure, newOut_self]
        exact ih a st hM n _

/-- Points with a check. -/
def Asked (st : DetSt) (S : Finset D) : Prop := ∀ x ∈ S, ∃ ch ∈ st.checks, ch.2.2.1 = x.1

/-- **No point is asked twice.** -/
theorem playL_fresh : ∀ (p : Prog D) (st : DetSt) (S : Finset D), Asked D st S → Fresh S (playL w raw D p st) := by
  intro p
  induction p with
  | ret => intros; trivial
  | ask q k ih =>
    intro st S hS
    by_cases hd : hMsgFrameM q.1 = none
    swap
    · simp only [playL, hd, if_false]; trivial
    simp only [playL, hd, if_true]
    rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q.1 with _ | a
    · rcases hm : memo st q.1 with _ | y0
      · refine ⟨fun hq => memo_none hm (hS q hq), fun y => ih y _ _ fun x hx => ?_⟩
        have hn := memo_none hm
        have eR : st.record (wordsOf w.sr raw) q.1 y = { st with checks := (st.sd, st.sw (wordsOf w.sr raw), q.1, y) :: st.checks } := by
          unfold DetSt.record; rw [hd]; simp only [if_neg hn]
        rw [eR]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · obtain ⟨ch, hc, e⟩ := hS x hx; exact ⟨ch, List.mem_cons_of_mem _ hc, e⟩
      · exact fun y => ih y st S hS
    · exact fun y => ih y st S hS

/-- The step conditions of Lemma S hold on the lazy player: every fresh call is a hazard of size `mM`. -/
theorem playL_good (gs h : ℝ≥0∞) (hmh : mM ≤ gs + h) : ∀ (p : Prog D) (st : DetSt), Good gs h (lazy (playL w raw D p st)) := by
  intro p
  induction p with
  | ret => intros; trivial
  | ask q k ih =>
    intro st
    by_cases hd : hMsgFrameM q.1 = none
    swap
    · simp only [playL, hd, if_false, lazy]; trivial
    simp only [playL, hd, if_true]
    have h0 : ∀ {β : Type} (b : β), Pr[fun _ : β => (false : Bool) = true | (pure b : ProbComp β)] ≤ 0 := fun b => by simp
    rcases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q.1 with _ | a
    · rcases memo st q.1 with _ | y0
      · refine ⟨bot_le, ⟨mM, ?_, by rw [zero_add]; exact hmh⟩, fun y => ih y _⟩
        refine le_trans (le_of_eq ?_) (outT_le w st.sd (st.sw (wordsOf w.sr raw)) q.1)
        congr 1; funext y; simp
      · exact ⟨bot_le, ⟨0, h0 y0, by simp⟩, fun y => ih y st⟩
    · exact ⟨bot_le, ⟨0, h0 a, by simp⟩, fun y => ih y st⟩

/-- **Go/no-go statement.** On the projection's table law `tableDraw D`, the real output hits at node calls of any
hash program (made through the real `callT`/`record`, read on the real `Check`) obey Lemma S with `g* = 0`:
`Pr[some output hit within n calls] + (1 − h)^n ≤ 1` for every `h ≥ mM`, i.e. they are hazards in one space. -/
theorem real_node_survival (h : ℝ≥0∞) (hh : h ≠ ⊤) (hmh : mM ≤ h) (p : Prog D) (n : ℕ) :
    expectedValue (tableDraw D) (fun t => expectedValue (play (playE w raw D t p ⟨[], [], []⟩) n) J) + (1 - h) ^ n ≤ 1 := by
  have hE : ∀ t : D → BitVec 256, expectedValue (play (playE w raw D t p ⟨[], [], []⟩) n) J =
      expectedValue (play (eager t (playL w raw D p ⟨[], [], []⟩)) n) J :=
    fun t => playE_eq w raw D t p _ (fun ch hc => by cases hc) n J
  simp only [hE]
  have := @eager_lemmaS D _ _ (tableSampler D) 0 h (by simp) hh (playL w raw D p ⟨[], [], []⟩)
    (playL_fresh w raw D p _ ∅ fun x hx => by cases hx) (playL_good w raw D 0 h (by rw [zero_add]; exact hmh) p _) n
  rw [zero_mul, zero_add] at this
  exact this

end

end ShrincsGolfCandidate.SpikeJ.Real
