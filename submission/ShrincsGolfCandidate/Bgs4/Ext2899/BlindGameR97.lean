import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97

/-!
# EXT-3 · Blind game with the variable `2^40 + K` coverage tape (`BlindGameR97.lean`)

The blind game is `run` of `DetachedGameR97.lean` started from **pre-sampled** streams
`base0 ← sampleList dist L` (fresh signs) and `early0 ← sampleList dist N` (early hits).

1. `run_stream_law` — **the coupling.** Pre-sampled streams are invisible: the law of the core of a
   run with iid streams equals the law with empty streams (every digest drawn fresh), i.e. the
   detached game. This replaces Wave C's `blind_interact_ge_detached` for the `H_msg` part; no
   `rLo` bad event and no tape-length assumption is needed (an exhausted stream draws fresh).
2. `run_phi_le` — **per-tape max-form potential.** With `C = base0 ++ early0` fixed, the potential
   `phi C = [otherBad] + #{tag3 answers covered by C}` grows by at most `max(c, Ycov C)` per query:
   an `H_msg` query costs `Ycov C` (its fresh answer is independent of the pre-sampled `C`), an
   `other` query costs `c`, and signing and early hits cost nothing (the coverage set is the fixed
   cap set, so there is no "damage" to earlier answers when an early digest enters it).
3. `Inv` / `run_inv` / `detBad_imp` — every signed digest is a base-stream entry or the early-stream
   entry of a signed message; so without overflow (`K ≤ N`) a detached bad event is a tag3 answer
   covered by `C`, an `other` hit, or an unsigned early-hit digest `early0[k]` covered by the rest of
   `C` (`Xk`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase (evalSPMF_bind_const_of_probFailure_zero evalSPMF_bind_left)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Stream substitution (the coupling) -/

private theorem swap3 {α β γ δ : Type} (A : ProbComp α) (B : ProbComp β) (X : ProbComp γ)
    (f : α → β → γ → ProbComp δ) :
    𝒮[A >>= fun a => B >>= fun b => X >>= fun x => f a b x] =
      𝒮[X >>= fun x => A >>= fun a => B >>= fun b => f a b x] := by
  rw [evalSPMF_bind_congr' A (fun a => evalSPMF_bind_bind_swap B X (f a))]
  exact evalSPMF_bind_bind_swap A X _

private theorem const2 {α β δ : Type} (A : ProbComp α) (B : ProbComp β) (Y : ProbComp δ) :
    𝒮[A >>= fun _ => B >>= fun _ => Y] = 𝒮[Y] := by
  rw [evalSPMF_bind_congr' A (fun _ => evalSPMF_bind_const_of_probFailure_zero B (by simp) Y)]
  exact evalSPMF_bind_const_of_probFailure_zero A (by simp) Y

/-- Popping a pre-sampled iid stream is a fresh draw followed by a shorter iid stream; for an empty
    stream (`n = 0`) `popOr` itself draws fresh. -/
theorem sampleList_pop_law (dist : ProbComp D) {β : Type} (n : Nat) (h : D × List D → ProbComp β) :
    𝒮[sampleList dist n >>= fun l => popOr dist l >>= h] =
      𝒮[dist >>= fun g => sampleList dist (n - 1) >>= fun l => h (g, l)] := by
  cases n with
  | zero => simp [sampleList, popOr]
  | succ n => simp [sampleList, popOr]

/-- **Stream-substitution coupling.** Running from pre-sampled iid streams of any lengths `nb`, `ne`
    has the same core law as running with empty streams (all digests fresh). -/
theorem run_stream_law (P : Prm G D) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (c : Core G Msg D) (nb ne : Nat),
      𝒮[sampleList P.dist nb >>= fun bR => sampleList P.dist ne >>= fun eR =>
          run P adv rem srem ⟨c, bR, eR⟩ >>= fun s => pure s.core] =
      𝒮[run P adv rem srem ⟨c, [], []⟩ >>= fun s => pure s.core] := by
  intro adv
  induction adv with
  | done =>
    intro rem srem c nb ne
    simp only [run, pure_bind]
    exact const2 _ _ _
  | hq r m k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      simp only [run, hqStep, bind_assoc]
      rw [swap3]
      apply evalSPMF_bind_congr'; intro pre
      cases pre with
      | fin a c1 =>
        simp only [pure_bind]
        exact ih a rem srem c1 nb ne
      | early x c1 =>
        simp only [bind_assoc, pure_bind]
        rw [evalSPMF_bind_congr' _ (fun bR => sampleList_pop_law P.dist ne
          (fun p => run P (k (some p.1)) rem srem ⟨earlyUpd m x p.1 c1, bR, p.2⟩ >>= fun s => pure s.core))]
        rw [evalSPMF_bind_bind_swap]
        simp only [popOr, bind_assoc, pure_bind]
        apply evalSPMF_bind_congr'; intro g
        exact ih (some g) rem srem (earlyUpd m x g c1) nb (ne - 1)
  | sign m k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      cases srem with
      | zero => simp only [run, pure_bind]; exact const2 _ _ _
      | succ srem =>
        simp only [run, signStep, bind_assoc]
        rw [swap3]
        apply evalSPMF_bind_congr'; intro pre
        cases pre with
        | fin a c1 =>
          simp only [pure_bind]
          exact ih a rem srem c1 nb ne
        | fresh x c1 =>
          simp only [bind_assoc, pure_bind]
          rw [evalSPMF_bind_congr' _ (fun a => evalSPMF_bind_bind_swap (sampleList P.dist ne)
            (popOr P.dist a) (fun eR p =>
              run P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun s => pure s.core))]
          rw [sampleList_pop_law P.dist nb
            (fun p => sampleList P.dist ne >>= fun eR =>
              run P (k (some (x, p.1))) rem srem ⟨freshUpd m x p.1 c1, p.2, eR⟩ >>= fun s => pure s.core)]
          simp only [popOr, bind_assoc, pure_bind]
          apply evalSPMF_bind_congr'; intro g
          exact ih (some (x, g)) rem srem (freshUpd m x g c1) (nb - 1) ne
  | other k ih =>
    intro rem srem c nb ne
    cases rem with
    | zero => simp only [run, pure_bind]; exact const2 _ _ _
    | succ rem =>
      simp only [run, otherStep, bind_assoc, pure_bind]
      rw [swap3]
      apply evalSPMF_bind_congr'; intro b
      exact ih rem srem _ nb ne

/-- Corollary: the detached game is the blind game read through its core. -/
theorem detGame_eq_blind (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) :
    𝒮[detGame P adv Q L] =
      𝒮[sampleList P.dist L >>= fun b => sampleList P.dist N >>= fun e =>
          run P adv Q L (initSt b e) >>= fun s => pure s.core] :=
  (run_stream_law P adv Q L emptyCore L N).symm

/-! ### 2. Per-tape max-form potential -/

/-- `0/1` indicator in `ℝ≥0∞`. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := by classical exact if p then 1 else 0

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  classical
  unfold ind; split_ifs <;> simp

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by
  classical
  unfold ind; rw [if_pos h]

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by
  classical
  unfold ind; rw [if_neg h]

/-- Potential for a fixed cap set `C`: `[otherBad] + #{tag3 answers covered by C}`. -/
noncomputable def phi (covered : List D → D → Prop) (C : List D) (c : Core G Msg D) : ℝ≥0∞ :=
  ind (c.otherBad = true) + (c.tag3.map fun e => ind (covered C e.2.2)).sum

/-- Coverage density of one fresh `H_msg` answer against `C`: `Pr[accepted ∧ digest covered]`. -/
noncomputable def Ycov (P : Prm G D) (covered : List D → D → Prop) (C : List D) : ℝ≥0∞ :=
  expectedValue P.acc (fun b => if b then expectedValue P.dist (fun g => ind (covered C g)) else 0)

/-- The core carried by a stream-free `H_msg` pre-result. -/
def HqPre.core : HqPre G Msg D → Core G Msg D
  | .fin _ c => c
  | .early _ c => c

theorem phi_earlyUpd (covered : List D → D → Prop) (C : List D) (m : Msg) (x : G) (g : D)
    (c : Core G Msg D) : phi covered C (earlyUpd m x g c) = phi covered C c := rfl

theorem phi_freshUpd (covered : List D → D → Prop) (C : List D) (m : Msg) (x : G) (g : D)
    (c : Core G Msg D) : phi covered C (freshUpd m x g c) = phi covered C c := rfl

theorem phi_touch (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (c : Core G Msg D) : ∀ c1 ∈ support (touch P m c), phi covered C c1 = phi covered C c := by
  intro c1 hc1
  obtain ⟨_, _, h3, _, h5, _⟩ := touch_support P m c c1 hc1
  unfold phi; rw [h3, h5]

theorem phi_cons_tag3 (covered : List D → D → Prop) (C : List D) (c : Core G Msg D)
    (cache' : G × Msg → Option (Option D)) (e : G × Msg × D) :
    phi covered C { c with cache := cache', tag3 := e :: c.tag3 } =
      phi covered C c + ind (covered C e.2.2) := by
  simp only [phi, List.map_cons, List.sum_cons]
  ring

theorem hqFresh_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (c : Core G Msg D) :
    expectedValue (hqLookup.hqFresh P r m c) (fun pre => phi covered C pre.core) ≤
      phi covered C c + Ycov P covered C := by
  unfold hqLookup.hqFresh
  cases hc : c.cache (r, m) with
  | some a =>
    simp only [expectedValue_pure, HqPre.core]
    exact le_self_add
  | none =>
    simp only [expectedValue_bind]
    unfold Ycov
    calc expectedValue P.acc (fun b => expectedValue
            (if b then P.dist >>= fun g =>
              pure (HqPre.fin (some g) { c with cache := Function.update c.cache (r, m) (some (some g)),
                                                tag3 := (r, m, g) :: c.tag3 })
             else pure (HqPre.fin none { c with cache := Function.update c.cache (r, m) (some none) }))
            (fun pre => phi covered C pre.core))
        ≤ expectedValue P.acc (fun b => phi covered C c +
            (if b then expectedValue P.dist (fun g => ind (covered C g)) else 0)) := by
          apply expectedValue_mono; intro b
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, expectedValue_pure, HqPre.core, add_zero]; rfl
          | true =>
            simp only [↓reduceIte, expectedValue_bind, expectedValue_pure, HqPre.core, phi_cons_tag3]
            rw [expectedValue_add]
            exact add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
      _ = expectedValue P.acc (fun _ => phi covered C c) +
            expectedValue P.acc (fun b => if b then expectedValue P.dist (fun g => ind (covered C g)) else 0) :=
          expectedValue_add _ _ _
      _ ≤ _ := add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl

theorem hqLookup_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (c : Core G Msg D) :
    expectedValue (hqLookup P r m c) (fun pre => phi covered C pre.core) ≤
      phi covered C c + Ycov P covered C := by
  have hp : phi covered C c ≤ phi covered C c + Ycov P covered C := le_self_add
  unfold hqLookup
  cases hm : c.mst m with
  | untouched => exact hqFresh_phi_le covered C P r m c
  | noHon => exact hqFresh_phi_le covered C P r m c
  | hidden x =>
    simp only []
    split_ifs
    · simp only [expectedValue_pure, HqPre.core]; exact hp
    · exact hqFresh_phi_le covered C P r m c
  | earlyHit x g k =>
    simp only []
    split_ifs
    · simp only [expectedValue_pure, HqPre.core]; exact hp
    · exact hqFresh_phi_le covered C P r m c
  | signedFresh x g =>
    simp only []
    split_ifs
    · simp only [expectedValue_pure, HqPre.core]; exact hp
    · exact hqFresh_phi_le covered C P r m c
  | signedEarly x g k =>
    simp only []
    split_ifs
    · simp only [expectedValue_pure, HqPre.core]; exact hp
    · exact hqFresh_phi_le covered C P r m c

/-- An `H_msg` query raises the potential by at most `Ycov C` in expectation. -/
theorem hqStep_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (r : G) (m : Msg)
    (s : St G Msg D) :
    expectedValue (hqStep P r m s) (fun p => phi covered C p.2.core) ≤
      phi covered C s.core + Ycov P covered C := by
  unfold hqStep hqPre
  rw [expectedValue_bind, expectedValue_bind]
  have hfin : ∀ pre : HqPre G Msg D,
      expectedValue (match pre with
        | .fin a c => pure (a, (⟨c, s.bRest, s.eRest⟩ : St G Msg D))
        | .early x c => popOr P.dist s.eRest >>= fun p =>
            pure (some p.1, (⟨earlyUpd m x p.1 c, s.bRest, p.2⟩ : St G Msg D)))
        (fun p => phi covered C p.2.core) ≤ phi covered C pre.core := by
    intro pre
    cases pre with
    | fin a c => simp [HqPre.core]
    | early x c =>
      simp only [expectedValue_bind, expectedValue_pure, phi_earlyUpd, HqPre.core]
      exact expectedValue_le_of_le _ fun _ => le_rfl
  calc expectedValue (touch P m s.core) (fun c1 => expectedValue (hqLookup P r m c1) (fun pre =>
          expectedValue (match pre with
            | .fin a c => pure (a, (⟨c, s.bRest, s.eRest⟩ : St G Msg D))
            | .early x c => popOr P.dist s.eRest >>= fun p =>
                pure (some p.1, (⟨earlyUpd m x p.1 c, s.bRest, p.2⟩ : St G Msg D)))
            (fun p => phi covered C p.2.core)))
      ≤ expectedValue (touch P m s.core) (fun c1 => phi covered C c1 + Ycov P covered C) := by
        apply expectedValue_mono; intro c1
        exact (expectedValue_mono _ hfin).trans (hqLookup_phi_le covered C P r m c1)
    _ ≤ phi covered C s.core + Ycov P covered C := by
        apply expectedValue_le_of_support
        intro c1 hc1
        rw [phi_touch covered C P m s.core c1 hc1]

/-- The core carried by a stream-free signing pre-result. -/
def SgPre.core : SgPre G Msg D → Core G Msg D
  | .fin _ c => c
  | .fresh _ c => c

theorem phi_signLookup (covered : List D → D → Prop) (C : List D) (m : Msg) (c : Core G Msg D) :
    phi covered C (signLookup m c).core = phi covered C c := by
  unfold signLookup
  cases c.mst m <;> rfl

/-- Signing never raises the potential. -/
theorem signStep_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (m : Msg)
    (s : St G Msg D) :
    expectedValue (signStep P m s) (fun p => phi covered C p.2.core) ≤ phi covered C s.core := by
  unfold signStep sgPre
  rw [expectedValue_bind, expectedValue_bind]
  apply expectedValue_le_of_support
  intro c1 hc1
  simp only [expectedValue_pure]
  cases hpre : signLookup m c1 with
  | fin a c2 =>
    simp only [expectedValue_pure]
    have := phi_signLookup covered C m c1
    rw [hpre] at this
    simp only [SgPre.core] at this
    rw [this, phi_touch covered C P m s.core c1 hc1]
  | fresh x c2 =>
    simp only [expectedValue_bind, expectedValue_pure, phi_freshUpd]
    have := phi_signLookup covered C m c1
    rw [hpre] at this
    simp only [SgPre.core] at this
    apply expectedValue_le_of_le
    intro _
    rw [this, phi_touch covered C P m s.core c1 hc1]

/-- An `other` query raises the potential by at most `Pr[oth]`. -/
theorem otherStep_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc) (s : St G Msg D) :
    expectedValue (otherStep P s) (fun s' => phi covered C s'.core) ≤ phi covered C s.core + cc := by
  unfold otherStep
  rw [expectedValue_bind]
  have hpt : ∀ b : Bool, expectedValue (pure (⟨{ s.core with otherBad := s.core.otherBad || b },
      s.bRest, s.eRest⟩ : St G Msg D) : ProbComp (St G Msg D)) (fun s' => phi covered C s'.core) ≤
      phi covered C s.core + ind (b = true) := by
    intro b
    simp only [expectedValue_pure, phi]
    cases hb : s.core.otherBad <;> cases b <;>
      simp [ind_of, ind_of_not, add_comm, add_assoc, le_refl] <;>
      first | exact le_self_add | exact le_add_right le_rfl | skip
  calc expectedValue P.oth (fun b => expectedValue (pure (⟨{ s.core with otherBad := s.core.otherBad || b },
          s.bRest, s.eRest⟩ : St G Msg D) : ProbComp (St G Msg D)) (fun s' => phi covered C s'.core))
      ≤ expectedValue P.oth (fun b => phi covered C s.core + ind (b = true)) := expectedValue_mono _ hpt
    _ = expectedValue P.oth (fun _ => phi covered C s.core) + expectedValue P.oth (fun b => ind (b = true)) :=
        expectedValue_add _ _ _
    _ ≤ phi covered C s.core + cc := add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) hoth

private theorem natsucc_mul (rem : Nat) (M : ℝ≥0∞) :
    ((rem + 1 : Nat) : ℝ≥0∞) * M = (rem : ℝ≥0∞) * M + M := by
  push_cast; ring

/-- **Per-tape max-form budget bound.** Every query costs at most `max(c, Ycov C)`. -/
theorem run_phi_le (covered : List D → D → Prop) (C : List D) (P : Prm G D) (cc : ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (s : St G Msg D),
      expectedValue (run P adv rem srem s) (fun s' => phi covered C s'.core) ≤
        phi covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) := by
  intro adv
  induction adv with
  | done => intro rem srem s; simp only [run, expectedValue_pure]; exact le_self_add
  | hq r m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [run, expectedValue_pure]; exact le_self_add
    | succ rem =>
      simp only [run]
      rw [expectedValue_bind]
      calc expectedValue (hqStep P r m s) (fun p => expectedValue (run P (k p.1) rem srem p.2)
              (fun s' => phi covered C s'.core))
          ≤ expectedValue (hqStep P r m s) (fun p => phi covered C p.2.core +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
            expectedValue_mono _ fun p => ih p.1 rem srem p.2
        _ = expectedValue (hqStep P r m s) (fun p => phi covered C p.2.core) +
              expectedValue (hqStep P r m s) (fun _ => (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
            expectedValue_add _ _ _
        _ ≤ (phi covered C s.core + Ycov P covered C) + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
            add_le_add (hqStep_phi_le covered C P r m s) (expectedValue_le_of_le _ fun _ => le_rfl)
        _ ≤ phi covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [natsucc_mul, add_assoc]
            exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (le_max_right _ _))
  | sign m k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [run, expectedValue_pure]; exact le_self_add
    | succ rem =>
      cases srem with
      | zero => simp only [run, expectedValue_pure]; exact le_self_add
      | succ srem =>
        simp only [run]
        rw [expectedValue_bind]
        calc expectedValue (signStep P m s) (fun p => expectedValue (run P (k p.1) rem srem p.2)
                (fun s' => phi covered C s'.core))
            ≤ expectedValue (signStep P m s) (fun p => phi covered C p.2.core +
                (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
              expectedValue_mono _ fun p => ih p.1 rem srem p.2
          _ = expectedValue (signStep P m s) (fun p => phi covered C p.2.core) +
                expectedValue (signStep P m s) (fun _ => (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
              expectedValue_add _ _ _
          _ ≤ phi covered C s.core + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
              add_le_add (signStep_phi_le covered C P m s) (expectedValue_le_of_le _ fun _ => le_rfl)
          _ ≤ phi covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
              rw [natsucc_mul]; exact add_le_add le_rfl le_self_add
  | other k ih =>
    intro rem srem s
    cases rem with
    | zero => simp only [run, expectedValue_pure]; exact le_self_add
    | succ rem =>
      simp only [run]
      rw [expectedValue_bind]
      calc expectedValue (otherStep P s) (fun s1 => expectedValue (run P k rem srem s1)
              (fun s' => phi covered C s'.core))
          ≤ expectedValue (otherStep P s) (fun s1 => phi covered C s1.core +
              (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
            expectedValue_mono _ fun s1 => ih rem srem s1
        _ = expectedValue (otherStep P s) (fun s1 => phi covered C s1.core) +
              expectedValue (otherStep P s) (fun _ => (rem : ℝ≥0∞) * max cc (Ycov P covered C)) :=
            expectedValue_add _ _ _
        _ ≤ (phi covered C s.core + cc) + (rem : ℝ≥0∞) * max cc (Ycov P covered C) :=
            add_le_add (otherStep_phi_le covered C P cc hoth s) (expectedValue_le_of_le _ fun _ => le_rfl)
        _ ≤ phi covered C s.core + ((rem + 1 : Nat) : ℝ≥0∞) * max cc (Ycov P covered C) := by
            rw [natsucc_mul, add_assoc]
            exact add_le_add le_rfl (by rw [add_comm]; exact add_le_add le_rfl (le_max_left _ _))

end ShrincsGolfCandidate.Bgs4.Ext2899.R97
