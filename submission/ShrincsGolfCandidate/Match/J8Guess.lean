import ShrincsGolfCandidate.Match.J4Guess

/-!
# Task J8: Guess-only posterior bound and doubled-leaf weight constants (`J8Guess.lean`)

1. Separates `Struck` into:
   - `outOrRepChecks w raw checks := J3.outputChecks w raw checks ∨ RepHit w checks`
     (handled inside the fixed-key table-call survival game via `J8RepWeight` + `J8LemmaS`),
   - `guessChecks w checks := ∃ ch ∈ checks, J3.Guess w ch`
     (handled in the posterior `rem` space without `repPot`, paying ONLY `baseGuess` + `halfBadCharge`).
2. Proves `guessChecks_le_split`, giving
     `Pr[guessChecks | detExp Q adv] ≤ E[Σ baseGuess] + E[Σ halfBadCharge]`
   with NO `repCost` term (`baseGuess w q ≤ PkE.nS = 1 / 2^128`).
3. Proves the exact rational/ENNReal room inequalities for the doubled-leaf multiplicative
   weights `alphaRep := PkE.nM` and `betaRep := fr 1 (2 ^ 60)`.
-/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open Bgs4.Security.WaveD.Kernel (fr fr_add fr_le_fr)
open PkG (signed_seen l3CarryOf_seen alive_seen)
open PkJ (swOf reveal skipOk_signed signedWords_nil addSig_mem addSig_checks)
open PkJ.RunBill (ev_fix ev_avg ev_same sh sh_pure sh_bind sh_hash sh_coin Inv find_inv find_congr hid seen_of_hid)
open J4 (baseGuess baseGuess_seen baseGuess_ne_top halfBadCharge halfBadCharge_ne_top
  guessProb_le gBill nS_le_cE nS_ne_top cE_ne_top nC_sq_le_fr256 fr256_le_nS)
open scoped ENNReal

/-! ### 1. Split of `Struck` separating `RepHit` from `Guess` -/

/-- Guess-only check event (excludes `RepHit`). -/
def guessChecks (w : Plant) (checks : List Check) : Prop :=
  ∃ ch ∈ checks, J3.Guess w ch

theorem outOrRepChecks_mono {w : Plant} {raw : CtrTab} {l l' : List Check}
    (hsub : ∀ ch ∈ l, ch ∈ l') (h : outOrRepChecks w raw l) : outOrRepChecks w raw l' := by
  rcases h with ⟨ch, hc, ho⟩ | hr
  · exact .inl ⟨ch, hsub ch hc, ho⟩
  · exact .inr (hr.mono hsub)

theorem struck_split_j8 (w : Plant) (raw : CtrTab) (st : DetSt) :
    Struck w raw st ↔ outOrRepChecks w raw st.checks ∨ guessChecks w st.checks := by
  rw [J3.struck_split]
  simp only [outOrRepChecks, guessChecks, J3.guessOrRepeat]
  exact ⟨fun h => by rcases h with h | h | h; exacts [.inl (.inl h), .inr h, .inl (.inr h)],
    fun h => by rcases h with (h | h) | h; exacts [.inl h, .inr (.inr h), .inr (.inl h)]⟩

/-! ### 2. Guess-only posterior run bound (no `repPot`, no `repCost`) -/

/-- Posterior potential for `guessChecks` alone (no `repPot` term). -/
noncomputable def guessOnlyPot (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (checks : List Check) : ℝ≥0∞ :=
  (checks.map fun ch => Pr[fun w => J3.Guess w ch | rem sd sw w0]).sum

theorem guessChecks_le_pot (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (checks : List Check) :
    Pr[fun w => guessChecks w checks | rem sd sw w0] ≤ guessOnlyPot sd sw w0 checks := by
  unfold guessChecks guessOnlyPot
  induction checks with
  | nil =>
    rw [probEvent_eq_zero_iff.2 fun w _ h => by obtain ⟨_, h, _⟩ := h; cases h]
    exact bot_le
  | cons ch l ih =>
    refine le_trans ((probEvent_mono fun w _ h => ?_).trans
      (probEvent_or_le _ (fun w : Plant => J3.Guess w ch) fun w => ∃ ch ∈ l, J3.Guess w ch))
      (add_le_add le_rfl ih)
    obtain ⟨c, hc, h⟩ := h
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [.inl h, .inr ⟨c, hc, h⟩]

theorem guessOnlyPot_query (sd : List GoodDigest) (sw : Words) (w0 : Plant)
    (checks : List Check) (q : Query) :
    expectedValue ($ᵗ BitVec 256) (fun y => guessOnlyPot sd sw w0 ((sd, sw, q, y) :: checks)) =
      guessOnlyPot sd sw w0 checks + Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] := by
  unfold guessOnlyPot
  simp only [List.map_cons, List.sum_cons]
  have hindep : ∀ y, Pr[fun w => J3.Guess w (sd, sw, q, y) | rem sd sw w0] =
      Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] := fun _ => rfl
  simp_rw [hindep]
  rw [expectedValue_add, expectedValue_const (probFailure_uniformSample _),
    expectedValue_const (probFailure_uniformSample _), add_comm]

theorem reveal_guessOnlyPot (raw : CtrTab) {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd')
    {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (rem sd (swOf raw sd w0) w0) (fun w => guessOnlyPot sd' (swOf raw sd' w) w checks) =
      guessOnlyPot sd (swOf raw sd w0) w0 checks := by
  classical
  unfold guessOnlyPot
  induction checks with
  | nil => simp [expectedValue_def]
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [expectedValue_add, ih, PkE.prob_eq_ev (rem sd _ w0)]
    simp only [PkE.prob_eq_ev (rem sd' _ _) (fun w => J3.Guess w ch)]
    rw [reveal raw hd h0 (fun _ w => if J3.Guess w ch then 1 else 0) fun _ _ _ _ => rfl]

section GenericGuessOnlyBill

variable (stepCost : Plant → List GoodDigest → Query → ℝ≥0∞)
variable (hSeen : ∀ sd sw w0 w sd' q, Seen sd sw w0 w → stepCost w sd' q = stepCost w0 sd' q)
variable (hStep : ∀ sd sw w0 q, SkipOk sw → SignedConsistent sd sw →
  Pr[fun w => J3.Guess w (sd, sw, q, 0) | rem sd sw w0] ≤ stepCost w0 sd q)
variable (hFin : ∀ w sd q, stepCost w sd q ≠ ⊤)

open Classical in
noncomputable def gOnlyHit (w : Plant) (st : DetSt) : ℝ≥0∞ :=
  if guessChecks w st.checks then 1 else 0

noncomputable abbrev gOnlyPotS (raw : CtrTab) (st : DetSt) (w0 : Plant) : ℝ≥0∞ :=
  guessOnlyPot st.sd (swOf raw st.sd w0) w0 st.checks

def GOnlyPaid {α : Type} (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant)
    (D : Plant → OracleComp World (DetOut α)) : Prop :=
  expectedValue (hid raw st w0) (fun w => sh (D w) c fun x => gOnlyHit w x.1.2) + gBill stepCost w0 st.checks ≤
    gOnlyPotS raw st w0 + expectedValue (hid raw st w0) fun w => sh (D w) c fun x => gBill stepCost w x.1.2.checks

include hSeen in
private theorem gBill_seen' {sd : List GoodDigest} {sw : Words} {w0 w : Plant}
    (h : Seen sd sw w0 w) (l : List Check) : gBill stepCost w l = gBill stepCost w0 l := by
  unfold gBill
  congr 1; apply List.map_congr_left; intro ch _
  exact hSeen sd sw w0 w ch.1 ch.2.2.1 h

private theorem gOnlyPaid_congr {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} {D D' : Plant → OracleComp World (DetOut α)}
    (h : GOnlyPaid stepCost raw st c w0 D)
    (e : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → D' w = D w) :
    GOnlyPaid stepCost raw st c w0 D' := by
  unfold GOnlyPaid at h ⊢
  rw [ev_same (f := fun w => sh (D' w) c fun x => gOnlyHit w x.1.2) _ fun w hw => by rw [e w (seen_of_hid hw)],
    ev_same (f := fun w => sh (D' w) c fun x => gBill stepCost w x.1.2.checks) _ fun w hw => by rw [e w (seen_of_hid hw)]]
  exact h

include hSeen in
private theorem gOnlyPaid_stop {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    (w0 : Plant) (o : Option (α × ℕ × ℕ)) :
    GOnlyPaid stepCost raw st c w0 fun _ => pure (o, st) := by
  classical
  unfold GOnlyPaid; simp only [sh_pure]
  have eBill : expectedValue (hid raw st w0) (fun w => gBill stepCost w st.checks) = gBill stepCost w0 st.checks := by
    rw [ev_same _ fun w hw => gBill_seen' stepCost hSeen (seen_of_hid hw) st.checks, ev_fix]
  rw [eBill]
  refine add_le_add ?_ le_rfl
  have := guessChecks_le_pot st.sd (swOf raw st.sd w0) w0 st.checks
  rw [PkE.prob_eq_ev] at this
  exact (le_of_eq (congrArg _ (funext fun w => rfl))).trans this

private theorem gOnlyPaid_coin {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, GOnlyPaid stepCost raw st c w0 (D x)) :
    GOnlyPaid stepCost raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold GOnlyPaid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

include hStep hFin in
private theorem gOnlyPaid_fresh {α : Type} {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}
    {w0 : Plant} (hi : Inv (wordsOf w0.sr raw) st c) {q : Query} (hcq : c q = none)
    {D : BitVec 256 → Plant → OracleComp World (DetOut α)}
    (h : ∀ y, GOnlyPaid stepCost raw { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } (c.cacheQuery q y) w0 (D y)) :
    GOnlyPaid stepCost raw st c w0 fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => D y w := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq, hcq]
  unfold GOnlyPaid at h ⊢
  simp only [sh_bind, sh_hash, hr, expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  have h2 : expectedValue ($ᵗ BitVec 256) (fun y => guessOnlyPot st.sd (swOf raw st.sd w0) w0 ((st.sd, swOf raw st.sd w0, q, y) :: st.checks)) ≤
      guessOnlyPot st.sd (swOf raw st.sd w0) w0 st.checks + stepCost w0 st.sd q := by
    rw [guessOnlyPot_query]
    exact add_le_add le_rfl (hStep st.sd (swOf raw st.sd w0) w0 q (skipOk_signed w0.sr raw st.sd) hi.consistent)
  have hb : ∀ y, gBill stepCost w0 ((st.sd, swOf raw st.sd w0, q, y) :: st.checks) =
      stepCost w0 st.sd q + gBill stepCost w0 st.checks := fun y => by
    unfold gBill; rw [List.map_cons, List.sum_cons]
  dsimp only at h
  simp only [hb] at h
  have h1 := ev_avg ($ᵗ BitVec 256) fun y _ => h y
  refine (ENNReal.add_le_add_iff_left (hFin w0 st.sd q)).1 ?_
  calc _ = _ := by rw [add_left_comm]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_comm (guessOnlyPot _ _ _ _), add_assoc]

include hSeen hStep hFin in
/-- Posterior run bound for `guessChecks` alone, without `repPot` or `repCost`. -/
theorem guessOnly_run_le (pm : MsgTab) (raw : CtrTab) {α : Type}
    (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ (n s : ℕ) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant),
      Inv (wordsOf w0.sr raw) st c → GOnlyPaid stepCost raw st c w0 fun w => detRun w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 _; exact gOnlyPaid_stop stepCost hSeen w0 _
  | query_bind q k ih =>
    intro n s st c w0 hi
    have sws : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → st.sw (wordsOf w.sr raw) = swOf raw st.sd w0 :=
      fun w hw => signed_seen raw hi.sd hw
    rcases q with (i | q) | m
    · exact gOnlyPaid_coin stepCost i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [PkJ.detRun_hash_zero]; exact gOnlyPaid_stop stepCost hSeen w0 _
      | succ n =>
        simp only [PkJ.detRun_hash]
        rcases ho : openAns w0 raw st.sd (swOf raw st.sd w0) q with _ | a
        swap
        · refine gOnlyPaid_congr stepCost (ih a n s st c w0 hi) fun w hw => ?_
          unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; rfl
        refine gOnlyPaid_congr stepCost (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
          detRun w pm raw (k y) n s (st.record (wordsOf w0.sr raw) q y)) ?_ fun w hw => by
            have er : ∀ y, st.record (wordsOf w.sr raw) q y = st.record (wordsOf w0.sr raw) q y := fun y => by
              unfold DetSt.record; rw [sws w hw]
            unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; simp only [bind_assoc, pure_bind, er]
        by_cases hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
        · have hs : ∀ y, (st.record (wordsOf w0.sr raw) q y).sigs = st.sigs ∧ (st.record (wordsOf w0.sr raw) q y).checks = st.checks := fun y => by
            unfold DetSt.record
            rcases hm : hMsgFrameM q with _ | ⟨r, m⟩
            · dsimp only; rw [if_pos (hq.resolve_left (by rw [hm]; simp))]; exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          unfold GOnlyPaid
          simp only [sh_bind, sh_hash]
          rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
          refine (ev_avg (p := fun _ => gOnlyPotS raw st w0) _ fun y hy => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
          have hi' := hi.ro hq hy
          obtain ⟨e1, e2⟩ := hs y.1
          have := ih y.1 n s (st.record (wordsOf w0.sr raw) q y.1) y.2 w0
            ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen, by rw [e2]; exact hi'.nodup⟩
          unfold GOnlyPaid hid gOnlyPotS DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrameM q = none := by simpa using hm
          refine gOnlyPaid_fresh stepCost hStep hFin hi ?_ fun y => ?_
          · by_contra hc
            rcases hi.seen q (Option.isSome_iff_ne_none.2 hc) with h | ⟨ch, h, e⟩
            · rw [hm] at h; cases h
            · exact hn ch h e
          · have e : st.record (wordsOf w0.sr raw) q y = { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } := by
              unfold DetSt.record; rw [hm]; dsimp only; rw [if_neg]; rintro ⟨ch, h, e⟩; exact hn ch h e
            rw [e]
            refine ih y n s _ _ w0 ⟨hi.alive, fun q' hq' => ?_, ?_⟩
            swap
            · refine List.nodup_cons.2 ⟨fun hm => ?_, hi.nodup⟩
              obtain ⟨ch, h, e⟩ := List.mem_map.1 hm
              exact hn ch h e
            by_cases hqq : q' = q
            · exact .inr ⟨_, List.mem_cons_self, hqq.symm⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hq'
              exact (hi.seen q' hq').imp_right fun ⟨ch, h, e⟩ => ⟨ch, List.mem_cons_of_mem _ h, e⟩
    · by_cases h0 : n = 0 ∨ s = 0
      · simp only [PkJ.detRun_sign_stop _ _ _ _ _ _ _ _ h0]; exact gOnlyPaid_stop stepCost hSeen w0 _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine gOnlyPaid_congr stepCost (D := fun w => findM (l3CarryOf w0.sr) (wordsOf w0.sr raw) (rOfAnsM (pm m)) m M_FTS 0 >>= fun o =>
          detRun w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [PkJ.detRun_sign]; unfold detSign
            rw [l3CarryOf_seen hw, find_congr _ (alive_seen raw hw)]; simp only [bind_assoc, pure_bind]
      unfold GOnlyPaid
      simp only [sh_bind]
      unfold sh
      rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => gOnlyPotS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
      obtain ⟨hi', ha⟩ := find_inv (l3CarryOf w0.sr) (rOfAnsM (pm m)) m M_FTS 0 c hi x hx
      obtain ⟨o, c'⟩ := x
      rcases o with _ | ⟨r, g⟩
      · exact ih none n s st c' w0 hi'
      have ha : AliveAt (wordsOf w0.sr raw) g.pos := ha (r, g) rfl
      dsimp only [signDone]
      have hmem := fun y => addSig_mem st (m, r, g) y
      have hck : (st.addSig (m, r, g)).checks = st.checks := addSig_checks st _
      generalize st.addSig (m, r, g) = st' at hmem hck ⊢
      have hsd : ∀ y ∈ st.sd, y ∈ st'.sd := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_map.2 ⟨x, (hmem x).2 (.inr hx), rfl⟩
      have hg : g ∈ st'.sd := List.mem_map.2 ⟨_, (hmem _).2 (.inl rfl), rfl⟩
      have hi2 : Inv (wordsOf w0.sr raw) st' c' := ⟨fun x hx => by
        rcases (hmem x).1 hx with rfl | hx
        exacts [ha, hi'.alive x hx], by rw [hck]; exact hi'.seen, by rw [hck]; exact hi'.nodup⟩
      have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue (hid raw st w0) (fun w =>
          expectedValue ((simulateQ S2795.Transfer.shared (detRun w pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (reveal raw hsd hi2.sd (fun w w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hA hab => by rw [sigOf_seen raw hab hg (hA g hg)]).symm
      have k1 := key fun w st => gOnlyHit w st
      have k2 := key fun w st => gBill stepCost w st.checks
      have hBill_eq : expectedValue (hid raw st w0) (fun w => gBill stepCost w st'.checks) =
          gBill stepCost w0 st.checks := by
        rw [hck, ev_same _ fun w hw => gBill_seen' stepCost hSeen (seen_of_hid hw) st.checks, ev_fix]
      have hstep : expectedValue (hid raw st w0) (fun w =>
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => gOnlyHit w2 x.1.2) +
            gBill stepCost w st'.checks) ≤
          expectedValue (hid raw st w0) (fun w => gOnlyPotS raw st' w +
            expectedValue (hid raw st' w) (fun w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => gBill stepCost w2 x.1.2.checks)) :=
        expectedValue_mono_of_support fun w hw => ih (some (sigOf w (wordsOf w.sr raw) r g)) n s st' c' w
          ⟨fun x hx => (alive_seen raw (seen_of_hid hw) _).2 (hi2.alive x hx), hi2.seen, hi2.nodup⟩
      rw [expectedValue_add, expectedValue_add, hBill_eq, ← k1, ← k2] at hstep
      refine hstep.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold gOnlyPotS; rw [hck]
      exact reveal_guessOnlyPot raw hsd hi2.sd _

include hSeen hStep hFin in
/-- Averaged over `detExp Q adv`, `Pr[guessChecks]` is at most `E[Σ stepCost]`. -/
theorem guessChecks_le_bill (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => gBill stepCost x.1 x.2.2.checks) := by
  classical
  rw [← expectedValue_ite_one]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞),
      expectedValue ((simulateQ S2795.Transfer.shared (detGame w pm raw Q adv)).run' ∅) F =
        sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold detGame sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have e0 : ∀ w0, hid raw st0 w0 = rem [] (fun _ => none) w0 := fun w0 => by
    unfold hid swOf; rw [show st0.sd = [] from rfl, signedWords_nil]
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (detRun w pm raw (withVerify adv w.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2 := fun F => by
    simp only [e0]
    exact (PkE.plant_rem (sd := []) (sw := fun _ => none)
      (fun w0 w => sh (detRun w pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.pk_eq]).symm
  have k1 := key fun w st => gOnlyHit w st
  have k2 := key fun w st => gBill stepCost w st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := guessOnly_run_le stepCost hSeen hStep hFin pm raw (withVerify adv w0.pk) Q S2795.LIFETIME st0 ∅ w0
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h, List.nodup_nil⟩
  unfold GOnlyPaid gOnlyPotS at h
  rw [show guessOnlyPot st0.sd (swOf raw st0.sd w0) w0 st0.checks = 0 from rfl, zero_add] at h
  exact le_self_add.trans h

end GenericGuessOnlyBill

/-- Guess-only split in `detExp Q adv`: pays ONLY `baseGuess` (`≤ nS = 1 / 2^128`) plus
`halfBadCharge`, with ZERO `repCost`. -/
theorem guessChecks_le_split (adv : Adversary Sizes69) (Q : ℕ) :
    Pr[fun x => guessChecks x.1 x.2.2.checks | detExp Q adv] ≤
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => baseGuess x.1 ch.2.2.1).sum) +
      expectedValue (detExp Q adv) (fun x => (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum) := by
  let sc : Plant → List GoodDigest → Query → ℝ≥0∞ := fun w sd q => baseGuess w q + halfBadCharge sd
  have h := guessChecks_le_bill sc
    (fun sd sw w0 w _ q hs => by dsimp only [sc]; rw [baseGuess_seen hs q])
    (fun sd sw w0 q hk hc => guessProb_le hk hc q)
    (fun w sd q => ENNReal.add_ne_top.2 ⟨baseGuess_ne_top w q, halfBadCharge_ne_top sd⟩)
    adv Q
  refine h.trans (le_of_eq ?_)
  rw [← expectedValue_add]
  congr 1; funext x
  unfold gBill
  dsimp only [sc]
  induction x.2.2.checks with
  | nil => simp
  | cons ch l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-! ### 3. Numeric constants and room inequalities for the doubled-leaf weight -/

theorem alphaRep_le_fr127 : alphaRep ≤ fr 1 (2 ^ 127) := by
  unfold alphaRep PkE.nM
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem cE_le_fr127 : cE ≤ fr 1 (2 ^ 127) := by
  rw [PkE.cE_eq]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem alphaRep_le_one : alphaRep ≤ 1 :=
  alphaRep_le_fr127.trans (by
    rw [show (1 : ℝ≥0∞) = fr 1 1 by unfold fr; simp]
    exact fr_le_fr (by norm_num) (by norm_num) (by norm_num))

theorem alphaRep_ne_top : alphaRep ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top alphaRep_le_one

theorem betaRep_le_one : betaRep ≤ 1 := by
  unfold betaRep
  rw [show (1 : ℝ≥0∞) = fr 1 1 by unfold fr; simp]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

theorem betaRep_ne_top : betaRep ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top betaRep_le_one

theorem fr_mul_fr {a b c d : ℕ} (hb : b ≠ 0) :
    fr a b * fr c d = fr (a * c) (b * d) := by
  unfold fr
  rw [← ENNReal.mul_div_mul_comm (.inl (by exact_mod_cast hb)) (.inl (ENNReal.natCast_ne_top b))]
  simp only [Nat.cast_mul]

theorem alphaRep_mul_cE_le : alphaRep * cE ≤ fr 1 (2 ^ 254) := by
  refine (mul_le_mul' alphaRep_le_fr127 cE_le_fr127).trans (le_of_eq ?_)
  rw [fr_mul_fr (by positivity)]
  norm_num

theorem nL_le_two_alpha : PkE.nL ≤ 2 * alphaRep := by
  rw [two_mul]
  exact PkE.nL_le

/-- Kind 1 (low `hitMid`): `nC^2 + (α + 1/2^187) ≤ cE`. -/
theorem nC_sq_add_alpha_add_acc_le_cE :
    PkE.nC * PkE.nC + (alphaRep + fr 1 (2 ^ 187)) ≤ cE := by
  refine (add_le_add nC_sq_le_fr256 le_rfl).trans ?_
  rw [PkE.cE_eq]
  unfold alphaRep PkE.nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Kind 1 (high `hitMid`): `(1 - 2^-60)^(2^69) ≤ 1 / 2^512`, by elementary Bernoulli. -/
theorem one_sub_beta_pow_le : (1 - betaRep) ^ (2 ^ 69) ≤ fr 1 (2 ^ 512) := by
  have hber : ∀ (b : ℝ≥0∞) (n : ℕ), 1 + (n : ℝ≥0∞) * b ≤ (1 + b) ^ n := by
    intro b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc 1 + ((n + 1 : ℕ) : ℝ≥0∞) * b
          = (1 + (n : ℝ≥0∞) * b) + b := by push_cast; ring
        _ ≤ (1 + b) ^ n + b := add_le_add ih le_rfl
        _ ≤ (1 + b) ^ n + (1 + b) ^ n * b := by
            refine add_le_add le_rfl ?_
            have h1 : (1 : ℝ≥0∞) ≤ (1 + b) ^ n := one_le_pow₀ le_self_add
            calc b = 1 * b := (one_mul b).symm
              _ ≤ (1 + b) ^ n * b := mul_le_mul' h1 le_rfl
        _ = (1 + b) ^ n * (1 + b) := by ring
  have h2_le : (2 : ℝ≥0∞) ≤ (1 + betaRep) ^ (2 ^ 60) := by
    have h1 := hber betaRep (2 ^ 60)
    have hmul : ((2 ^ 60 : ℕ) : ℝ≥0∞) * betaRep = 1 := by
      unfold betaRep fr
      rw [Nat.cast_one, one_div]
      exact ENNReal.mul_inv_cancel (by positivity) (by simp)
    rw [hmul] at h1
    simpa [one_add_one_eq_two] using h1
  have hprod : (1 - betaRep) * (1 + betaRep) ≤ 1 := by
    rw [mul_add, mul_one]
    calc (1 - betaRep) + (1 - betaRep) * betaRep
        ≤ (1 - betaRep) + 1 * betaRep := add_le_add le_rfl (mul_le_mul' tsub_le_self le_rfl)
      _ = 1 := by rw [one_mul, tsub_add_cancel_of_le betaRep_le_one]
  have hpow60 : (1 - betaRep) ^ (2 ^ 60) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h1 : (1 - betaRep) ^ (2 ^ 60) * 2 ≤ 1 := by
      calc (1 - betaRep) ^ (2 ^ 60) * 2
          ≤ (1 - betaRep) ^ (2 ^ 60) * (1 + betaRep) ^ (2 ^ 60) := mul_le_mul' le_rfl h2_le
        _ = ((1 - betaRep) * (1 + betaRep)) ^ (2 ^ 60) := (mul_pow _ _ _).symm
        _ ≤ 1 ^ (2 ^ 60) := pow_le_pow_left' hprod _
        _ = 1 := one_pow _
    calc (1 - betaRep) ^ (2 ^ 60)
        = (1 - betaRep) ^ (2 ^ 60) * 2 * (2 : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 1 * (2 : ℝ≥0∞)⁻¹ := mul_le_mul' h1 le_rfl
      _ = (2 : ℝ≥0∞)⁻¹ := one_mul _
  have hexp : 2 ^ 69 = 2 ^ 60 * 512 := by norm_num
  rw [hexp, pow_mul]
  calc ((1 - betaRep) ^ (2 ^ 60)) ^ 512
      ≤ ((2 : ℝ≥0∞)⁻¹) ^ 512 := pow_le_pow_left' hpow60 512
    _ = fr 1 (2 ^ 512) := by
        unfold fr
        rw [Nat.cast_one, one_div, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- Kind 1 (high `hitMid`): `nC^2 + 1/2^512 ≤ nS`. -/
theorem nC_sq_add_tiny_le_nS : PkE.nC * PkE.nC + fr 1 (2 ^ 512) ≤ PkE.nS := by
  have h512 : fr 1 (2 ^ 512) ≤ fr 1 (2 ^ 256) := by
    refine fr_le_fr (by positivity) (by positivity) ?_
    simpa only [one_mul, mul_one] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by norm_num : 256 ≤ 512)
  refine (add_le_add nC_sq_le_fr256 h512).trans ?_
  unfold PkE.nS
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Kind 2a (pending second call): `1/2^256 + α + α * cE ≤ cE`. -/
theorem fr256_add_alpha_add_mul_le_cE :
    fr 1 (2 ^ 256) + alphaRep + alphaRep * cE ≤ cE := by
  refine (add_le_add le_rfl alphaRep_mul_cE_le).trans ?_
  rw [PkE.cE_eq]
  unfold alphaRep PkE.nM
  repeat rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

/-- Kind 2b (non-pending second call): `1/2^256 + 2 * α * β ≤ cE`. -/
theorem fr256_add_two_alpha_beta_le_cE :
    fr 1 (2 ^ 256) + 2 * alphaRep * betaRep ≤ cE := by
  have h1 : 2 * alphaRep * betaRep ≤ fr 1 (2 ^ 186) := by
    calc 2 * alphaRep * betaRep
        ≤ 2 * fr 1 (2 ^ 127) * fr 1 (2 ^ 60) :=
          mul_le_mul' (mul_le_mul' le_rfl alphaRep_le_fr127) le_rfl
      _ = fr 2 1 * fr 1 (2 ^ 127) * fr 1 (2 ^ 60) := by unfold fr; simp
      _ = fr 2 (2 ^ 187) := by
          rw [fr_mul_fr (by norm_num), fr_mul_fr (by positivity)]
          norm_num
      _ ≤ fr 1 (2 ^ 186) := fr_le_fr (by norm_num) (by norm_num) (by norm_num)
  refine (add_le_add le_rfl h1).trans ?_
  rw [PkE.cE_eq]
  rw [fr_add (by norm_num) (by norm_num)]
  exact fr_le_fr (by norm_num) (by norm_num) (by norm_num)

end ShrincsGolfCandidate.J8
