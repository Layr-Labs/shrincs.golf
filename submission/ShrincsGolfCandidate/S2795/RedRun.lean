import ShrincsGolfCandidate.S2795.RedRunSeen
import ShrincsGolfCandidate.S2795.RedDet

/-!
# The run of lemma 11, and `reduction` (`RedRun.lean`)

`run_le`: induction over the forger. State: the secrets are drawn from `rem` (uniform, given everything disclosed). A fresh recorded call pays with
`pot_query`, a signature redraws the hidden secrets with `rem_reveal` and `pot_reveal`, and `bad_le_pot` pays at the end.
`struck_le` is the bill of the whole game and `reduction_proof` has the statement of `reduction`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (cE covL)
open ShrincsGolfCandidate.S2795.Transfer (shared)
open ShrincsGolfCandidate.S2795.Budgets (Sizes95)
open scoped ENNReal

namespace RunBill

/-! ### Means -/

theorem ev_fix {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) : expectedValue mx (fun _ => c) = c := expectedValue_const (by simp) c

theorem ev_avg {α : Type} (mx : ProbComp α) {f g p : α → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ x ∈ support mx, f x + b ≤ p x + g x) :
    expectedValue mx f + b ≤ expectedValue mx p + expectedValue mx g := by
  conv_lhs => rw [← ev_fix mx b, ← expectedValue_add]
  rw [← expectedValue_add]
  exact expectedValue_mono_of_support h

theorem ev_same {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ support mx, f x = g x) : expectedValue mx f = expectedValue mx g :=
  le_antisymm (expectedValue_mono_of_support fun x hx => (h x hx).le) (expectedValue_mono_of_support fun x hx => (h x hx).ge)

/-- Mean of `F` over the runs of `p` from the cache `c`. -/
noncomputable def sh {α : Type} (p : OracleComp World α) (c : QueryCache HashSpec) (F : α × QueryCache HashSpec → ℝ≥0∞) : ℝ≥0∞ :=
  expectedValue ((simulateQ shared p).run c) F

theorem sh_pure {α : Type} (a : α) (c : QueryCache HashSpec) (F : α × QueryCache HashSpec → ℝ≥0∞) : sh (pure a) c F = F (a, c) := by
  unfold sh; rw [simulateQ_pure, StateT.run_pure, expectedValue_pure]

theorem sh_bind {α β : Type} (p : OracleComp World α) (k : α → OracleComp World β) (c : QueryCache HashSpec) (F : β × QueryCache HashSpec → ℝ≥0∞) :
    sh (p >>= k) c F = sh p c fun x => sh (k x.1) x.2 F := by
  unfold sh; rw [simulateQ_bind, StateT.run_bind, expectedValue_bind]

theorem run_hash (q : Query) (c : QueryCache HashSpec) :
    (simulateQ shared (liftM (World.query (.inr q)) : OracleComp World (BitVec 256))).run c = (HashSpec.randomOracle q).run c := by
  rw [simulateQ_spec_query]; rfl

theorem sh_hash (q : Query) (c : QueryCache HashSpec) (F : BitVec 256 × QueryCache HashSpec → ℝ≥0∞) :
    sh (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) c F = expectedValue ((HashSpec.randomOracle q).run c) F := by
  unfold sh; rw [run_hash]

theorem sh_coin (n : unifSpec.Domain) (c : QueryCache HashSpec) (F : unifSpec.Range n × QueryCache HashSpec → ℝ≥0∞) :
    sh (liftM (World.query (.inl n)) : OracleComp World (unifSpec.Range n)) c F =
      expectedValue (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) fun x => F (x, c) := by
  unfold sh; rw [simulateQ_spec_query]
  change expectedValue ((do let v ← (liftM (unifSpec.query n) : ProbComp _); pure (v, c)) : ProbComp _) F = _
  rw [expectedValue_bind]; simp only [expectedValue_pure]

/-! ### States -/

structure Inv (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) : Prop where
  alive : ∀ x ∈ st.sigs, AliveAt (wordsOf raw) x.2.2.pos
  seen : ∀ q, (c q).isSome → (hMsgFrame q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q

variable {raw : CtrTab} {st : DetSt} {c : QueryCache HashSpec}

theorem Inv.consistent (h : Inv raw st c) : SignedConsistent st.sd (st.sw raw) :=
  consistent_signed (tabOk_wordsOf raw) fun g hg l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    unfold CWords.words; rw [Option.isSome_map]; exact h.alive x hx l

/-- A call that needs no new record. -/
theorem Inv.ro (h : Inv raw st c) {q : Query} (hq : (hMsgFrame q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q) {y : BitVec 256 × QueryCache HashSpec}
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) : Inv raw st y.2 := by
  refine ⟨h.alive, fun q' hq' => ?_⟩
  rcases Budgets.mem_support_ro q c y hy with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at hq'; exact h.seen q' hq'
  · by_cases hqq : q' = q
    · rw [hqq]; exact hq
    · rw [e, QueryCache.cacheQuery_of_ne _ _ hqq] at hq'; exact h.seen q' hq'

/-- The search of the signer asks only the message hash, and finds digests on living routes. -/
theorem find_inv (t3 : Nat → Nat) (r0 : RVal) (m : Message) : ∀ (fuel i : Nat) (c : QueryCache HashSpec), Inv raw st c →
    ∀ x ∈ support ((simulateQ shared (findM t3 (wordsOf raw) r0 m fuel i)).run c), Inv raw st x.2 ∧ ∀ y, x.1 = some y → AliveAt (wordsOf raw) y.2.pos
  | 0, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨h, fun _ e => by cases e⟩
  | fuel + 1, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_bind, StateT.run_bind, run_hash, mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h' := h.ro (.inl (by rw [hMsgFrame_wireHMsg]; rfl)) hy
    split at hx
    · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx
    · split_ifs at hx with ha
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨h', fun _ e => by cases e; exact ha⟩
      · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx

/-! ### The bill -/

/-- Price of the recorded calls. -/
noncomputable def bill (l : List Check) : ℝ≥0∞ := (l.map fun ch => cE + cE * surcharge ch.1).sum

open Classical in
noncomputable def hit (w : Plant) (raw : CtrTab) (st : DetSt) : ℝ≥0∞ := if Struck w raw st then 1 else 0

theorem cost_ne_top (sd : List GoodDigest) : cE + cE * surcharge sd ≠ ⊤ := by
  have h : surcharge sd ≠ ⊤ := by
    unfold surcharge
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;> split_ifs <;> simp [ENNReal.div_eq_top]
  have hc : cE ≠ ⊤ := by unfold cE Security.ofQ; exact ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.2 ⟨hc, ENNReal.mul_ne_top hc h⟩

/-- Secrets given what is disclosed in the state `st`. -/
noncomputable abbrev hid (raw : CtrTab) (st : DetSt) (w0 : Plant) : ProbComp Plant := rem st.sd (st.sw raw) w0
noncomputable abbrev potS (raw : CtrTab) (st : DetSt) (w0 : Plant) : ℝ≥0∞ := pot (wordsOf raw).words st.sd (st.sw raw) w0 st.checks

theorem seen_of_hid {w0 w : Plant} (h : w ∈ support (hid raw st w0)) : Seen st.sd (st.sw raw) w0 w := by
  classical
  by_contra hn
  refine (probOutput_ne_zero_of_mem_support h) ?_
  unfold hid rem; rw [Gen.prob_unif_eq, if_neg hn]

theorem stop_le (w0 : Plant) : expectedValue (hid raw st w0) (fun w => hit w raw st) + bill st.checks ≤
    potS raw st w0 + expectedValue (hid raw st w0) fun _ => bill st.checks := by
  classical
  rw [ev_fix]
  refine add_le_add ?_ le_rfl
  have := bad_le_pot (tgt := (wordsOf raw).words) (sd := st.sd) (sw := st.sw raw) (w0 := w0) (checks := st.checks)
  rw [prob_eq_ev] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; funext w; unfold hit; congr 1

/-- What is proved for the rest `D w` of a run. -/
def Paid {α : Type} (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant) (D : Plant → OracleComp World (DetOut α)) : Prop :=
  expectedValue (hid raw st w0) (fun w => sh (D w) c fun x => hit w raw x.1.2) + bill st.checks ≤
    potS raw st w0 + expectedValue (hid raw st w0) fun w => sh (D w) c fun x => bill x.1.2.checks

theorem Paid.congr {α : Type} {w0 : Plant} {D D' : Plant → OracleComp World (DetOut α)} (h : Paid raw st c w0 D)
    (e : ∀ w, Seen st.sd (st.sw raw) w0 w → D' w = D w) : Paid raw st c w0 D' := by
  unfold Paid at h ⊢
  rw [ev_same (f := fun w => sh (D' w) c fun x => hit w raw x.1.2) _ fun w hw => by rw [e w (seen_of_hid hw)],
    ev_same (f := fun w => sh (D' w) c fun x => bill x.1.2.checks) _ fun w hw => by rw [e w (seen_of_hid hw)]]
  exact h

theorem paid_stop {α : Type} (w0 : Plant) (o : Option (α × Nat × Nat)) : Paid raw st c w0 fun _ => pure (o, st) := by
  unfold Paid; simp only [sh_pure]; exact stop_le w0

theorem paid_coin {α : Type} {w0 : Plant} (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, Paid raw st c w0 (D x)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold Paid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [Gen.ev_swap, Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

/-- A fresh call that is recorded. -/
theorem paid_fresh {α : Type} {w0 : Plant} (hi : Inv raw st c) {q : Query} (hn : ∀ ch ∈ st.checks, ch.2.2.1 ≠ q) (hcq : c q = none)
    {D : BitVec 256 → Plant → OracleComp World (DetOut α)}
    (h : ∀ y, Paid raw { st with checks := (st.sd, st.sw raw, q, y) :: st.checks } (c.cacheQuery q y) w0 (D y)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => D y w := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by rw [randomOracle.run_eq, hcq]
  unfold Paid at h ⊢
  simp only [sh_bind, sh_hash, hr, expectedValue_bind, expectedValue_pure]
  rw [Gen.ev_swap, Gen.ev_swap (hid raw st w0)]
  have h2 := pot_query (tgt := (wordsOf raw).words) (w0 := w0) (skipOk_signed (tabOk_wordsOf raw) st.sd) hi.consistent q hn
  have hb : ∀ y, bill ((st.sd, st.sw raw, q, y) :: st.checks) = cE + cE * surcharge st.sd + bill st.checks := fun y => by
    unfold bill; rw [List.map_cons, List.sum_cons]
  dsimp only at h
  simp only [hb] at h
  have h1 := ev_avg ($ᵗ BitVec 256) fun y _ => h y
  refine (ENNReal.add_le_add_iff_left (cost_ne_top st.sd)).1 ?_
  calc _ = _ := by rw [add_left_comm]
    _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 le_rfl
    _ = _ := by rw [add_comm (pot _ _ _ _ _), add_assoc]

/-- **The run.** -/
theorem run_le (pm : MsgTab) (raw : CtrTab) {α : Type} (p : OracleComp (World + SigningSpec Sizes95) α) :
    ∀ (n s : Nat) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant), Inv raw st c → Paid raw st c w0 fun w => detRun w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 _; exact paid_stop w0 _
  | query_bind q k ih =>
    intro n s st c w0 hi
    rcases q with (i | q) | m
    · exact paid_coin i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [detRun_hash_zero]; exact paid_stop w0 _
      | succ n =>
        simp only [detRun_hash]
        rcases ho : openAns w0.vals raw st.sd (st.sw raw) q with _ | a
        swap
        · refine (ih a n s st c w0 hi).congr fun w hw => ?_
          unfold detCall; rw [openAns_seen hi.consistent hw, ho]; rfl
        refine Paid.congr (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
          detRun w pm raw (k y) n s (st.record raw q y)) ?_ fun w hw => by
            unfold detCall; rw [openAns_seen hi.consistent hw, ho]; simp only [bind_assoc, pure_bind]
        by_cases hq : (hMsgFrame q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
        · have hs : ∀ y, (st.record raw q y).sigs = st.sigs ∧ (st.record raw q y).checks = st.checks := fun y => by
            unfold DetSt.record
            rcases hm : hMsgFrame q with _ | ⟨r, m⟩
            · dsimp only; rw [if_pos (hq.resolve_left (by rw [hm]; simp))]; exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          unfold Paid
          simp only [sh_bind, sh_hash]
          rw [Gen.ev_swap, Gen.ev_swap (hid raw st w0)]
          refine (ev_avg (p := fun _ => potS raw st w0) _ fun y hy => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
          have hi' := hi.ro hq hy
          obtain ⟨e1, e2⟩ := hs y.1
          have := ih y.1 n s (st.record raw q y.1) y.2 w0 ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen⟩
          unfold Paid hid potS DetSt.sw DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrame q = none := by simpa using hm
          refine paid_fresh hi hn ?_ fun y => ?_
          · by_contra hc
            rcases hi.seen q (Option.isSome_iff_ne_none.2 hc) with h | ⟨ch, h, e⟩
            · rw [hm] at h; cases h
            · exact hn ch h e
          · have e : st.record raw q y = { st with checks := (st.sd, st.sw raw, q, y) :: st.checks } := by
              unfold DetSt.record; rw [hm]; dsimp only; rw [if_neg]; rintro ⟨ch, h, e⟩; exact hn ch h e
            rw [e]
            refine ih y n s _ _ w0 ⟨hi.alive, fun q' hq' => ?_⟩
            by_cases hqq : q' = q
            · exact .inr ⟨_, List.mem_cons_self, hqq.symm⟩
            · rw [QueryCache.cacheQuery_of_ne _ _ hqq] at hq'
              exact (hi.seen q' hq').imp_right fun ⟨ch, h, e⟩ => ⟨ch, List.mem_cons_of_mem _ h, e⟩
    · by_cases h0 : n = 0 ∨ s = 0
      · simp only [detRun_sign_stop _ _ _ _ _ _ _ _ h0]; exact paid_stop w0 _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine Paid.congr (D := fun w => findM (l3CarryOf w0.vals) (wordsOf raw) (rOfAns (pm m)) m M_FTS 0 >>= fun o =>
          detRun w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [detRun_sign]; unfold detSign
            rw [l3CarryOf_congr (v := w.vals) (v' := w0.vals) fun u hu => hw.labels u hu]; simp only [bind_assoc, pure_bind]
      unfold Paid
      simp only [sh_bind]
      unfold sh
      rw [Gen.ev_swap, Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => potS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
      obtain ⟨hi', ha⟩ := find_inv (l3CarryOf w0.vals) (rOfAns (pm m)) m M_FTS 0 c hi x hx
      obtain ⟨o, c'⟩ := x
      rcases o with _ | ⟨r, g⟩
      · exact ih none n s st c' w0 hi'
      have ha : AliveAt (wordsOf raw) g.pos := ha _ rfl
      dsimp only [signDone]
      have hmem := fun y => Security.Proj.addSig_mem st (m, r, g) y
      have hck : (st.addSig (m, r, g)).checks = st.checks := addSig_checks st _
      generalize st.addSig (m, r, g) = st' at hmem hck ⊢
      have hsd : ∀ y ∈ st.sd, y ∈ st'.sd := fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact List.mem_map.2 ⟨x, (hmem x).2 (.inr hx), rfl⟩
      have hg : g ∈ st'.sd := List.mem_map.2 ⟨_, (hmem _).2 (.inl rfl), rfl⟩
      have hm : ∀ u, Disclosed st.sd (st.sw raw) u → Disclosed st'.sd (st'.sw raw) u := disclosed_mono hsd (signedWords_mono (T := (wordsOf raw).words) hsd)
      have hi2 : Inv raw st' c' := ⟨fun x hx => by
        rcases (hmem x).1 hx with rfl | hx
        exacts [ha, hi'.alive x hx], by rw [hck]; exact hi'.seen⟩
      have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue (hid raw st w0) (fun w =>
          expectedValue ((simulateQ shared (detRun w pm raw (k (some (sigOf w.vals (wordsOf raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (detRun w2 pm raw (k (some (sigOf w.vals (wordsOf raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (rem_reveal hm (fun w w2 => sh (detRun w2 pm raw (k (some (sigOf w.vals (wordsOf raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hab => by rw [sigOf_seen hab hg ha]).symm
      have k1 := key fun w st => hit w raw st
      have k2 := key fun _ st => bill st.checks
      have h3 := ev_avg (hid raw st w0) fun w _ => ih (some (sigOf w.vals (wordsOf raw) r g)) n s st' c' w hi2
      rw [← k1, ← k2, hck] at h3
      refine h3.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold potS; rw [hck]
      exact pot_reveal hm

end RunBill

open RunBill in
/-- **Lemma 11**: every recorded call is paid once, when it is made. -/
theorem struck_le (adv : Adversary Sizes95) (Q : Nat) : Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
    expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum := by
  classical
  rw [← expectedValue_ite_one]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  rw [Gen.ev_swap, Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [Gen.ev_swap, Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞), expectedValue ((simulateQ shared (detGame w pm raw Q adv)).run' ∅) F =
      sh (detRun w pm raw (withVerify adv (pkRootOf (w.av topRootSite))) Q LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold detGame sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (detRun w pm raw (withVerify adv (pkRootOf (w.av topRootSite))) Q LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (detRun w pm raw (withVerify adv (pkRootOf (w0.av topRootSite))) Q LIFETIME st0) ∅ fun x => F w x.1.2 := fun F =>
    (plant_rem st0.sd (st0.sw raw) (fun w0 w => sh (detRun w pm raw (withVerify adv (pkRootOf (w0.av topRootSite))) Q LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.av _ disclosed_topRootSite]).symm
  have k1 := key fun w st => hit w raw st
  have k2 := key fun _ st => bill st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := run_le pm raw (withVerify adv (pkRootOf (w0.av topRootSite))) Q LIFETIME st0 ∅ w0 ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h⟩
  unfold Paid potS at h
  rw [show st0.checks = [] from rfl, pot_nil, zero_add] at h
  exact le_self_add.trans h

end ShrincsGolfCandidate.S2795.Red

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv)
open ShrincsGolfCandidate.S2795.Transfer ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

/-- `reduction` of `Reduction.lean`. -/
theorem reduction_proof (adv : Adversary Sizes95) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest) (A : Env → Adv Salt Message GoodDigest),
      FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) := by
  have e : ((2 : ℝ≥0∞) ^ 146)⁻¹ = ofQ (1 / 2 ^ 146) := by
    unfold ofQ
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  exact Proj.reduction_of (fun adv Q => e ▸ Red.experiment_le_det adv Q) (Proj.struckBill_of fun adv Q _ => Red.struck_le adv Q) adv Q hQ

end ShrincsGolfCandidate.S2795.Security
