import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPkGSig
import ShrincsGolfCandidate.Match.Bind

/-!
# The run of the detached game, and its bill (`PkJRun.lean`)

G2 (`struck_le`) of `BillDet.lean`: `S2795/RedRun.lean` at 2,769. The words of layers 1 to 3 belong to the secrets. `Seen` fixes the words of the signed leaves and
which leaves are alive (`signed_seen`, `alive_seen`), so a run up to the next signature is the same for all secrets that fit (`run_le`).
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.SaltCore
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (cE covL)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open ShrincsGolfCandidate.S2795.Red (searchV_some)
open ShrincsGolfCandidate.S2795.Transfer (shared)
open scoped ENNReal

/-! ### Steps of the run -/

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) {α β : Type} (rem srem : Nat) (st : DetSt)

theorem detRun_pure (a : α) : detRun w pm raw (pure a) rem srem st = pure (some (a, rem, srem), st) := rfl
theorem detRun_coin (c : unifSpec.Domain) (k : unifSpec.Range c → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inl c))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      (liftM (World.query (.inl c)) : OracleComp World _) >>= fun x => detRun w pm raw (k x) rem srem st := rfl
theorem detRun_hash_zero (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) 0 srem st =
      pure (none, st) := rfl
theorem detRun_hash (q : Query) (k : BitVec 256 → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inl (.inr q))) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) srem st =
      detCall w raw st q >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) (rem + 1) (srem + 1) st =
      detSign w pm raw st m >>= fun p => detRun w pm raw (k p.1) rem srem p.2 := rfl
theorem detRun_sign_stop (m : Message) (k : Option Sig → OracleComp (World + SigningSpec Sizes69) α) (h : rem = 0 ∨ srem = 0) :
    detRun w pm raw ((liftM ((World + SigningSpec Sizes69).query (.inr m)) : OracleComp (World + SigningSpec Sizes69) _) >>= k) rem srem st =
      pure (none, st) := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl
end


theorem addSig_mem (st : DetSt) (x y : Signed) : y ∈ (st.addSig x).sigs ↔ y = x ∨ y ∈ st.sigs := by
  unfold DetSt.addSig
  split_ifs with h
  · exact ⟨.inr, fun a => a.elim (fun e => e ▸ h) id⟩
  · exact List.mem_cons
theorem addSig_rest (st : DetSt) (x : Signed) : (st.addSig x).msgs = st.msgs ∧ (st.addSig x).checks = st.checks := by
  unfold DetSt.addSig; split_ifs <;> exact ⟨rfl, rfl⟩
theorem addSig_checks (st : DetSt) (x : Signed) : (st.addSig x).checks = st.checks := (addSig_rest st x).2

/-! ### Signed words -/

theorem decodeHWotsTarget_ok {l t : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget l t a = some ds) : WotsOK l ds := by
  unfold decodeHWotsTarget at h
  split at h
  · rename_i v c e
    split_ifs at h
    exact Option.some.inj h ▸ (Bind.decode_spec hl e).1
  · cases h
theorem wordsOf_ok {sr : SrchTab} {raw : CtrTab} (w : WotsLeaf) (ds : List Nat) (e : (wordsOf sr raw).words w = some ds) : WotsOK w.l.val ds ∧ startsOf w.l.val ds ≤ START_MAX := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  unfold wordsOf at hx
  obtain ⟨ds, hd, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨h3, p, j, -, -, h2⟩ := wordU_spec ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ hd
  exact ⟨decodeHWotsTarget_ok w.l.isLt h2, (of_decide_eq_true h3).1⟩

theorem skipOk_signed (sr : SrchTab) (raw : CtrTab) (sd : List GoodDigest) : SkipOk (signedWords (wordsOf sr raw).words sd) := fun w ds h => wordsOf_ok w ds (signedWords_some h).1
theorem consistent_signed {sr : SrchTab} {raw : CtrTab} {sd : List GoodDigest} (hs : ∀ g ∈ sd, AliveAt (wordsOf sr raw) g.pos) :
    SignedConsistent sd (signedWords (wordsOf sr raw).words sd) where
  ofDigest g hg l := by rw [signedWords_at hg]; unfold CWords.words; rw [Option.isSome_map]; exact hs g hg l
  toDigest w hw := by obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 hw; exact (signedWords_some e).2
  valid w ds h := (wordsOf_ok w ds (signedWords_some h).1).1
theorem signedWords_nil (T : Words) : signedWords T [] = fun _ => none := funext fun _ => if_neg fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim

section
variable {sd sd' : List GoodDigest} {sw sw' : Words} (hd : ∀ g ∈ sd, g ∈ sd') (hw : ∀ w ds, sw w = some ds → sw' w = some ds)
include hd hw

theorem isSome_mono {f : WotsLeaf} (h : (sw f).isSome) : (sw' f).isSome := by
  obtain ⟨ds, e⟩ := Option.isSome_iff_exists.1 h
  rw [hw f ds e]; rfl
theorem sent_mono {u : Label} (h : Sent sd sw u) : Sent sd' sw' u := by
  have hh : ∀ p, ∀ c ∈ hist sd p, c ∈ hist sd' p := fun p c ⟨q, e, hq⟩ => ⟨q, e, hd _ hq⟩
  cases h with
  | edge pos r ow d i st hst h => obtain ⟨c, hc, h⟩ := h; exact .edge pos r ow d i st hst ⟨c, hh _ c hc, h⟩
  | guard pos ow x st hst h => obtain ⟨c, hc, h⟩ := h; exact .guard pos ow x st hst ⟨c, hh _ c hc, h⟩
  | chain w ci st hst h => obtain ⟨ds, e, h⟩ := h; exact .chain w ci st hst ⟨ds, hw w ds e, h⟩
  | sib w h => exact .sib w (isSome_mono hd hw h)
theorem disclosed_mono (u : Label) (h : Disclosed sd sw u) : Disclosed sd' sw' u := by
  induction h with
  | sent h => exact .sent (sent_mono hd hw h)
  | step s _ ih => exact .step s ih
theorem pub_mono (t : STree) (h : Pub sd sw t) : Pub sd' sw' t := by
  cases t with
  | ht l tree => exact h.imp id fun ⟨lf, h⟩ => ⟨lf, isSome_mono hd hw h⟩
  | fts pos => obtain ⟨c, p, e, hp⟩ := h; exact ⟨c, p, e, hd _ hp⟩
end

theorem prob_eq_ev (m : ProbComp Plant) (P : Plant → Prop) [DecidablePred P] : Pr[P | m] = expectedValue m fun w => if P w then 1 else 0 := by
  rw [probEvent_eq_tsum_ite, expectedValue_def]; exact tsum_congr fun w => by split_ifs <;> simp

/-! ### A signature shows words that depend on the secrets -/

/-- The signed words of the secrets `w`. -/
noncomputable abbrev swOf (raw : CtrTab) (sd : List GoodDigest) (w : Plant) : Words := signedWords (wordsOf w.sr raw).words sd

theorem mem_rem {sd : List GoodDigest} {sw : Words} {w0 w : Plant} (h : w ∈ support (Red.rem sd sw w0)) : Seen sd sw w0 w := by
  classical
  by_contra hn
  refine (probOutput_ne_zero_of_mem_support h) ?_
  unfold Red.rem; rw [S2795.Red.Gen.prob_unif_eq, if_neg hn]

/-- **Signing shows more**, and the new words are part of it. -/
theorem reveal (raw : CtrTab) {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.sr raw) g.pos) (f : Plant → Plant → ℝ≥0∞)
    (hf : ∀ a b, (∀ g ∈ sd', AliveAt (wordsOf a.sr raw) g.pos) → Seen sd' (swOf raw sd' a) a b → f a = f b) :
    expectedValue (Red.rem sd (swOf raw sd w0) w0) (fun w => expectedValue (Red.rem sd' (swOf raw sd' w) w) (f w)) =
      expectedValue (Red.rem sd (swOf raw sd w0) w0) fun w => f w w := by
  classical
  let Al : Plant → Prop := fun a => ∀ g ∈ sd', AliveAt (wordsOf a.sr raw) g.pos
  let R : Plant → Plant → Prop := fun a b => if Al a then Seen sd' (swOf raw sd' a) a b else a = b
  have hr : ∀ a, R a a := fun a => by dsimp only [R]; split_ifs; exacts [Seen.refl a, rfl]
  have hal : ∀ {sw a b}, Seen sd' sw a b → (Al a ↔ Al b) := fun h => forall₂_congr fun g _ => (alive_seen raw h g.pos).symm
  have tower := S2795.Red.Gen.unif_tower (Seen sd (swOf raw sd w0) w0) ⟨w0, Seen.refl w0⟩ R hr (fun a b h => by
      funext x
      dsimp only [R] at h ⊢
      by_cases ha : Al a
      · rw [if_pos ha] at h
        rw [if_pos ha, if_pos ((hal h).1 ha), show swOf raw sd' b = swOf raw sd' a from signed_seen raw ha h]
        exact propext ⟨PkE.seen_trans h, PkE.seen_trans (PkE.seen_symm h)⟩
      · rw [if_neg ha] at h; rw [h])
    (fun a b hS h => by
      dsimp only [R] at h
      split_ifs at h with ha
      · refine PkE.seen_trans hS (PkE.seen_mono ?_ ?_ h)
        all_goals
          have e : swOf raw sd w0 = swOf raw sd a := (signed_seen raw (fun g hg => h0 g (hd g hg)) hS).symm
          rw [e]
        exacts [disclosed_mono hd (signedWords_mono hd), pub_mono hd (signedWords_mono hd)]
      · rw [← h]; exact hS)
    f (fun a b h => by
      dsimp only [R] at h
      split_ifs at h with ha
      exacts [hf a b ha h, by rw [h]])
  refine Eq.trans ?_ tower
  have same : ∀ w ∈ support (Red.rem sd (swOf raw sd w0) w0), expectedValue (Red.rem sd' (swOf raw sd' w) w) (f w) = expectedValue (S2795.Red.Gen.unif (R w) ⟨w, hr w⟩) (f w) := fun w hw => by
    replace hw := mem_rem hw
    have ha : Al w := fun g hg => (alive_seen raw hw g.pos).2 (h0 g hg)
    have e : R w = Seen sd' (swOf raw sd' w) w := funext fun b => if_pos ha
    unfold Red.rem
    congr 1
    congr 1
    exact e.symm
  exact le_antisymm (expectedValue_mono_of_support fun w hw => (same w hw).le) (expectedValue_mono_of_support fun w hw => (same w hw).ge)

theorem reveal_pot (raw : CtrTab) {sd sd' : List GoodDigest} (hd : ∀ g ∈ sd, g ∈ sd') {w0 : Plant} (h0 : ∀ g ∈ sd', AliveAt (wordsOf w0.sr raw) g.pos) (checks : List Check) :
    expectedValue (Red.rem sd (swOf raw sd w0) w0) (fun w => pot raw sd' (swOf raw sd' w) w checks) = pot raw sd (swOf raw sd w0) w0 checks := by
  classical
  have key : ∀ f : Plant → ℝ≥0∞, expectedValue (Red.rem sd (swOf raw sd w0) w0) (fun w => expectedValue (Red.rem sd' (swOf raw sd' w) w) f) =
      expectedValue (Red.rem sd (swOf raw sd w0) w0) f := fun f => reveal raw hd h0 (fun _ w => f w) fun _ _ _ _ => rfl
  have hS : expectedValue (Red.rem sd (swOf raw sd w0) w0) (fun w =>
      (checks.map fun ch => Pr[fun w' => ch.bad (wordsOf w'.sr raw).words w' | Red.rem sd' (swOf raw sd' w) w]).sum) =
      (checks.map fun ch => Pr[fun w => ch.bad (wordsOf w.sr raw).words w | Red.rem sd (swOf raw sd w0) w0]).sum := by
    induction checks with
    | nil => simp [expectedValue_def]
    | cons ch l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [expectedValue_add, ih, prob_eq_ev (Red.rem sd _ w0)]
      simp only [prob_eq_ev (Red.rem sd' _ _) fun w => ch.bad (wordsOf w.sr raw).words w]
      rw [reveal raw hd h0 (fun _ w => if ch.bad (wordsOf w.sr raw).words w then 1 else 0) fun _ _ _ _ => rfl]
  unfold pot
  rw [expectedValue_add, hS, key]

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

structure Inv (W : CWords) (st : DetSt) (c : QueryCache HashSpec) : Prop where
  alive : ∀ x ∈ st.sigs, AliveAt W x.2.2.pos
  seen : ∀ q, (c q).isSome → (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q
  /-- A query is recorded once. -/
  nodup : (st.checks.map fun ch => ch.2.2.1).Nodup

variable {raw : CtrTab} {W : CWords} {st : DetSt} {c : QueryCache HashSpec}

theorem Inv.sd (h : Inv W st c) : ∀ g ∈ st.sd, AliveAt W g.pos := fun g hg => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
  exact h.alive x hx
theorem Inv.consistent {w0 : Plant} (h : Inv (wordsOf w0.sr raw) st c) : SignedConsistent st.sd (swOf raw st.sd w0) := consistent_signed h.sd

/-- A call that needs no new record. -/
theorem Inv.ro (h : Inv W st c) {q : Query} (hq : (hMsgFrameM q).isSome ∨ ∃ ch ∈ st.checks, ch.2.2.1 = q) {y : BitVec 256 × QueryCache HashSpec}
    (hy : y ∈ support ((HashSpec.randomOracle q).run c)) : Inv W st y.2 := by
  refine ⟨h.alive, fun q' hq' => ?_, h.nodup⟩
  rcases S2795.Budgets.mem_support_ro q c y hy with ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at hq'; exact h.seen q' hq'
  · by_cases hqq : q' = q
    · rw [hqq]; exact hq
    · rw [e, QueryCache.cacheQuery_of_ne _ _ hqq] at hq'; exact h.seen q' hq'

/-- The search of the signer asks only the message hash, and finds digests on living routes. -/
theorem find_inv (t3 : Nat → Nat) (r0 : MRVal) (m : Message) : ∀ (fuel i : Nat) (c : QueryCache HashSpec), Inv W st c →
    ∀ x ∈ support ((simulateQ shared (findM t3 W r0 m fuel i)).run c), Inv W st x.2 ∧ ∀ y, x.1 = some y → AliveAt W y.2.pos
  | 0, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨h, fun _ e => by cases e⟩
  | fuel + 1, i, c, h, x, hx => by
    unfold findM at hx
    rw [simulateQ_bind, StateT.run_bind, run_hash, mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h' := h.ro (.inl (by rw [hMsgFrameM_wireHMsg]; rfl)) hy
    split at hx
    · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx
    · split_ifs at hx with ha
      · rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨h', fun _ e => by cases e; exact ha⟩
      · exact find_inv t3 r0 m fuel (i + 1) y.2 h' x hx

/-- The search of the signer uses the words only to ask which leaves are alive. -/
theorem find_congr (t3 : Nat → Nat) {W W' : CWords} (h : ∀ p, AliveAt W' p ↔ AliveAt W p) (r0 : MRVal) (m : Message) : ∀ fuel i, findM t3 W' r0 m fuel i = findM t3 W r0 m fuel i
  | 0, _ => rfl
  | fuel + 1, i => by
    unfold findM
    refine bind_congr fun a => ?_
    rcases decodeHMsgTarget t3 a with _ | g
    · exact find_congr t3 h r0 m fuel _
    · dsimp only
      rw [find_congr t3 h r0 m fuel]
      by_cases hg : AliveAt W g.pos
      · rw [if_pos hg, if_pos ((h _).2 hg)]
      · rw [if_neg hg, if_neg fun x => hg ((h _).1 x)]

/-! ### The bill -/

/-- Price of the recorded calls. -/
noncomputable def bill (l : List Check) : ℝ≥0∞ := (l.map fun ch => cE + cE * surcharge ch.1).sum

open Classical in
noncomputable def hit (w : Plant) (raw : CtrTab) (st : DetSt) : ℝ≥0∞ := if Struck w raw st then 1 else 0

theorem cost_ne_top (sd : List GoodDigest) : cE + cE * surcharge sd ≠ ⊤ := by
  have h : surcharge sd ≠ ⊤ := by
    unfold surcharge
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;> split_ifs <;> simp
  have hc : cE ≠ ⊤ := by unfold cE Security.ofQ; exact ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.2 ⟨hc, ENNReal.mul_ne_top hc h⟩

/-- Secrets given what is disclosed in the state `st`. -/
noncomputable abbrev hid (raw : CtrTab) (st : DetSt) (w0 : Plant) : ProbComp Plant := Red.rem st.sd (swOf raw st.sd w0) w0
noncomputable abbrev potS (raw : CtrTab) (st : DetSt) (w0 : Plant) : ℝ≥0∞ := pot raw st.sd (swOf raw st.sd w0) w0 st.checks

theorem seen_of_hid {w0 w : Plant} (h : w ∈ support (hid raw st w0)) : Seen st.sd (swOf raw st.sd w0) w0 w := mem_rem h

theorem stop_le (w0 : Plant) (hn : (st.checks.map fun ch => ch.2.2.1).Nodup) : expectedValue (hid raw st w0) (fun w => hit w raw st) + bill st.checks ≤
    potS raw st w0 + expectedValue (hid raw st w0) fun _ => bill st.checks := by
  classical
  rw [ev_fix]
  refine add_le_add ?_ le_rfl
  have := bad_le_pot (sd := st.sd) (sw := swOf raw st.sd w0) (w0 := w0) raw st.checks hn
  rw [prob_eq_ev] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; funext w; unfold hit; congr 1

/-- What is proved for the rest `D w` of a run. -/
def Paid {α : Type} (raw : CtrTab) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant) (D : Plant → OracleComp World (DetOut α)) : Prop :=
  expectedValue (hid raw st w0) (fun w => sh (D w) c fun x => hit w raw x.1.2) + bill st.checks ≤
    potS raw st w0 + expectedValue (hid raw st w0) fun w => sh (D w) c fun x => bill x.1.2.checks

theorem Paid.congr {α : Type} {w0 : Plant} {D D' : Plant → OracleComp World (DetOut α)} (h : Paid raw st c w0 D)
    (e : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → D' w = D w) : Paid raw st c w0 D' := by
  unfold Paid at h ⊢
  rw [ev_same (f := fun w => sh (D' w) c fun x => hit w raw x.1.2) _ fun w hw => by rw [e w (seen_of_hid hw)],
    ev_same (f := fun w => sh (D' w) c fun x => bill x.1.2.checks) _ fun w hw => by rw [e w (seen_of_hid hw)]]
  exact h

theorem paid_stop {α : Type} (w0 : Plant) (hn : (st.checks.map fun ch => ch.2.2.1).Nodup) (o : Option (α × Nat × Nat)) :
    Paid raw st c w0 fun _ => pure (o, st) := by
  unfold Paid; simp only [sh_pure]; exact stop_le w0 hn

theorem paid_coin {α : Type} {w0 : Plant} (i : unifSpec.Domain) {D : unifSpec.Range i → Plant → OracleComp World (DetOut α)}
    (h : ∀ x, Paid raw st c w0 (D x)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inl i)) : OracleComp World (unifSpec.Range i)) >>= fun x => D x w := by
  unfold Paid at h ⊢
  simp only [sh_bind, sh_coin]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  exact (ev_avg _ fun x _ => h x).trans (add_le_add (ev_fix _ _).le le_rfl)

/-- A fresh call that is recorded. -/
theorem paid_fresh {α : Type} {w0 : Plant} (hi : Inv (wordsOf w0.sr raw) st c) {q : Query} (hn : ∀ ch ∈ st.checks, ch.2.2.1 ≠ q) (hcq : c q = none)
    {D : BitVec 256 → Plant → OracleComp World (DetOut α)}
    (h : ∀ y, Paid raw { st with checks := (st.sd, swOf raw st.sd w0, q, y) :: st.checks } (c.cacheQuery q y) w0 (D y)) :
    Paid raw st c w0 fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y => D y w := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by rw [randomOracle.run_eq, hcq]
  unfold Paid at h ⊢
  simp only [sh_bind, sh_hash, hr, expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
  have h2 := pot_query (w0 := w0) raw (skipOk_signed w0.sr raw st.sd) hi.consistent st.checks q
  have hb : ∀ y, bill ((st.sd, swOf raw st.sd w0, q, y) :: st.checks) = cE + cE * surcharge st.sd + bill st.checks := fun y => by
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
theorem run_le (pm : MsgTab) (raw : CtrTab) {α : Type} (p : OracleComp (World + SigningSpec Sizes69) α) :
    ∀ (n s : Nat) (st : DetSt) (c : QueryCache HashSpec) (w0 : Plant), Inv (wordsOf w0.sr raw) st c → Paid raw st c w0 fun w => detRun w pm raw p n s st := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n s st c w0 hi; exact paid_stop w0 hi.nodup _
  | query_bind q k ih =>
    intro n s st c w0 hi
    have sws : ∀ w, Seen st.sd (swOf raw st.sd w0) w0 w → st.sw (wordsOf w.sr raw) = swOf raw st.sd w0 := fun w hw => signed_seen raw hi.sd hw
    rcases q with (i | q) | m
    · exact paid_coin i fun x => ih x n s st c w0 hi
    · cases n with
      | zero => simp only [detRun_hash_zero]; exact paid_stop w0 hi.nodup _
      | succ n =>
        simp only [detRun_hash]
        rcases ho : openAns w0 raw st.sd (swOf raw st.sd w0) q with _ | a
        swap
        · refine (ih a n s st c w0 hi).congr fun w hw => ?_
          unfold detCall; rw [sws w hw, openAns_seen hi.consistent hw, ho]; rfl
        refine Paid.congr (D := fun w => (liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= fun y =>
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
          unfold Paid
          simp only [sh_bind, sh_hash]
          rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
          refine (ev_avg (p := fun _ => potS raw st w0) _ fun y hy => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
          have hi' := hi.ro hq hy
          obtain ⟨e1, e2⟩ := hs y.1
          have := ih y.1 n s (st.record (wordsOf w0.sr raw) q y.1) y.2 w0 ⟨by rw [e1]; exact hi'.alive, by rw [e2]; exact hi'.seen, by rw [e2]; exact hi'.nodup⟩
          unfold Paid hid potS DetSt.sd at this
          rw [e1, e2] at this; exact this
        · push Not at hq
          obtain ⟨hm, hn⟩ := hq
          have hm : hMsgFrameM q = none := by simpa using hm
          refine paid_fresh hi hn ?_ fun y => ?_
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
      · simp only [detRun_sign_stop _ _ _ _ _ _ _ _ h0]; exact paid_stop w0 hi.nodup _
      push Not at h0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      refine Paid.congr (D := fun w => findM (l3CarryOf w0.sr) (wordsOf w0.sr raw) (rOfAnsM (pm m)) m M_FTS 0 >>= fun o =>
          detRun w pm raw (k (signDone w raw st m o).1) n s (signDone w raw st m o).2) ?_ fun w hw => by
            rw [detRun_sign]; unfold detSign
            rw [l3CarryOf_seen hw, find_congr _ (alive_seen raw hw)]; simp only [bind_assoc, pure_bind]
      unfold Paid
      simp only [sh_bind]
      unfold sh
      rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap (hid raw st w0)]
      refine (ev_avg (p := fun _ => potS raw st w0) _ fun x hx => ?_).trans (add_le_add (ev_fix _ _).le le_rfl)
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
          expectedValue ((simulateQ shared (detRun w pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st')).run c') fun x => F w x.1.2) =
          expectedValue (hid raw st w0) fun w => expectedValue (hid raw st' w) fun w2 =>
            sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2 := fun F =>
        (reveal raw hsd hi2.sd (fun w w2 => sh (detRun w2 pm raw (k (some (sigOf w (wordsOf w.sr raw) r g))) n s st') c' fun x => F w2 x.1.2)
          fun a b hA hab => by rw [sigOf_seen raw hab hg (hA g hg)]).symm
      have k1 := key fun w st => hit w raw st
      have k2 := key fun _ st => bill st.checks
      have h3 := ev_avg (hid raw st w0) fun w hw => ih (some (sigOf w (wordsOf w.sr raw) r g)) n s st' c' w
        ⟨fun x hx => (alive_seen raw (seen_of_hid hw) _).2 (hi2.alive x hx), hi2.seen, hi2.nodup⟩
      rw [← k1, ← k2, hck] at h3
      refine h3.trans (add_le_add (le_of_eq ?_) le_rfl)
      unfold potS; rw [hck]
      exact reveal_pot raw hsd hi2.sd _

end RunBill

open RunBill in
/-- **Lemma 11**: every recorded call is paid once, when it is made. -/
theorem struck_le (adv : Adversary Sizes69) (Q : Nat) : Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
    expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum := by
  classical
  rw [← expectedValue_ite_one]
  unfold detExp
  simp only [expectedValue_bind, expectedValue_pure]
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun pm => ?_
  rw [S2795.Red.Gen.ev_swap, S2795.Red.Gen.ev_swap ($ᵗ Plant)]
  refine expectedValue_mono _ fun raw => ?_
  have e : ∀ (w : Plant) (F : DetSt → ℝ≥0∞), expectedValue ((simulateQ shared (detGame w pm raw Q adv)).run' ∅) F =
      sh (detRun w pm raw (withVerify adv (pkRootOf (w.rt))) Q LIFETIME ⟨[], [], []⟩) ∅ fun x => F x.1.2 := fun w F => by
    unfold detGame sh
    rw [simulateQ_map, StateT.run'_eq, StateT.run_map, expectedValue_map, expectedValue_map]
  simp only [e]
  let st0 : DetSt := ⟨[], [], []⟩
  have e0 : ∀ w0, hid raw st0 w0 = Red.rem [] (fun _ => none) w0 := fun w0 => by unfold hid swOf; rw [show st0.sd = [] from rfl, signedWords_nil]
  have key : ∀ F : Plant → DetSt → ℝ≥0∞, expectedValue ($ᵗ Plant) (fun w =>
      sh (detRun w pm raw (withVerify adv (pkRootOf (w.rt))) Q LIFETIME st0) ∅ fun x => F w x.1.2) =
      expectedValue ($ᵗ Plant) fun w0 => expectedValue (hid raw st0 w0) fun w =>
        sh (detRun w pm raw (withVerify adv (pkRootOf (w0.rt))) Q LIFETIME st0) ∅ fun x => F w x.1.2 := fun F => by
    simp only [e0]
    exact (plant_rem (sd := []) (sw := fun _ => none) (fun w0 w => sh (detRun w pm raw (withVerify adv (pkRootOf (w0.rt))) Q LIFETIME st0) ∅ fun x => F w x.1.2)
      fun a b hab => by rw [hab.rt]).symm
  have k1 := key fun w st => hit w raw st
  have k2 := key fun _ st => bill st.checks
  refine (k1.le.trans (expectedValue_mono _ fun w0 => ?_)).trans k2.ge
  have h := run_le pm raw (withVerify adv (pkRootOf (w0.rt))) Q LIFETIME st0 ∅ w0 ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => by simp at h, List.nodup_nil⟩
  unfold Paid potS at h
  rw [show pot raw st0.sd (swOf raw st0.sd w0) w0 st0.checks = 0 by
    show (0 : ℝ≥0∞) + expectedValue _ (fun w => repPot w []) = 0
    simp only [PkE.repPot_nil, PkE.ev_const_rem, add_zero], zero_add] at h
  exact le_self_add.trans h

end ShrincsGolfCandidate.S2769.Red.PkJ
