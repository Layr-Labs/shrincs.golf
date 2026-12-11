import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJKey
import ShrincsGolfCandidate.Match.RedPkJMain

/-!
# Projection: the two games in step (`PkJProj.lean`)

`S2795/RedProjRun.lean`, `RedProjGame.lean` and the counting part of `RedProjSum.lean` at 2,769.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (cE covL IsKey keyCost halfCost FailLaw alive ofQ ofQ_add ofQ_mul ofQ_mono HalfBad RootBad histAt histAt_mono covL_mono tape)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Eager
open ShrincsGolfCandidate.S2795.Security (Salt)
open ShrincsGolfCandidate.S2795.Security.Proj (evalSPMF_bind_congr_support sampleFnD sampleFnD_absorb tab tab_absorb mem_support_tab swap2 HashAbsorbs absorbs_unique absorbs_tableDraw unifFiber
  mem_support_unifFiber unif_fiber_split_bind probEvent_unifFiber toR ofR toR_ofR ofR_toR ofR_injective lineG ofR_rAt r0Dist probOutput_r0Dist finMsg finR cnt cnt_eq cnt_congr
  prob_unifFiber sum_fst Tape coinOf tapeList coinLaw TS TS_absorb coinOf_update fixed_hash exists_union ind_mono)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Red (hMsgFrame hMsgFrame_wireHMsg wireHMsg_of_hMsgFrame finite_bitVec256)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv Core advSeen isHonestSig emptyCore initSt ev_congr_S)
open ShrincsGolfCandidate.S2795.Cost (detBadH detGameO)
open ShrincsGolfCandidate.S2795.Red (simulateQ_fixed_congr)

abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Sizes69

/-- The decoder of the key `w`, `raw`. -/
noncomputable abbrev dK (w : Plant) (raw : CtrTab) : BitVec 256 → Option GoodDigest := decKey (l3CarryOf w.sr) (wordsOf w.sr raw)

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab)

/-- `detCall` on the hash `H`. -/
noncomputable def callT (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => (a, st)
  | none => (H q, st.record (wordsOf w.sr raw) q (H q))

/-- `detSign` on the hash `H`. -/
noncomputable def signV (H : Hash) (st : DetSt) (m : Message) : Option Sig × DetSt :=
  signDone w raw st m ((firstV (fun i => dK w raw (H (wireHMsg (rAt (rOfAns (pm m)) i) m))) M_FTS 0).map fun y => (rAt (rOfAns (pm m)) y.1, y.2))

/-- `detRun` on the hash `H` and the coins `tp`: the state at the end. -/
noncomputable def runV (H : Hash) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → ℕ → ℕ → DetSt → DetSt :=
  OracleComp.construct (fun _ _ _ _ st => st) fun q _ next i rem srem st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) rem srem st
    | .inl (.inr q), next => match rem with
      | 0 => st
      | rem + 1 => next (callT w raw H st q).1 i rem srem (callT w raw H st q).2
    | .inr m, next => match rem, srem with
      | rem + 1, srem + 1 => next (signV w pm raw H st m).1 i rem srem (signV w pm raw H st m).2
      | _, _ => st

/-- **The forger in the digest game.** -/
noncomputable def player (g : Hash) (fib : FibTab) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → DetSt → Adv Salt Message GoodDigest :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => match hMsgFrame q with
      | some (r, m) => .hq (ofR r) m fun o => next (fib ((r, m), o)) i (st.record (wordsOf w.sr raw) q (fib ((r, m), o)))
      | none => .other (next (callT w raw g st q).1 i (callT w raw g st q).2)
    | .inr m, next => .sign m fun o => next (signDone w raw st m (o.map fun y => (toR y.1, y.2))).1 i (signDone w raw st m (o.map fun y => (toR y.1, y.2))).2
end

/-! ### States in step -/

theorem record_hMsg (W : CWords) (st : DetSt) {q : Query} {r : RVal} {m : Message} (h : hMsgFrame q = some (r, m)) (y : BitVec 256) :
    st.record W q y = { st with msgs := (r, m, y) :: st.msgs } := by unfold DetSt.record; rw [h]

theorem record_other (W : CWords) (st : DetSt) {q : Query} (h : hMsgFrame q = none) (y : BitVec 256) :
    (st.record W q y).sigs = st.sigs ∧ (st.record W q y).msgs = st.msgs ∧ (st.record W q y).checks.length ≤ st.checks.length + 1 := by
  unfold DetSt.record; rw [h]; dsimp only
  split_ifs
  · exact ⟨rfl, rfl, Nat.le_succ _⟩
  · exact ⟨rfl, rfl, le_rfl⟩

theorem callT_other (w : Plant) (raw : CtrTab) (H : Hash) (st : DetSt) {q : Query} (h : hMsgFrame q = none) :
    (callT w raw H st q).2.sigs = st.sigs ∧ (callT w raw H st q).2.msgs = st.msgs ∧ (callT w raw H st q).2.checks.length ≤ st.checks.length + 1 := by
  unfold callT
  cases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => exact ⟨rfl, rfl, Nat.le_succ _⟩
  | none => exact record_other _ st h _

/-- The two runs agree on what the forger saw and what was signed. -/
structure J (w : Plant) (pm : MsgTab) (raw : CtrTab) (T : DigTab) (st : DetSt) (c : Core Salt Message GoodDigest) : Prop where
  tinv : TInv (decPrm (dK w raw)) (r0Of pm) T c
  msgs : ∀ r m y, (r, m, y) ∈ st.msgs → dK w raw y = T (ofR r, m) ∧ ∀ g, T (ofR r, m) = some g → (ofR r, m, g) ∈ advSeen c ∨ IsSignedAt c m (ofR r)
  signed : ∀ m x, IsSignedAt c m x → ∃ g, (m, toR x, g) ∈ st.sigs
  sigs : ∀ x ∈ st.sigs, x.2.2 ∈ c.sd

section
variable {w : Plant} {pm : MsgTab} {raw : CtrTab} {T : DigTab}

theorem J.empty : J w pm raw T ⟨[], [], []⟩ emptyCore where
  tinv := tinv_empty _ _ _
  msgs _ _ _ h := by cases h
  signed m x h := by obtain ⟨g, h | ⟨k, h⟩⟩ := h <;> simp [emptyCore] at h
  sigs _ h := by cases h

/-- **A win of the detached game is one of the digest game.** -/
theorem J.win {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) (h : HWin w raw st) : detBadH covL c := by
  obtain ⟨⟨r, m, y⟩, he, g, hd, ha, hc, hn⟩ := h
  obtain ⟨h1, h2⟩ := j.msgs r m y he
  have hT : T (ofR r, m) = some g := h1.symm.trans (decKey_iff.2 ⟨hd, ha⟩)
  have hs : ¬ IsSignedAt c m (ofR r) := fun a => by
    obtain ⟨g', hg⟩ := j.signed m _ a
    rw [toR_ofR] at hg; exact hn _ hg ⟨rfl, rfl⟩
  refine ⟨(ofR r, m, g), (h2 g hT).resolve_right hs, fun ⟨k, a⟩ => hs ⟨g, ?_⟩, covL_mono _ _ g (fun x hx => ?_) hc⟩
  · exact a.symm.imp id fun a => ⟨k, a⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs

theorem J.sd {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) : ∀ y ∈ st.sd, y ∈ c.sd := fun x hx => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact j.sigs s hs

/-- One digest query. -/
theorem J.hash {st : DetSt} {c : Core Salt Message GoodDigest} (j : J w pm raw T st c) (r : RVal) (m : Message) (y : BitVec 256) (hy : dK w raw y = T (ofR r, m)) :
    (ehqLookup T (ofR r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1 = T (ofR r, m) ∧
      J w pm raw T { st with msgs := (r, m, y) :: st.msgs } (ehqLookup T (ofR r) m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  obtain ⟨q1, q2, q3, q4, q5⟩ := ehqLookup_props t1 (ofR r) m t2
  have G := t3.trans q3
  refine ⟨q1, q2, fun r' m' y' h => ?_, fun m' x h => j.signed m' x (t4 m' x (q4 m' x h)), fun x hx => G.sd _ (j.sigs x hx)⟩
  rcases List.mem_cons.1 h with h | h
  · cases h; exact ⟨hy, q5⟩
  · obtain ⟨a, b⟩ := j.msgs r' m' y' h
    exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩

/-- One signature: both signers stop at the same salt and digest. -/
theorem J.sign {H : Hash} (hH : ∀ r m, dK w raw (H (wireHMsg r m)) = T (ofR r, m)) {st : DetSt} {c : Core Salt Message GoodDigest}
    (j : J w pm raw T st c) (m : Message) :
    signDone w raw st m ((esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).1.map fun y => (toR y.1, y.2)) = signV w pm raw H st m ∧
      J w pm raw T (signV w pm raw H st m).2 (esignLookup T m (etouch (decPrm (dK w raw)) m (r0Of pm) T c)).2 := by
  obtain ⟨t1, t2, t3, t4⟩ := etouch_props (decPrm (dK w raw)) m (r0Of pm) T c j.tinv
  set c1 := etouch (decPrm (dK w raw)) m (r0Of pm) T c
  obtain ⟨q1, q2, q3, q4, q5⟩ := esignLookup_props t1 m t2
  have G := t3.trans q3
  have hh := t1.hon m t2
  rw [show (decPrm (dK w raw)).T = M_FTS from rfl] at hh
  have e1 : (esignLookup T m c1).1.map (fun y => (toR y.1, y.2)) =
      (firstV (fun i => dK w raw (H (wireHMsg (rAt (rOfAns (pm m)) i) m))) M_FTS 0).map fun y => (rAt (rOfAns (pm m)) y.1, y.2) := by
    rw [q1, hh, walk_first m (r0Of pm m) T M_FTS 0 _ fun p hp => absurd rfl hp, Option.map_map]
    have eL : ∀ i, (decPrm (dK w raw)).line (r0Of pm m) i = ofR (rAt (rOfAns (pm m)) i) := fun i => (ofR_rAt _ _).symm
    simp only [eL, ← hH]
    congr 1; funext y; simp only [Function.comp, toR_ofR]
  have e2 : signDone w raw st m ((esignLookup T m c1).1.map fun y => (toR y.1, y.2)) = signV w pm raw H st m := by rw [e1]; rfl
  refine ⟨e2, e2 ▸ ?_⟩
  cases ho : (esignLookup T m c1).1 with
  | none =>
    refine ⟨q2, fun r' m' y' h => ?_, fun m' x h => ?_, fun x hx => G.sd _ (j.sigs x hx)⟩
    · obtain ⟨a, b⟩ := j.msgs r' m' y' h
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · exact j.signed m' x (t4 m' x h)
      · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (ewalk_some_acc _ _ _ _ _ _ _ x (hh.symm.trans h))
        rw [q1, h, Option.bind_some, hg] at ho; cases ho
  | some y =>
    obtain ⟨x0, g0⟩ := y
    obtain ⟨a1, a2⟩ := q5 x0 g0 ho
    have hon : (c1.mst m).hon = some x0 := by
      rw [q1] at ho
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.1 ho
      obtain ⟨g, -, hy⟩ := Option.map_eq_some_iff.1 hy
      rw [hx, (Prod.mk.inj hy).1]
    change J w pm raw T (st.addSig (m, toR x0, g0)) _
    refine ⟨q2, fun r' m' y' h => ?_, fun m' x h => ?_, fun x hx => ?_⟩
    · rw [(addSig_rest _ _).1] at h
      obtain ⟨a, b⟩ := j.msgs r' m' y' h
      exact ⟨a, fun g hg => (b g hg).imp (G.seen _) (G.signed _ _)⟩
    · rcases q4 m' x h with h | ⟨rfl, h⟩
      · obtain ⟨g, hg⟩ := j.signed m' x (t4 m' x h)
        exact ⟨g, (addSig_mem _ _ _).2 (.inr hg)⟩
      · rw [hon] at h; obtain rfl := Option.some.inj h
        exact ⟨g0, (addSig_mem _ _ _).2 (.inl rfl)⟩
    · rcases (addSig_mem _ _ _).1 hx with rfl | hx
      · exact a2
      · exact G.sd _ (j.sigs x hx)

theorem signV_checks (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) (st : DetSt) (m : Message) : (signV w pm raw H st m).2.checks = st.checks := by
  unfold signV
  cases (firstV _ M_FTS 0).map _ with
  | none => rfl
  | some y => exact (addSig_rest _ _).2

/-- **Lock step.** `H` has the digest answers `fib` and `T`, and the other answers of `g`. -/
theorem lock {H g : Hash} {fib : FibTab} (tp : Tape) (hH : ∀ r m, dK w raw (H (wireHMsg r m)) = T (ofR r, m))
    (h1 : ∀ r m, H (wireHMsg r m) = fib ((r, m), T (ofR r, m))) (h2 : ∀ q, hMsgFrame q = none → H q = g q) {α : Type} (p : OracleComp FSpec α) :
    ∀ (i rem srem : ℕ) (st : DetSt) (c : Core Salt Message GoodDigest), J w pm raw T st c →
      J w pm raw T (runV w pm raw H tp p i rem srem st) (erun (decPrm (dK w raw)) (r0Of pm) T (player w raw g fib tp p i st) rem srem c).1 ∧
        (runV w pm raw H tp p i rem srem st).checks.length ≤
          st.checks.length + (erun (decPrm (dK w raw)) (r0Of pm) T (player w raw g fib tp p i st) rem srem c).2 := by
  induction p using OracleComp.inductionOn with
  | pure a => intro i rem srem st c j; exact ⟨j, Nat.le_refl _⟩
  | query_bind q k ih =>
    intro i rem srem st c j
    rcases q with (n | q) | m
    · exact ih (coinOf tp i n) (i + 1) rem srem st c j
    · have eP : player w raw g fib tp ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) i st =
          match hMsgFrame q with
          | some (r, m) => .hq (ofR r) m fun o => player w raw g fib tp (k (fib ((r, m), o))) i (st.record (wordsOf w.sr raw) q (fib ((r, m), o)))
          | none => .other (player w raw g fib tp (k (callT w raw g st q).1) i (callT w raw g st q).2) := rfl
      rw [eP]
      cases rem with
      | zero => cases hMsgFrame q <;> exact ⟨j, Nat.le_refl _⟩
      | succ rem =>
        have eR : runV w pm raw H tp ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) i (rem + 1) srem st =
          runV w pm raw H tp (k (callT w raw H st q).1) i rem srem (callT w raw H st q).2 := rfl
        rw [eR]
        cases hq : hMsgFrame q with
        | some a =>
          obtain ⟨r, m⟩ := a
          have eH : H q = fib ((r, m), T (ofR r, m)) := by rw [wireHMsg_of_hMsgFrame hq]; exact h1 r m
          have eC : callT w raw H st q = (fib ((r, m), T (ofR r, m)), { st with msgs := (r, m, fib ((r, m), T (ofR r, m))) :: st.msgs }) := by
            unfold callT; rw [openAns_hMsg hq]; dsimp only; rw [record_hMsg _ st hq, eH]
          obtain ⟨a1, a2⟩ := j.hash r m (fib ((r, m), T (ofR r, m))) (by rw [← h1]; exact hH r m)
          have := ih (fib ((r, m), T (ofR r, m))) i rem srem _ _ a2
          rw [eC]
          dsimp only [erun]
          rw [a1, record_hMsg _ st hq]
          exact this
        | none =>
          have eC : callT w raw H st q = callT w raw g st q := by unfold callT; rw [h2 q hq]
          obtain ⟨a1, a2, a3⟩ := callT_other w raw g st hq
          rw [eC]
          have := ih (callT w raw g st q).1 i rem srem (callT w raw g st q).2 c ⟨j.tinv, a2 ▸ j.msgs, a1 ▸ j.signed, a1 ▸ j.sigs⟩
          dsimp only [erun]
          exact ⟨this.1, by omega⟩
    · have eP : player w raw g fib tp ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) i st =
          .sign m fun o => player w raw g fib tp (k (signDone w raw st m (o.map fun y => (toR y.1, y.2))).1) i
            (signDone w raw st m (o.map fun y => (toR y.1, y.2))).2 := rfl
      rw [eP]
      cases rem with
      | zero => exact ⟨j, Nat.le_refl _⟩
      | succ rem => cases srem with
        | zero => exact ⟨j, Nat.le_refl _⟩
        | succ srem =>
          have eR : runV w pm raw H tp ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) i (rem + 1) (srem + 1) st =
            runV w pm raw H tp (k (signV w pm raw H st m).1) i rem srem (signV w pm raw H st m).2 := rfl
          obtain ⟨a1, a2⟩ := j.sign hH m
          have := ih (signV w pm raw H st m).1 i rem srem _ _ a2
          rw [eR]
          dsimp only [erun]
          rw [a1, ← signV_checks w pm raw H st m]
          exact this
end

/-- **The digest game on tables.** -/
theorem game_law (dec : BitVec 256 → Option GoodDigest) (A : Adv Salt Message GoodDigest) (Q L : ℕ) (F : Core Salt Message GoodDigest × ℕ → ℝ≥0∞)
    (hF : ∀ c b n, F ({ c with otherBad := b }, n) = F (c, n)) : expectedValue (detGameO (decPrm dec) A Q L) F =
      expectedValue ($ᵗ MsgTab) fun pm => expectedValue (ST dec) fun T => F (erun (decPrm dec) (r0Of pm) T A Q L emptyCore) := by
  have h := ev_congr_S (runO_eager (absorbs_SR dec) A Q L emptyCore F hF) id
  simp only [expectedValue_bind, expectedValue_pure, ext_empty, id] at h
  unfold detGameO
  simp only [expectedValue_bind, expectedValue_pure]
  refine h.trans ?_
  unfold SR
  simp only [expectedValue_bind, expectedValue_pure, R97.ev_const]

/-! ### Coins -/

/-- Number of coins, and of sides of a coin, that a program can use. -/
noncomputable def cb {α : Type} : OracleComp FSpec α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl (.inl n), next => max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => next x)
    | .inl (.inr _), next => Finset.univ.sup fun x : BitVec 256 => next x
    | .inr _, next => Finset.univ.sup fun x : Option (Bytes Sizes69.signature) => next x

theorem cb_coin {α : Type} (n : ℕ) (k : FSpec.Range (.inl (.inl n)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inl n))) : OracleComp FSpec _) >>= k) =
      max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => cb (k x)) := by simp [cb]
theorem cb_hash {α : Type} (q : Query) (k : FSpec.Range (.inl (.inr q)) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inl (.inr q))) : OracleComp FSpec _) >>= k) = Finset.univ.sup fun x : BitVec 256 => cb (k x) := by simp [cb]
theorem cb_sign {α : Type} (m : Message) (k : FSpec.Range (.inr m) → OracleComp FSpec α) :
    cb ((liftM (OracleSpec.query (spec := FSpec) (.inr m)) : OracleComp FSpec _) >>= k) =
      Finset.univ.sup fun x : Option (Bytes Sizes69.signature) => cb (k x) := by simp [cb]

section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash)

/-- Used coins do not matter. -/
theorem runV_congr {α : Type} (p : OracleComp FSpec α) : ∀ (i rem srem : ℕ) (st : DetSt) (tp tp' : Tape), (∀ j n, i ≤ j → tp (j, n) = tp' (j, n)) →
    runV w pm raw H tp p i rem srem st = runV w pm raw H tp' p i rem srem st := by
  induction p using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind q k ih =>
    intro i rem srem st tp tp' h
    rcases q with (n | q) | m
    · have hc : coinOf tp i n = coinOf tp' i n := Fin.ext (by unfold coinOf; dsimp only; rw [h i n le_rfl])
      change runV w pm raw H tp (k (coinOf tp i n)) (i + 1) rem srem st = runV w pm raw H tp' (k (coinOf tp' i n)) (i + 1) rem srem st
      rw [hc]; exact ih _ (i + 1) rem srem st tp tp' fun j n' hj => h j n' (by omega)
    · cases rem with
      | zero => rfl
      | succ rem => exact ih _ i rem srem _ tp tp' h
    · cases rem with
      | zero => rfl
      | succ rem => cases srem with
        | zero => rfl
        | succ srem => exact ih _ i rem srem _ tp tp' h

theorem fixed_detCall (st : DetSt) (q : Query) : simulateQ (fixed H) (detCall w raw st q) = pure (callT w raw H st q) := by
  unfold detCall callT
  cases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => rfl
  | none => dsimp only; rw [fixed_hash, simulateQ_pure]

theorem fixed_findM (t3 : Nat → Nat) (W : CWords) (r0 : RVal) (m : Message) : ∀ n i, simulateQ (fixed H) (findM t3 W r0 m n i) =
    pure ((firstV (fun i => decKey t3 W (H (wireHMsg (rAt r0 i) m))) n i).map fun y => (rAt r0 y.1, y.2))
  | 0, _ => rfl
  | n + 1, i => by
    classical
    rw [findM, fixed_hash, firstV]
    have ih := fixed_findM t3 W r0 m n (i + 1)
    cases hd : decodeHMsgTarget t3 (H (wireHMsg (rAt r0 i) m)) with
    | none =>
      have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = none := by unfold decKey; rw [hd]; rfl
      rw [e]; exact ih
    | some g =>
      by_cases ha : AliveAt W g.pos
      · have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = some g := decKey_iff.2 ⟨hd, ha⟩
        rw [e]; dsimp only; rw [if_pos ha]; rfl
      · have e : decKey t3 W (H (wireHMsg (rAt r0 i) m)) = none := by
          rw [Option.eq_none_iff_forall_ne_some]; intro g' h'
          obtain ⟨h1, h2⟩ := decKey_iff.1 h'
          rw [hd] at h1; exact ha (Option.some.inj h1 ▸ h2)
        rw [e]; dsimp only; rw [if_neg ha]; exact ih

theorem fixed_detSign (st : DetSt) (m : Message) : simulateQ (fixed H) (detSign w pm raw st m) = pure (signV w pm raw H st m) := by
  unfold detSign signV
  rw [simulateQ_bind, fixed_findM, pure_bind, simulateQ_pure]

/-- **The detached run draws its coins first.** -/
theorem detRun_tape (K : ℕ) {α : Type} (p : OracleComp FSpec α) : ∀ (i rem srem : ℕ) (st : DetSt), i + cb p ≤ K →
    𝒮[simulateQ (fixed H) (detRun w pm raw p rem srem st) >>= fun o => pure o.2] = 𝒮[TS K >>= fun tp => pure (runV w pm raw H tp p i rem srem st)] := by
  have const : ∀ st : DetSt, 𝒮[(pure st : ProbComp DetSt)] = 𝒮[TS K >>= fun _ => pure st] := fun st =>
    (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
  induction p using OracleComp.inductionOn with
  | pure a => intro i rem srem st _; rw [detRun_pure, simulateQ_pure, pure_bind]; exact const st
  | query_bind q k ih =>
    intro i rem srem st hK
    rcases q with (n | q) | m
    · rw [cb_coin] at hK
      have hk : ∀ x : Fin (n + 1), i + 1 + cb (k x) ≤ K := fun x => by
        have := Finset.le_sup (f := fun x : Fin (n + 1) => cb (k x)) (Finset.mem_univ x)
        omega
      refine Eq.trans (b := 𝒮[(query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun x => simulateQ (fixed H) (detRun w pm raw (k x) rem srem st) >>= fun o => pure o.2]) ?_ ?_
      · rw [detRun_coin]
        simp only [simulateQ_bind, simulateQ_spec_query, bind_assoc]; rfl
      · change _ = 𝒮[TS K >>= fun tp => pure (runV w pm raw H tp (k (coinOf tp i n)) (i + 1) rem srem st)]
        rw [← TS_absorb (i := i) (n := n) (by omega) (by omega)]
        unfold coinLaw
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
        apply evalSPMF_bind_congr'; intro x
        rw [ih x (i + 1) rem srem st (hk x)]
        apply evalSPMF_bind_congr'; intro tp
        rw [coinOf_update, runV_congr w pm raw H (k x) (i + 1) rem srem st (Function.update tp (i, n) x.val) tp fun j n' hj => ?_]
        rw [Function.update_of_ne fun h => by have := congrArg Prod.fst h; simp at this; omega]
    · rw [cb_hash] at hK
      have hk : ∀ u : BitVec 256, i + cb (k u) ≤ K := fun u => by
        have := Finset.le_sup (f := fun x : BitVec 256 => cb (k x)) (Finset.mem_univ u); omega
      cases rem with
      | zero => rw [detRun_hash_zero, simulateQ_pure, pure_bind]; exact const st
      | succ rem =>
        rw [detRun_hash, simulateQ_bind, fixed_detCall, pure_bind]
        exact ih _ i rem srem _ (hk _)
    · rw [cb_sign] at hK
      have hk : ∀ u : Option (Bytes Sizes69.signature), i + cb (k u) ≤ K := fun u => by
        have := Finset.le_sup (f := fun x : Option (Bytes Sizes69.signature) => cb (k x)) (Finset.mem_univ u); omega
      cases rem with
      | zero => rw [detRun_sign_stop _ _ _ _ _ _ _ _ (.inl rfl), simulateQ_pure, pure_bind]; exact const st
      | succ rem => cases srem with
        | zero => rw [detRun_sign_stop _ _ _ _ _ _ _ _ (.inr rfl), simulateQ_pure, pure_bind]; exact const st
        | succ srem =>
          rw [detRun_sign, simulateQ_bind, fixed_detSign, pure_bind]
          exact ih _ i rem srem _ (hk _)
end

/-! ### The detached game -/

/-- The forger with the verifier after it, for the key `w`. -/
noncomputable abbrev prog (adv : Adversary Sizes69) (w : Plant) : OracleComp FSpec Unit := withVerify adv (pkRootOf (w.rt))

/-- **The detached game on tables.** -/
theorem det_law (w : Plant) (pm : MsgTab) (raw : CtrTab) (Q : ℕ) (adv : Adversary Sizes69) (D : Finset Query) (hD : footprint (detGame w pm raw Q adv) ⊆ D)
    (F : DetSt → ℝ≥0∞) : expectedValue ((simulateQ shared (detGame w pm raw Q adv)).run' ∅) F =
      expectedValue (tableDraw D) fun g => expectedValue (SF (dK w raw)) fun fib => expectedValue (ST (dK w raw)) fun T =>
        expectedValue (TS (cb (prog adv w))) fun tp =>
          F (runV w pm raw (mergeH (extend D ∅ g) fib T) tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩) := by
  have h1 := shared_eager (detGame w pm raw Q adv) D hD ∅
  have h2 := hash_split (dK w raw) D (fun h => simulateQ (fixed h) (detGame w pm raw Q adv)) fun h h' e =>
    congrArg _ (simulateQ_fixed_congr _ fun q hq => e q (hD hq))
  have h3 : ∀ H, 𝒮[simulateQ (fixed H) (detGame w pm raw Q adv)] =
      𝒮[TS (cb (prog adv w)) >>= fun tp => pure (runV w pm raw H tp (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩)] := fun H => by
    rw [← detRun_tape w pm raw H _ (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ (by omega)]
    unfold detGame
    rw [simulateQ_map, map_eq_bind_pure_comp]; rfl
  rw [ev_congr_S (h1.trans h2)]
  simp only [expectedValue_bind, ev_congr_S (h3 _), expectedValue_pure]

/-- At most `n` recorded calls, each with digests that are still signed. -/
def Kept (n : ℕ) (st : DetSt) : Prop := st.checks.length ≤ n ∧ ∀ ch ∈ st.checks, ∀ y ∈ ch.1, y ∈ st.sd

theorem Kept.call {n : ℕ} {st : DetSt} (h : Kept n st) (w : Plant) (raw : CtrTab) (H : Hash) (q : Query) : Kept (n + 1) (callT w raw H st q).2 := by
  unfold callT
  cases openAns w raw st.sd (st.sw (wordsOf w.sr raw)) q with
  | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
  | none =>
    dsimp only; unfold DetSt.record
    cases hMsgFrame q with
    | some a => exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
    | none =>
      dsimp only; split_ifs
      · exact ⟨h.1.trans (Nat.le_succ _), h.2⟩
      · refine ⟨Nat.succ_le_succ h.1, fun ch hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact fun y hy => hy
        · exact h.2 ch hc

theorem Kept.sign {n : ℕ} {st : DetSt} (h : Kept n st) (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) (m : Message) : Kept n (signV w pm raw H st m).2 := by
  refine ⟨by rw [signV_checks]; exact h.1, fun ch hc y hy => ?_⟩
  rw [signV_checks] at hc
  have hy := h.2 ch hc y hy
  unfold signV
  cases (firstV _ M_FTS 0).map _ with
  | none => exact hy
  | some x =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map.2 ⟨s, (addSig_mem _ _ _).2 (.inr hs), rfl⟩

theorem Kept.run (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) (tp : Tape) {α : Type} (p : OracleComp FSpec α) :
    ∀ (n i rem srem : ℕ) (st : DetSt), Kept n st → Kept (n + rem) (runV w pm raw H tp p i rem srem st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro n i rem srem st h; exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
  | query_bind q k ih =>
    intro n i rem srem st h
    rcases q with (c | q) | m
    · exact ih _ n (i + 1) rem srem st h
    · cases rem with
      | zero => exact h
      | succ rem => rw [show n + (rem + 1) = n + 1 + rem by omega]; exact ih _ (n + 1) i rem srem _ (h.call w raw H q)
    · cases rem with
      | zero => exact h
      | succ rem =>
        have h' : ∀ {st}, Kept (n + rem) st → Kept (n + (rem + 1)) st := fun a => ⟨a.1.trans (by omega), a.2⟩
        cases srem with
        | zero => exact ⟨h.1.trans (Nat.le_add_right _ _), h.2⟩
        | succ srem => exact h' (ih _ n i rem srem _ (h.sign w pm raw H m))


end ShrincsGolfCandidate.S2769.Red.PkJ
