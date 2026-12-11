import ShrincsGolfCandidate.S2795.RedProjGame
import ShrincsGolfCandidate.S2795.RedProjHalf
import ShrincsGolfCandidate.S2795.RedFail

/-!
# Lemma 12: the detached game against the digest game (`RedProjMain.lean`)

`PEnv` holds what is drawn before the digest game: secrets, counter tables, the other answers, answers for every digest, coins.
`digest_bill`: covered digests, a price `cE` for every recorded call, and the surcharge for half-known roots cost at most `keyCost`, up to
`2^-366`. `reduction_of`: the theorem `reduction` from lemma 10 (`RealLeDet`) and the bill of lemma 11 (`StruckBill`).
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore ind ind_of ind_of_not probEvent_eq_ev_ind)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO detBadH r97Cost detGame_eq_detGameO)
open scoped ENNReal

set_option exponentiation.threshold 1000

namespace Proj

structure PEnv where
  w : Plant
  raw : CtrTab
  g : Hash
  fib : FibTab
  tp : Tape

/-- The digest game of the key. -/
noncomputable def PEnv.P (e : PEnv) : Prm Salt GoodDigest := decPrm (dK e.w e.raw)
/-- The forger in it. -/
noncomputable def PEnv.A (adv : Adversary Sizes95) (e : PEnv) : Adv Salt Message GoodDigest := player e.w e.raw e.g e.fib e.tp (prog adv e.w) 0 ⟨[], [], []⟩

noncomputable def penv (D : Finset Query) (adv : Adversary Sizes95) : ProbComp PEnv := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let g ← tableDraw D
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  return ⟨w, raw, extend D ∅ g, fib, tp⟩

/-- **Failed leaves of the key.** -/
theorem failLaw_penv (D : Finset Query) (adv : Adversary Sizes95) : FailLaw (penv D adv) fun e => failsOf e.raw :=
  FailLaw.bind fun w => FailLaw.next failLaw_raw fun raw e he => by
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at he
    obtain ⟨g, -, fib, -, tp, -, rfl⟩ := he; rfl

/-- **`IsKey` for the real signer.** -/
theorem isKey_penv (e : PEnv) : IsKey (alive (failsOf e.raw)) e.P := isKey_decKey (l3CarryOf_lt e.w.vals) fun _ => mem_alive

theorem exists_union {X : Type} [Finite X] (f : X → Finset Query) : ∃ D : Finset Query, ∀ x, f x ⊆ D := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  exact ⟨Finset.univ.biUnion f, fun x => Finset.subset_biUnion_of_mem f (Finset.mem_univ x)⟩

/-- One set of queries for all keys. -/
theorem exists_domain (Q : ℕ) (adv : Adversary Sizes95) : ∃ D : Finset Query, ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D := by
  have := finite_wotsLeaf; have := finite_bitVec256; have : Finite Message := finite_bitVec256
  obtain ⟨D, h⟩ := exists_union fun x : Plant × MsgTab × CtrTab => footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  exact ⟨D, fun w pm raw => h (w, pm, raw)⟩

/-- **Projection.** If `F` of the detached game is at most `F'` of the digest game whenever the two runs are in step, then so are the means. -/
theorem proj {Q : ℕ} {adv : Adversary Sizes95} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D)
    (F : Plant → CtrTab → DetSt → ℝ≥0∞) (F' : Core Salt Message GoodDigest × ℕ → ℝ≥0∞) (hF' : ∀ c b n, F' ({ c with otherBad := b }, n) = F' (c, n))
    (hF : ∀ w pm raw T st c n, J w pm raw T st c → st.checks.length ≤ n → F w raw st ≤ F' (c, n)) :
    expectedValue (detExp Q adv) (fun x => F x.1 x.2.1 x.2.2) ≤ expectedValue (penv D adv) fun e => expectedValue (detGameO e.P (e.A adv) Q LIFETIME) F' := by
  unfold detExp penv
  simp only [expectedValue_bind, expectedValue_pure]
  refine expectedValue_mono _ fun w => ?_
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun raw => ?_
  simp only [fun pm => det_law w pm raw Q adv D (hD w pm raw)]
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun g => ?_
  rw [Gen.ev_swap]
  refine ev_le_support _ fun fib hfib => ?_
  simp only [PEnv.P, PEnv.A, game_law _ _ _ _ F' hF']
  simp only [Gen.ev_swap (ST (dK w raw)) (TS _)]
  rw [Gen.ev_swap]
  refine expectedValue_mono _ fun tp => expectedValue_mono _ fun pm => ev_le_support _ fun T hT => ?_
  have h1 := mergeH_hMsg (extend D ∅ g) fib T
  obtain ⟨j, hn⟩ := lock (pm := pm) (g := extend D ∅ g) tp (fun r m => by rw [h1]; exact dec_fib _ hfib hT r m) h1 (fun q hq => mergeH_other _ _ _ hq)
    (prog adv w) 0 Q LIFETIME ⟨[], [], []⟩ emptyCore J.empty
  exact hF _ _ _ _ _ _ _ j (hn.trans_eq (Nat.zero_add _))

/-! ### The bill -/

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · rw [ind_of_not hp]; exact bot_le

/-- **The digest bill of the detached game.** -/
theorem digest_bill {Q : ℕ} (hQ : Q ≤ 2 ^ 127) {adv : Adversary Sizes95} {D : Finset Query} (hD : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D) :
    Pr[fun x => HWin x.1 x.2.1 x.2.2 | detExp Q adv] + cE * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) +
        Q * (cE * expectedValue (detExp Q adv) fun x => surcharge x.2.2.sd) ≤
      expectedValue (penv D adv) (fun e => keyCost e.P (e.A adv) Q) + ofQ (1 / 2 ^ 366) := by
  have a1 := proj hD (fun w raw st => ind (HWin w raw st)) (fun p => ind (detBadH covL p.1)) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ j _ => ind_mono j.win
  have a2 := proj hD (fun _ _ st => (st.checks.length : ℝ≥0∞)) (fun p => (p.2 : ℝ≥0∞)) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ _ h => by exact_mod_cast h
  have a3 := proj hD (fun _ _ st => surcharge st.sd) (fun p => surcharge p.1.sd) (fun _ _ _ => rfl) fun _ _ _ _ _ _ _ j _ => surcharge_mono j.sd
  rw [probEvent_eq_ev_ind]
  refine (add_le_add (add_le_add a1 (mul_le_mul' le_rfl a2)) (mul_le_mul' le_rfl (mul_le_mul' le_rfl a3))).trans ?_
  rw [← R97.ev_const_mul, ← expectedValue_add, ← R97.ev_const_mul, ← R97.ev_const_mul, ← expectedValue_add,
    ← R97.ev_const (penv D adv) (ofQ (1 / 2 ^ 366)), ← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  have hG : ∀ f : Core Salt Message GoodDigest → ℝ≥0∞, expectedValue (detGameO e.P (e.A adv) Q LIFETIME) (fun p => f p.1) =
      expectedValue (R97.detGame e.P (e.A adv) Q LIFETIME) f := fun f => by
    rw [detGame_eq_detGameO]; simp only [expectedValue_bind, expectedValue_pure]
  rw [hG fun c => ind (detBadH covL c), hG fun c => surcharge c.sd, ← probEvent_eq_ev_ind]
  unfold keyCost r97Cost
  rw [add_assoc _ ((Q : ℝ≥0∞) * halfCost e.P)]
  exact add_le_add le_rfl (surcharge_total (isKey_penv e) (e.A adv) hQ)

/-- **Lemma 11, as it is used here**: each recorded call costs `cE`, and a surcharge once half a root or a whole root is known. -/
def StruckBill : Prop := ∀ (adv : Adversary Sizes95) (Q : ℕ), Q ≤ 2 ^ 127 → Pr[fun x => Struck x.1 x.2.1 x.2.2 | detExp Q adv] ≤
  cE * expectedValue (detExp Q adv) (fun x => (x.2.2.checks.length : ℝ≥0∞)) + Q * (cE * expectedValue (detExp Q adv) fun x => surcharge x.2.2.sd)

/-- **`reduction` from lemmas 10 and 11.** The signer cap may cost `2^-146`. -/
theorem reduction_of (h10 : RealLeDet (ofQ (1 / 2 ^ 146))) (h11 : StruckBill) (adv : Adversary Sizes95) (Q : Nat) (hQ : Q ≤ 2 ^ 127) :
    ∃ (Env : Type) (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest) (A : Env → Adv Salt Message GoodDigest),
      FailLaw σ fails ∧ (∀ e, IsKey (alive (fails e)) (P e)) ∧
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
        (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) := by
  obtain ⟨D, hD⟩ := exists_domain Q adv
  refine ⟨PEnv, penv D adv, fun e => failsOf e.raw, PEnv.P, PEnv.A adv, failLaw_penv D adv, isKey_penv, (h10 adv Q).trans ?_⟩
  have h1 : Pr[fun x => DetWin x.1 x.2.1 x.2.2 | detExp Q adv] ≤ expectedValue (penv D adv) (fun e => keyCost e.P (e.A adv) Q) + ofQ (1 / 2 ^ 366) := by
    refine (probEvent_or_le _ _ _).trans ?_
    rw [add_comm]
    refine (add_le_add le_rfl (h11 adv Q hQ)).trans ?_
    rw [← add_assoc]; exact digest_bill hQ hD
  have hB : BIAS = 1 + ofQ (1 / 2 ^ 80) := rfl
  have h2 : (1 + ofQ (1 / 2 ^ 80)) * ofQ (1 / 2 ^ 366) + ofQ (1 / 2 ^ 146) ≤ ofQ (1 / 2 ^ 145) := by
    have e1 : (1 : ℝ≥0∞) = ofQ 1 := by unfold ofQ; simp
    rw [e1, ← ofQ_add (by norm_num) (by positivity), ← ofQ_mul (by positivity), ← ofQ_add (by positivity) (by positivity)]
    exact ofQ_mono (by norm_num)
  rw [hB]
  refine (add_le_add (mul_le_mul' le_rfl h1) le_rfl).trans ?_
  rw [mul_add, add_assoc]
  exact add_le_add le_rfl h2

end Proj

end ShrincsGolfCandidate.S2795.Security
