import ShrincsGolfCandidate.Match.SmRun
import ShrincsGolfCandidate.Match.J3Lazy
import ShrincsGolfCandidate.S2795.RedProjRun

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J8.Shared (Opening checkMemo)
open scoped ENNReal

abbrev FSpec : OracleSpec ((ℕ ⊕ Query) ⊕ Message) := World + SigningSpec Sizes69
abbrev FibTab : Type := (MRVal × Message) × Option GoodDigest → BitVec 256
abbrev CCore := Core Salt Message GoodDigest
abbrev CState := St Salt Message GoodDigest
variable (ans : Opening)
abbrev Player := AdvY Salt Message GoodDigest Query

variable (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

/-- An open answer takes precedence over a previously recorded one. Only a miss reads the table. -/
noncomputable def hashY (st : DetSt) (q : Query) (next : BitVec 256 → DetSt → Player) : Player :=
  match hMsgFrameM q with
  | some (r, m) => .hq (ofR r) m fun o =>
    let y := fib ((r,m),o)
    next y (st.record (wordsOf w.vals w.sr raw) q y)
  | none => match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
    | some a => .other (next a st)
    | none => match checkMemo st q with
      | some a => .other (next a st)
      | none => .call q (flag st q) (price st q) fun y => next y (st.record (wordsOf w.vals w.sr raw) q y)

noncomputable def playerY {α : Type} : OracleComp FSpec α → ℕ → DetSt → Player :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => hashY ans w raw fib flag price st q fun y => next y i
    | .inr m, next => .sign m fun o =>
      let a := signDone w raw st m (o.map fun y => (toR y.1, y.2))
      next a.1 i a.2

end ShrincsGolfCandidate.J3

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open J3 (FibTab FSpec Player)
open S2795.Security.Proj (Tape)
open SpikeJ (play J pr_split)
open Shared (Opening checkMemo)
open J3 (lazyTree callStep playerY checkFlag CState)
open J4 (nS_ne_top)
open scoped ENNReal

open Shared (billed weight weight_le weight_nil valid_nil flagged_step)

variable (ans : Opening)

noncomputable abbrev pricedPlayerR1 (B : Plant → CtrTab → List Check → Prop)
    (adv : Adversary Sizes69) (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) : Player :=
  playerY ans w raw fib tp (checkFlag w raw (B w raw)) (priceR1 w) (withVerify adv w.pk) 0 ⟨[], [], []⟩

/-- Every lazy run of `playerY` for `billed` + `priceR1` satisfies `GoodW PkE.nS h`
with weight `weight w raw st.checks`. -/
theorem playerY_goodW_R1 (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    {α : Type} (p : OracleComp FSpec α) :
    ∀ i (st : DetSt) l s, Shared.Valid st.sd st.checks →
      GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (playerY ans w raw fib tp (checkFlag w raw (billed w raw)) (priceR1 w) p i st)
          l s) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro i st l s hv
    exact weight_le w raw st.checks
  | query_bind q k ih =>
    intro i st l s hv
    rcases q with (a | q) | m
    · exact ih _ (i + 1) st l s hv
    · change GoodW PkE.nS h (weight w raw st.checks)
        (lazyTree P flagH
          (J3.hashY ans w raw fib (checkFlag w raw (billed w raw)) (priceR1 w) st q
            (fun y => playerY ans w raw fib tp _ _ (k y) i)) l s)
      unfold J3.hashY
      cases hd : hMsgFrameM q with
      | some rm =>
        obtain ⟨r, m⟩ := rm
        simp only [lazyTree, J3.tree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · have hE_eq : expectedValue (hqStep P (ofR r) m s)
              (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) =
              (expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) *
              weight w raw st.checks := by
            rw [← expectedValue_mul_const]
            congr 1; funext res; cases flagH s res.2 <;> simp
          have hM_le : weight w raw st.checks ≤
              expectedValue (hqStep P (ofR r) m s)
                (fun res => if flagH s res.2 then (0 : ℝ≥0∞) else weight w raw st.checks) +
              (PkE.nS + h) * weight w raw st.checks := by
            rw [hE_eq, ← add_mul]
            calc weight w raw st.checks = 1 * weight w raw st.checks := (one_mul _).symm
              _ = ((expectedValue (hqStep P (ofR r) m s) fun res => if flagH s res.2 then (0 : ℝ≥0∞) else 1) +
                    Pr[fun res => flagH s res.2 = true | hqStep P (ofR r) m s]) * weight w raw st.checks := by
                  rw [pr_split]
              _ ≤ _ := mul_le_mul' (add_le_add le_rfl (hhq (ofR r) m s)) le_rfl
          exact step_scaled (weight_le w raw st.checks) hsv hh bot_le (by rw [zero_add]) hM_le
        · have hrec : (st.record (wordsOf w.vals w.sr raw) q (fib ((r, m), res.1))).checks = st.checks := by
            rw [DetSt.record,hd]
          rw [← hrec]
          exact ih _ i _ l res.2 (hv.record _ q _)
      | none =>
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a =>
          simp only [lazyTree, J3.tree]
          refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
            fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih a i st l s' hv⟩
          simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        | none =>
          cases hm : checkMemo st q with
          | some y =>
            simp only [lazyTree, J3.tree]
            refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
              fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun s' => ih y i st l s' hv⟩
            simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
            exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
          | none =>
            simp only [lazyTree, J3.tree]
            refine ⟨weight_le w raw st.checks, baseGuessR1_le_nS w st.checks st.sd q,
              fun res => weight w raw (st.record (wordsOf w.vals w.sr raw) q res.1).checks,
              fun res => weight_le w raw _, fun sv hsv => ?_, fun res => ih res.1 i _ l res.2 (hv.record _ q res.1)⟩
            have hcall : expectedValue (callStep P s ($ᵗ BitVec 256))
                (fun res => if checkFlag w raw (billed w raw) st q res.1 then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.vals w.sr raw) q res.1).checks) =
                expectedValue ($ᵗ BitVec 256)
                (fun y => if checkFlag w raw (billed w raw) st q y then (0 : ℝ≥0∞)
                  else weight w raw (st.record (wordsOf w.vals w.sr raw) q y).checks) := by
              simp only [callStep, expectedValue_bind, expectedValue_pure, ev_const]
            rw [hcall]
            exact flagged_step w raw hh hc st hv q hd hm sv hsv
    · cases l with
      | zero =>
        simp only [lazyTree]
        exact weight_le w raw st.checks
      | succ l =>
        simp only [lazyTree]
        refine ⟨weight_le w raw st.checks, bot_le, fun _ => weight w raw st.checks,
          fun _ => weight_le w raw st.checks, fun sv hsv => ?_, fun res => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ev_const]
          exact step_scaled (o := 0) (weight_le w raw st.checks) hsv hh bot_le (by simp) (by simp)
        · rw [← Shared.weight_sign w raw st m (res.1.map fun y => (toR y.1, y.2))]
          exact ih _ i _ l res.2 (hv.sign w raw m _)

theorem pricedPlayerR1_goodW (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l : ℕ) (s : CState) :
    GoodW PkE.nS h 1 (lazyTree P flagH
      (pricedPlayerR1 ans billed adv w raw fib tp) l s) := by
  have hg := playerY_goodW_R1 ans w raw fib tp P flagH hh hc hhq (withVerify adv w.pk)
    0 ⟨[], [], []⟩ l s (valid_nil _)
  rw [weight_nil] at hg
  exact hg

/-- Lazy survival with all output hits in the hazard and the R1 guess price. -/
theorem lazy_J_le_R1 (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
    (P : Prm Salt GoodDigest) (flagH : CState → CState → Bool) {h : ℝ≥0∞}
    (hh : h ≠ ⊤) (hc : cE ≤ PkE.nS + h)
    (hhq : ∀ r m s, Pr[fun p => flagH s p.2 = true | hqStep P r m s] ≤ PkE.nS + h)
    (adv : Adversary Sizes69) (l n : ℕ) (s : CState) :
    expectedValue (play (lazyTree P flagH
      (pricedPlayerR1 ans billed adv w raw fib tp) l s) n) J ≤
      PkE.nS * (n : ℝ≥0∞) + (1 - (1 - h) ^ n) := by
  exact lemmaSW_one PkE.nS h nS_ne_top _
    (pricedPlayerR1_goodW ans w raw fib tp P flagH hh hc hhq adv l s) n

end ShrincsGolfCandidate.J8
