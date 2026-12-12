import ShrincsGolfCandidate.Match.SmEvents

namespace ShrincsGolfCandidate.J8.Shared

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2769.Security (cE)
open SpikeJ.Real (memo memo_none memo_some)
open J3 (checkFlag)
open scoped ENNReal
open Classical
noncomputable section

open PkJ.RunBill (sh sh_bind sh_hash sh_coin sh_pure ev_fix ev_avg Inv find_inv)
open Bgs4.Ext2899.R97 (ind)

/-- Use the minimum hazard and scale one. This form applies to a random
number of recorded checks and charges nothing for steps without a record. -/
theorem additive_step (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (q : Query) (hd : hMsgFrameM q = none) (hm : memo st q = none) :
    priceR1 w st q + weight w raw st.checks ≤
      cE + expectedValue ($ᵗ BitVec 256)
        (fun y => weight w raw (st.record (wordsOf w.sr raw) q y).checks) := by
  let h := cE - PkE.nS
  have he : PkE.nS + h = cE := add_tsub_cancel_of_le J4.nS_le_cE
  have hh : h ≠ ⊤ := ne_top_of_le_ne_top J4.cE_ne_top tsub_le_self
  have step := weight_step w raw hh he.ge st hv q hd hm 1 le_rfl
  rw [one_mul,one_mul] at step
  let a := weight w raw st.checks
  have ha : a ≤ a * (1 - h) + h := by
    calc a = a * 1 := (mul_one _).symm
      _ ≤ a * (1 - h + h) := mul_le_mul' le_rfl le_tsub_add
      _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' (weight_le ..))
  refine (add_le_add le_rfl ha).trans ?_
  rw [← add_assoc]
  refine (add_le_add step le_rfl).trans ?_
  rw [add_right_comm, he]

def spent (xs : List Check) := (xs.map fun _ => cE).sum
def result (w : Plant) (raw : CtrTab) (xs : List Check) :=
  ind (billed w raw xs) + guessSumR1 w xs

def Paid {α : Type} (w : Plant) (raw : CtrTab) (xs : List Check) (c : QueryCache HashSpec)
    (p : OracleComp World (DetOut α)) : Prop :=
  sh p c (fun x => result w raw x.1.2.checks) + (weight w raw xs + spent xs) ≤
    (1 + guessSumR1 w xs) + sh p c (fun x => spent x.1.2.checks)

theorem stop {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt) (hv : Valid st.sd st.checks)
    (c : QueryCache HashSpec) (o : Option (α × ℕ × ℕ)) :
    Paid w raw st.checks c (pure (o,st)) := by
  have h : ind (billed w raw st.checks) + weight w raw st.checks ≤ 1 := by
    unfold ind
    split_ifs with hb
    · rw [weight_zero w raw hv.consistent hb, add_zero]
    · rw [zero_add]; exact weight_le ..
  rw [Paid,sh_pure,sh_pure,result,← add_assoc,add_right_comm (ind _) (guessSumR1 _ _) (weight _ _ _)]
  exact add_le_add (add_le_add h le_rfl) le_rfl

private theorem settle {p a b e r f g : ℝ≥0∞} (hp : p ≠ ⊤)
    (step : p + a ≤ cE + e) (ih : f + (e + (cE + b)) ≤ 1 + (p + r) + g) :
    f + (a + b) ≤ 1 + r + g := by
  refine ENNReal.le_of_add_le_add_right hp ?_
  calc _ = f + ((p + a) + b) := by ac_rfl
    _ ≤ f + ((cE + e) + b) := add_le_add le_rfl (add_le_add step le_rfl)
    _ = f + (e + (cE + b)) := by ac_rfl
    _ ≤ _ := ih
    _ = _ := by ac_rfl

theorem fresh {α : Type} (w : Plant) (raw : CtrTab) (st : DetSt)
    (hv : Valid st.sd st.checks) (c : QueryCache HashSpec) (q : Query)
    (hd : hMsgFrameM q = none) (hm : memo st q = none) (hq : c q = none)
    (D : BitVec 256 → OracleComp World (DetOut α))
    (ih : ∀ y, Paid w raw (st.record (wordsOf w.sr raw) q y).checks (c.cacheQuery q y) (D y)) :
    Paid w raw st.checks c
      ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= D) := by
  have hr : (HashSpec.randomOracle q).run c = ($ᵗ BitVec 256) >>= fun y => pure (y, c.cacheQuery q y) := by
    rw [randomOracle.run_eq,hq]
  unfold Paid at ih ⊢
  simp only [sh_bind,sh_hash,hr,expectedValue_bind,expectedValue_pure]
  refine settle (ne_top_of_le_ne_top J4.nS_ne_top (baseGuessR1_le_nS w st.checks st.sd q))
    (additive_step w raw st hv q hd hm) ?_
  have hsp (y) : spent (st.record (wordsOf w.sr raw) q y).checks = cE + spent st.checks := by
    rw [record_fresh st _ hd hm]; rfl
  have hgs (y) : guessSumR1 w (st.record (wordsOf w.sr raw) q y).checks =
      priceR1 w st q + guessSumR1 w st.checks := by
    rw [record_fresh st _ hd hm, guessSumR1]; rfl
  simp only [hsp,hgs] at ih
  have h := expectedValue_mono ($ᵗ BitVec 256) ih
  simp only [expectedValue_add,ev_fix] at h
  exact h

end
end ShrincsGolfCandidate.J8.Shared
