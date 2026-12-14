import ShrincsGolfCandidate.Match.J7Early
import ShrincsGolfCandidate.Match.J4Cert

/-! A joint projection of the surviving price, output events, digest
events and half surcharge. The simulation laws do not mention prices. -/
namespace ShrincsGolfCandidate.J7
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899 Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape)
open S2795.Budgets (extend tableDraw)
open S2769.Security (cE covL ofQ halfCost IsKey alive FailLaw)
open J3 (CCore FibTab CState)
open J4 (Params DigestTable Signer Link runFixed markedCost erunY detGameY runY halfBadCharge
  tapeMean earlyMean)
open J8 (priceR1 guessSumR1 pricedPlayerR1)
open J8.Shared (Opening billed gameWith expWith)
open scoped ENNReal
noncomputable section

/-- Environment before drawing the independent non-message hash table. -/
structure Env where
  w : Plant
  raw : CtrTab
  fib : FibTab
  tp : Tape
  P : Params
  fails : Set (Fin 4 × Nat)
  key : IsKey (alive fails) P
  skip : ∀ s : CState, otherStep P s = pure s
  tabs : ProbComp DigestTable
  absorbs : Absorbs P tabs
  oracle : Hash → DigestTable → Hash
  sign : Hash → DigestTable → Signer

local notation "L" => ShrincsGolf.LIFETIME

def Env.finish (e : Env) (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ)
    (g : Hash) (z : DigestTable) :=
  runFixed ans e.w e.raw (e.oracle g z) (e.sign g z) e.tp (withVerify adv e.w.pk)
    0 Q L ⟨[],[],[]⟩

/-- Fixed-table law, with a relation witnessing agreement on digest
and signature transitions for supported draws. -/
structure Projection (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ)
    (D : Finset Query) (σ : ProbComp Env) : Prop where
  failures : FailLaw σ Env.fails
  law : ∀ F : Plant × CtrTab × DetSt → ℝ≥0∞, expectedValue (expWith ans Q adv) F =
    expectedValue σ fun e => expectedValue (tableDraw D) fun t =>
      expectedValue e.tabs fun z => F (e.w,e.raw,e.finish ans adv Q (extend D ∅ t) z)
  link : ∀ e ∈ support σ, ∀ t : D → BitVec 256, ∀ z ∈ support e.tabs, ∃ R,
    Link ans e.w e.raw e.fib e.P z (extend D ∅ t) (e.oracle (extend D ∅ t) z)
      (e.sign (extend D ∅ t) z) R

def Projects (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ) :=
  ∀ D : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (gameWith ans w pm raw Q adv) ⊆ D) →
    ∃ σ, Projection ans adv Q D σ

def accounted (x : Plant × CtrTab × DetSt) :=
  ind (billed x.1 x.2.1 x.2.2.checks ∨ HWin x.1 x.2.1 x.2.2) +
    guessSumR1 x.1 x.2.2.checks + (x.2.2.checks.map fun ch => halfBadCharge ch.1).sum

def priced (ans : Opening) (adv : Adversary Sizes69) (e : Env) :=
  pricedPlayerR1 ans billed adv e.w e.raw e.fib e.tp

def cost (Q : ℕ) (p : CCore × Bool × ℝ≥0∞) := markedCost p + Q * (cE * surcharge p.1.sd)

theorem projected {ans : Opening} (adv : Adversary Sizes69) (Q : ℕ) (e : Env)
    (g : Hash) (z : DigestTable) {R}
    (link : Link ans e.w e.raw e.fib e.P z g (e.oracle g z) (e.sign g z) R) :
    accounted (e.w,e.raw,e.finish ans adv Q g z) ≤
      cost Q (erunY e.P z.r0 z.T g (priced ans adv e) Q L emptyCore) := by
  let st := e.finish ans adv Q g z
  let p := erunY e.P z.r0 z.T g (priced ans adv e) Q L emptyCore
  obtain ⟨hb,hprice,hr⟩ := J4.checks_priced_R1 link e.tp (billed e.w e.raw)
    (withVerify adv e.w.pk) 0 Q L ⟨[],[],[]⟩ emptyCore (fun _ h => nomatch h) link.init
  have hp : guessSumR1 e.w st.checks = p.2.2 := by
    simp only [guessSumR1,zero_add] at hprice; exact hprice
  change ind (billed e.w e.raw st.checks ∨ HWin e.w e.raw st) + guessSumR1 e.w st.checks +
      (st.checks.map fun ch => halfBadCharge ch.1).sum ≤
    ind (p.2.1 = true ∨ detBadH covL p.1) + p.2.2 + Q * (cE * surcharge p.1.sd)
  refine add_le_add (add_le_add ?_ hp.le) ?_
  · by_cases h : billed e.w e.raw st.checks ∨ HWin e.w e.raw st
    · have h' : p.2.1 = true ∨ detBadH covL p.1 :=
        h.imp (fun x => (hb x).resolve_left (J8.Shared.billed_nil _ _)) (link.win hr)
      rw [ind_of h']; exact ind_le_one _
    · rw [ind_of_not h]; exact bot_le
  have kept : J4.Kept (0 + Q) st := J4.Kept.run ans e.w e.raw _ _ link.done e.tp
    (withVerify adv e.w.pk) 0 0 Q L _ ⟨le_rfl,fun _ h => nomatch h⟩
  have bound : ∀ ch ∈ st.checks, halfBadCharge ch.1 ≤ cE * surcharge p.1.sd := by
    intro ch hc
    exact (J4.halfBadCharge_le_surcharge ch.1).trans (mul_le_mul' le_rfl
      (J4.surcharge_mono fun d hd => link.signed hr d (kept.2 ch hc d hd)))
  refine (List.sum_le_card_nsmul _ (cE * surcharge p.1.sd) ?_).trans ?_
  swap
  · rw [List.length_map,nsmul_eq_mul]
    exact mul_le_mul' (Nat.cast_le.mpr (by simpa using kept.1)) le_rfl
  · intro x hx
    obtain ⟨ch,hc,rfl⟩ := List.mem_map.mp hx
    exact bound ch hc

theorem cost_mean (ans : Opening) (adv : Adversary Sizes69) (Q : ℕ)
    (hQ : Q ≤ 2^127) (e : Env) (g : Hash) :
    expectedValue (detGameY e.P g (priced ans adv e) Q L) (cost Q) ≤
      expectedValue (detGameY e.P g (priced ans adv e) Q L) markedCost +
        (Q * halfCost e.P + ofQ (1 / 2^366)) := by
  unfold cost; rw [expectedValue_add,ev_const_mul,ev_const_mul]
  refine add_le_add le_rfl ?_
  have h := J4.surcharge_total e.key (J3.toAdv g (priced ans adv e)) hQ
  unfold R97.detGame at h
  rw [← J4.runY_fst e.P g (priced ans adv e) Q L] at h
  simpa only [detGameY,expectedValue_bind,expectedValue_pure] using h

theorem projected_mean {ans : Opening} {adv : Adversary Sizes69} {Q : ℕ} (hQ : Q ≤ 2^127)
    {D : Finset Query} {σ : ProbComp Env} (h : Projection ans adv Q D σ) :
    expectedValue (expWith ans Q adv) accounted ≤
      expectedValue σ (fun e => expectedValue (tableDraw D) fun t =>
        expectedValue (detGameY e.P (extend D ∅ t) (priced ans adv e) Q L) markedCost) +
      (expectedValue σ (fun e => Q * halfCost e.P) + ofQ (1 / 2^366)) := by
  rw [h.law,← ev_const σ (ofQ (1 / 2^366)),← expectedValue_add,← expectedValue_add]
  refine expectedValue_mono_of_support fun e he => ?_
  rw [← ev_const (tableDraw D) ((Q : ℝ≥0∞) * halfCost e.P + ofQ (1 / 2^366)),← expectedValue_add]
  refine expectedValue_mono _ fun t => ?_
  refine le_trans ?_ (cost_mean ans adv Q hQ e (extend D ∅ t))
  rw [J4.game_law_Y e.P e.absorbs _ _ _ _ _ (by intros; rfl)]
  refine expectedValue_mono_of_support fun z hz => ?_
  obtain ⟨R,link⟩ := h.link e he t z hz
  exact projected adv Q e _ _ link

end
end ShrincsGolfCandidate.J7
