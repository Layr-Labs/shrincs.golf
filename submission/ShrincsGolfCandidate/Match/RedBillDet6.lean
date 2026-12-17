import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.RedPkFPrice
import ShrincsGolfCandidate.Match.J7Sec

/-! The guard rejection term is unconditional. The 63 draws at a
position split bijectively into 126 independent halves. A shortage
needs two rejected halves at the same position. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Security (cE ofQ ofQ_mul ofQ_nat ofQ_pow ofQ_pow_inv)
open scoped ENNReal

namespace Reject
open S2795.BudF (pr pr_prod pr_equiv pr_mono pr_false pr_or_le)
open PkE.D (Draw raw raw_lt raw_inj kept)
open S2795.Red (Gen.Free Gen.prob_unif Gen.prob_uniform)
attribute [local instance 10] Classical.propDecidable

abbrev HalfWord := Fin (2^128)
abbrev Row (n : Nat) := Fin n → HalfWord

theorem raw_len (a : Draw) : (raw a).length = 126 := by
  rw [raw,List.length_flatMap]
  simp only [PkE.D.split,List.length_cons,List.length_nil,List.map_const', List.length_ofFn,List.sum_replicate,nsmul_eq_mul]
  rfl

def halves (a : Draw) (i : Fin 126) : HalfWord :=
  ⟨(raw a).get (i.cast (raw_len a).symm),raw_lt a _ (List.get_mem ..)⟩

theorem recover (a : Draw) : List.ofFn (fun i => (halves a i).val) = raw a := by
  exact (List.ofFn_congr (raw_len a) (raw a).get).symm.trans (List.ofFn_get _)

theorem halves_bij : Function.Bijective halves := by
  have hinj : Function.Injective (fun f : Row 126 => List.ofFn fun i => (f i).val) := by
    intro f g h
    exact funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)
  constructor
  · intro a b h
    apply raw_inj
    exact (recover a).symm.trans ((congrArg (fun f : Row 126 => List.ofFn fun i => (f i).val) h).trans (recover b))
  · intro f
    let ds := List.ofFn fun i => (f i).val
    obtain ⟨a,ha⟩ := PkE.D.pack_raw (fun _ => 0) ds (by rw [raw_len,List.length_ofFn]) (by
      intro d hd; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd; exact (f i).isLt)
    exact ⟨a,hinj ((recover a).trans ha)⟩

def count {n : Nat} (a : Row n) :=
  (PkE.D.good (List.ofFn fun i => (a i).val)).length

def miss (x : HalfWord) : Prop := P_D ≤ x.val

theorem mass : pr miss ≤ (159 : ℝ≥0∞) / 2^128 := by
  let f : {x // miss x} → Fin 159 :=
    fun x => ⟨x.val.val - P_D,by have := x.val.isLt; unfold P_D; omega⟩
  have hi : Function.Injective f := by
    intro x y he
    have hx : P_D ≤ x.val.val := x.property
    have hy : P_D ≤ y.val.val := y.property
    have e := congrArg (fun z : Fin 159 => z.val) he
    change x.val.val - P_D = y.val.val - P_D at e
    exact Subtype.ext (Fin.ext (by omega))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hc
  rw [pr,← Fintype.card_subtype,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hc) _

theorem apart {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    pr (fun x : A × B => P x.1 ∧ Q x.2) = pr P * pr Q := by
  rw [pr,pr,pr,← Fintype.card_subtype,← Fintype.card_subtype,← Fintype.card_subtype]
  let e : {x : A × B // P x.1 ∧ Q x.2} ≃ {x // P x} × {x // Q x} :=
    ⟨fun x => (⟨_,x.property.1⟩,⟨_,x.property.2⟩),fun x => ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
  ring

def lost (k n : Nat) (a : Row n) : Prop := count a + k < n

theorem step (k n : Nat) :
    pr (lost k (n+1)) ≤ pr (lost k n) +
      pr miss * pr (fun a : Row n => count a + k < n+1) := by
  let e : HalfWord × Row n ≃ Row (n+1) := Fin.consEquiv (fun _ => HalfWord)
  rw [← pr_equiv e,← apart,← CapU.pr_part (Equiv.prodComm HalfWord (Row n)) (lost k n)]
  refine le_trans (pr_mono ?_) (pr_or_le _ _)
  rintro ⟨x,a⟩ h
  change lost k n a ∨ miss x ∧ count a + k < n + 1
  have he : count (e (x,a)) = if x.val < P_D then count a + 1 else count a := by
    simp [count,PkE.D.good,List.ofFn_succ,List.filter_cons,e]
    split <;> rfl
  rw [lost,he] at h
  split at h
  · exact .inl (by unfold lost; omega)
  · exact .inr ⟨by unfold miss; omega,h⟩

theorem bound (n : Nat) :
    pr (lost 0 n) ≤ n * pr miss ∧ pr (lost 1 n) ≤ n.choose 2 * pr miss ^ 2 := by
  induction n with
  | zero =>
    have he (k : Nat) : lost k 0 = fun _ => False := by funext a; simp [lost]
    rw [he,he,pr_false]; exact ⟨bot_le,bot_le⟩
  | succ n ih =>
    constructor
    · refine (step 0 n).trans ((add_le_add ih.1 (mul_le_mul' le_rfl (S2795.BudF.pr_le_one _))).trans_eq ?_)
      rw [mul_one,Nat.cast_succ,add_mul,one_mul]
    · have h : (fun a : Row n => count a + 1 < n + 1) = lost 0 n := by
        funext a; simp [lost]
      refine (step 1 n).trans ?_
      rw [h,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
      exact (add_le_add ih.2 (mul_le_mul' le_rfl ih.1)).trans_eq (by ring)

theorem row :
    Pr[fun a : Draw => (kept a).length < 125 | $ᵗ Draw] ≤
      (126 : Nat).choose 2 * ((159:ℝ≥0∞) / 2^128)^2 := by
  rw [CapU.pr_unif]
  let e := Equiv.ofBijective halves halves_bij
  have he : (fun a : Draw => (kept a).length < 125) = fun a => lost 1 126 (e a) := by
    funext a
    change ((kept a).length < 125) = (count (halves a) + 1 < 126)
    rw [count,recover,kept]; exact propext (by omega)
  rw [he,pr_equiv e]
  exact (bound _).2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ (by positivity) mass 2))

theorem position (p : PosN) :
    Pr[fun w => (J8.goodHalves w p).length < 125 | $ᵗ Plant] ≤
      (126 : Nat).choose 2 * ((159:ℝ≥0∞) / 2^128)^2 := by
  let put := fun (w : Plant) (a : Draw) => {w with draws := Function.update w.draws p a}
  have F : Gen.Free (fun _ : Plant => True) (fun w => w.draws p) put := by
    refine ⟨fun _ _ => Function.update_self ..,fun w a b => ?_,fun w => ?_,fun _ _ _ => trivial⟩
    · simp only [put,Function.update_idem]
    · simp only [put,Function.update_eq_self]
  refine le_trans (le_of_eq ?_) (F.prob_le ⟨Classical.arbitrary _,trivial⟩ row)
  rw [Gen.prob_uniform,Gen.prob_unif,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : Plant => trivial)]
  simp only [true_and]
  rfl

theorem any_position :
    Pr[fun w => ∃ p, (J8.goodHalves w p).length < 125 | $ᵗ Plant] ≤ ofQ J8.Extra.reject := by
  let P := fun (k : Nat) (w : Plant) => ∃ h : k < 2^37, (J8.goodHalves w ⟨k,h⟩).length < 125
  refine ((probEvent_mono fun w _ hw => ?_).trans
    (Bgs4.Ext2899.R97.probEvent_exists_range_le' ($ᵗ Plant) P (2^37))).trans ?_
  · obtain ⟨p,hp⟩ := hw; exact ⟨p.val,p.isLt,p.isLt,hp⟩
  refine (Finset.sum_le_card_nsmul _ _ ((126 : Nat).choose 2 * ((159:ℝ≥0∞) / 2^128)^2)
    (fun k hk => (probEvent_mono fun _ _ h => h.choose_spec).trans
      (position ⟨k,Finset.mem_range.mp hk⟩))).trans_eq ?_
  rw [Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have e : J8.Extra.reject = 2^37 * ((↑((126 : Nat).choose 2) : ℚ) *
      ((↑(159 : Nat) : ℚ) * (1 / 2^128))^2) := by decide +kernel
  rw [e,ofQ_mul (by positivity),ofQ_pow,ofQ_mul (by positivity),ofQ_nat,pow_two,
    pow_two,ofQ_mul (by positivity),ofQ_mul (by positivity),ofQ_nat,ofQ_pow_inv,
    div_eq_mul_inv]
  rw [Nat.cast_ofNat]

open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind ev_const)

theorem game (adv : Adversary Sizes69) (Q : Nat) :
    Pr[fun x => ∃ p, (J8.goodHalves x.1 p).length < 125 | detExp Q adv] ≤
      ofQ J8.Extra.reject := by
  refine le_trans (le_of_eq ?_) any_position
  rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,detExp]
  simp only [expectedValue_bind,expectedValue_pure,ev_const]

end Reject

open J8.Extra

/-- Only the disclosure term needs the stopped signer. -/
def manyPoints (_w : Plant) (ch : Check) : Prop :=
  ∃ p o l st xs, frame ch.2.2.1 = some (.bgsGuard p o l st,xs) ∧ st.val = 0 ∧
    125 ≤ (PkE.guardPoints ch.1 p).card

theorem seed_replay (adv : Adversary Sizes69) (Q : Nat) (tail : ℝ≥0∞)
    (hd : Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + tail) :
    Pr[first J8.seedTail | detExp Q adv] ≤ ofQ reject + ofQ disclosure + tail := by
  rw [add_assoc]
  refine le_trans ?_ ((probEvent_or_le _ _ _).trans (add_le_add (Reject.game adv Q) hd))
  apply probEvent_mono
  rintro x _ ⟨hb,hr,l,ch,r,e,ha,hg,p,o,i,st,xs,hf,hs,hm|hm⟩
  · exact .inl ⟨p,hm⟩
  · exact .inr ⟨hb,hr,l,ch,r,e,ha,hg,p,o,i,st,xs,hf,hs,hm⟩

theorem seed_noSign (adv : Adversary Sizes69) (Q : Nat) :
    Pr[first J8.seedTail | detExp Q (J6.noSignAdv adv)] ≤ ofQ reject + ofQ disclosure + 0 := by
  apply seed_replay
  rw [probEvent_eq_zero_iff.mpr fun x hx he => ?_]
  · exact bot_le
  obtain ⟨_,hs,_⟩ := J6.detExp_noSign_inv openAns adv Q hx
  obtain ⟨_,_,l,ch,r,e,_,_,p,_,_,_,_,_,_,hm⟩ := he
  rw [hs ch (by rw [e]; simp)] at hm
  simp [PkE.guardPoints,PkE.reveals] at hm

/-- The two remaining physical replay estimates are the same in both ranges. -/
structure PairReplay (adv : Adversary Sizes69) (Q : Nat) : Prop where
  joint : Pr[fun r => first J8.bothHidden r ∨ first J8.unpublished r | detExp Q adv] ≤
    Q * ofQ J8.Extra.pairs + Q * ofQ top

section
variable {adv : Adversary Sizes69} {Q : Nat} {tail : ℝ≥0∞}

theorem PairReplay.noSign (hp : PairReplay (J6.noSignAdv adv) Q) :
    Replay openAns (J6.noSignAdv adv) Q 0 :=
  ⟨hp.joint,seed_noSign adv Q⟩

theorem PairReplay.full (hp : PairReplay adv Q)
    (hd : Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + tail) :
    Replay openAns adv Q tail :=
  ⟨hp.joint,seed_replay adv Q tail hd⟩

noncomputable def strikeExcess (adv : Adversary Sizes69) (Q : Nat) : ℝ≥0∞ :=
  Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨
    SynHit x.1 x.2.2.checks | detExp Q adv] -
    expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch => cE + cE * surcharge ch.1).sum

/-- All static and HT guesses are discharged. Only the private F guard
law is still needed for a regular check. -/
theorem guesses_guard (guard : PkF.GuardBound) : J8.GuessLaws := by
  let _ : Finite Site := PkACD.finite_site
  let _ : Fintype Site := Fintype.ofFinite _
  exact PkF.guess_laws PkF.HT.Trace.fresh guard

variable (guard : PkF.GuardBound) (replay : Replay openAns adv Q tail)
include guard replay

theorem struck_le :
    Pr[fun x => (Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨
      SynHit x.1 x.2.2.checks | detExp Q adv] ≤
    (expectedValue (detExp Q adv) fun x => (x.2.2.checks.map fun ch =>
      cE + cE * surcharge ch.1).sum) + (charge Q + tail) :=
  J8.additive_strikes_R1 J8.R1.openView (guesses_guard guard) replay

theorem strikeExcess_le : strikeExcess adv Q ≤ charge Q + tail :=
  tsub_le_iff_left.mpr (struck_le guard replay)

theorem det_bill :
    Pr[J8.strike | detExp Q adv] ≤ expectedValue (detExp Q adv) J7.accounted + (charge Q + tail) :=
  J8.split_bill J8.R1.openView (guesses_guard guard) replay

end
end ShrincsGolfCandidate.S2769.Red
