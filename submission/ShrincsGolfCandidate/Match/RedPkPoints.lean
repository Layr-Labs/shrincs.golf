import ShrincsGolfCandidate.Match.RedPkJBill
import ShrincsGolfCandidate.Match.RedPkFReset
import ShrincsGolfCandidate.Match.RedBillDet9
import ShrincsGolfCandidate.Match.J9Table92

/-! Inlined from `ShrincsGolfCandidate.Match.RedBillDet10` (entry-count cut, TOP-C). -/
section
/-! Assemble the detached simulation at the two budget ranges. The small
range pays no disclosure tail. The larger range uses both tier tails and
the checked Salt92 windows. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN Q_MIN ofQ)
open ShrincsGolfCandidate.S2795.Transfer
open J8.Extra (first disclosure)
open scoped ENNReal

section
variable
  (guard : PkF.GuardBound)
  (game_le : GameBound)
  (smallPairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_KEYGEN ≤ Q → Q < Q_MIN →
    PairReplay (J6.noSignAdv adv) Q)
  (largePairs : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    PairReplay adv Q)
  (points : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + J7.tierTail)
  (projects : ∀ (adv : Adversary Sizes69) (Q : Nat), Q_MIN ≤ Q → Q ≤ 2^127 →
    J7.Projects openAns adv Q)

include smallPairs in
theorem small_replay (adv : Adversary Sizes69) (Q : Nat) (hl : Q_KEYGEN ≤ Q) (hh : Q < Q_MIN) :
    J8.Extra.Replay openAns (J6.noSignAdv adv) Q 0 :=
  (smallPairs adv Q hl hh).noSign

include largePairs points in
theorem large_replay (adv : Adversary Sizes69) (Q : Nat) (hl : Q_MIN ≤ Q) (hh : Q ≤ 2^127) :
    J8.Extra.Replay openAns adv Q J7.tierTail :=
  (largePairs adv Q hl hh).full (points adv Q hl hh)

include guard game_le smallPairs

theorem small_bound (adv : Adversary Sizes69) (Q : Nat) (hq : Q < Q_MIN) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤ (Q : ℝ≥0∞) / 2^127 := by
  by_cases h : Q_KEYGEN ≤ Q
  · exact J6.security_below_two_keygen openAns J8.R1.openView (guesses_guard guard)
      (small_replay smallPairs) (reduction game_le) adv Q h hq
  · rw [security_below_keygen adv Q (lt_of_not_ge h)]
    exact bot_le

include largePairs points projects

theorem simulation : J7.Simulation :=
  ⟨guesses_guard guard, reduction game_le, small_replay smallPairs,
    large_replay largePairs points, projects⟩

theorem ideal_secure_of_bounds : IdealSecure (sizes := Sizes69) idealProgram :=
  J8.ideal_secure_j8 (simulation guard game_le smallPairs largePairs points projects)
    (J9.capOf J9.Salt92.windows) J9.winBillJ9

end
end ShrincsGolfCandidate.S2769.Red
end


/-! Each disclosed Newton point requires a signature at its position.
Count distinct points before passing to the signed digest tape. The
125th factorial moment bounds the load of that tape at any position. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2795.Budgets (extend tableDraw)
open S2769 S2769.Scheme
open S2769.Security (Q_MIN ofQ ofQ_nat ofQ_mul ofQ_mono IsKey alive tape)
open J7 (Env Projection priced)
open J8.Extra (first disclosure)
open scoped ENNReal

set_option maxRecDepth 4096
namespace Disclosure

def crowded (sd : List GoodDigest) := ∃ p, 125 ≤ (PkE.guardPoints sd p).card

theorem mono (a b : List GoodDigest) (h : ∀ g ∈ a, g ∈ b) : crowded a → crowded b := by
  rintro ⟨p,hp⟩
  refine ⟨p,hp.trans (Finset.card_le_card ?_)⟩
  intro i hi
  simp only [PkE.guardPoints,PkE.reveals,List.mem_toFinset,List.mem_map,List.mem_filter] at hi ⊢
  obtain ⟨g,⟨hg,hr⟩,e⟩ := hi
  exact ⟨g,⟨h g hg,hr⟩,e⟩

open KeyW.Cen (chs rr law rr_le)

theorem load (sd : List GoodDigest) (p : PosN) (q : HTPos) (hp : q.nat = p.val) :
    (PkE.reveals sd p).length ≤ (chs q sd).length := by
  induction sd with
  | nil => exact le_rfl
  | cons g sd ih =>
    unfold PkE.reveals chs at *
    rw [List.filter_cons,S2795.Cen.at1_cons]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      have he := PkE.nat_inj (h.1.trans hp.symm)
      rw [if_pos he,List.length_cons,List.length_cons]
      exact Nat.succ_le_succ ih
    · split
      · exact ih.trans (Nat.le_succ _)
      · exact ih

theorem position_of_crowded (sd : List GoodDigest) (h : crowded sd) :
    ∃ q : HTPos, 125 ≤ (chs q sd).length := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨g,_,hg,_⟩ := PkE.point_signed (Finset.card_pos.mp (by omega : 0 < (PkE.guardPoints sd p).card))
  exact ⟨g.pos,(le_trans hp (le_trans (PkE.points_le sd p) (load sd p g.pos hg)))⟩

def rate : ℚ := 36 / (Match2769.Zw : ℚ)
def perPosition : ℚ := ((Match2769.LD : ℚ)^125 / (Nat.factorial 125 : ℚ)) * rate^125

theorem single {S : Finset HTPos} {P : J4.Params} (hP : IsKey S P)
    (hS : Match2769.Zw ≤ wgt S) (p : HTPos) :
    Pr[fun t => 125 ≤ (chs p t).length | tape P] ≤ ofQ perPosition := by
  have hpos : 0 < Match2769.Zw := by decide
  have hr : rr S p ≤ ofQ rate := by
    refine (rr_le (y := 2) (by decide) hS p).trans (ofQ_mono ?_)
    rw [KeyW.Cen.slot_sh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast KeyW.Half.slot_le p) (by positivity)
  have hc : ((Match2769.LD.choose 125 : Nat) : ℚ) ≤
      (Match2769.LD : ℚ)^125 / (Nat.factorial 125 : ℚ) := Nat.choose_le_pow_div _ _
  have hp : ofQ (rate ^ 125) = ofQ rate ^ 125 := by
    unfold ofQ; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast (show 0 ≤ rate by unfold rate; positivity))]
  rw [probEvent_eq_ev_ind,perPosition,ofQ_mul (by positivity),hp]
  refine le_trans ?_ (((law hP (hpos.trans_le hS)).ge_load p Match2769.LD 125).trans ?_)
  · apply expectedValue_mono
    intro t; unfold ind chs; split_ifs <;> exact le_rfl
  exact mul_le_mul' ((ofQ_nat _).symm.le.trans (ofQ_mono hc)) (pow_le_pow_left' hr _)

theorem union_all {A I : Type} [Fintype I] (σ : ProbComp A) (E : I → A → Prop)
    (k : Nat) (b : ℝ≥0∞) (hk : Fintype.card I ≤ k) (h : ∀ i, Pr[E i | σ] ≤ b) :
    Pr[fun t => ∃ i, E i t | σ] ≤ k * b := by
  refine (probEvent_mono ?_).trans (CodeW.Half.un σ Finset.univ E k b
    (by rw [Finset.card_univ]; exact hk) fun i _ => h i)
  rintro t _ ⟨i,hi⟩
  exact ⟨i,Finset.mem_univ i,hi⟩

theorem on_tape {S : Finset HTPos} {P : J4.Params} (hP : IsKey S P)
    (hS : Match2769.Zw ≤ wgt S) : Pr[crowded | tape P] ≤ ofQ disclosure := by
  have hc : Fintype.card HTPos ≤ 107139301376 := by
    rw [Fintype.card_congr htPosEquiv]
    simp only [Fintype.card_prod,Fintype.card_fin]
    decide
  have e : disclosure = (↑(107139301376 : Nat) : ℚ) * perPosition := by decide +kernel
  rw [e,ofQ_mul (by positivity),ofQ_nat]
  exact (probEvent_mono fun t _ => position_of_crowded t).trans
    (union_all _ _ _ _ hc fun p => single hP hS p)

local notation "L" => ShrincsGolf.LIFETIME

theorem recorded (adv : Adversary Sizes69) (Q : ℕ) (e : Env) (g : Hash) (z : J4.DigestTable) {R}
    (link : J4.Link openAns e.w e.raw e.fib e.P z g (e.oracle g z) (e.sign g z) R)
    (h : first manyPoints (e.w,e.raw,e.finish openAns adv Q g z)) :
    crowded (J4.erunY e.P z.r0 z.T g (priced openAns adv e) Q L emptyCore).1.sd := by
  obtain ⟨_,_,hr⟩ := J4.checks_priced_R1 link e.tp (J8.Shared.billed e.w e.raw)
    (withVerify adv e.w.pk) 0 Q L ⟨[],[],[]⟩ emptyCore (fun _ h => nomatch h) link.init
  have kept : J4.Kept (0 + Q) (e.finish openAns adv Q g z) :=
    J4.Kept.run openAns e.w e.raw _ _ link.done e.tp
      (withVerify adv e.w.pk) 0 0 Q L _ ⟨le_rfl,fun _ h => nomatch h⟩
  obtain ⟨_,_,l,ch,r,he,_,_,p,_,_,_,_,_,_,hc⟩ := h
  have hm : ch ∈ (e.finish openAns adv Q g z).checks := by
    change (e.finish openAns adv Q g z).checks = _ at he
    rw [he]; exact List.mem_append_right _ List.mem_cons_self
  exact mono ch.1 _ (fun d hd => link.signed hr d (kept.2 ch hm d hd)) ⟨p,hc⟩

noncomputable def flag (x : J3.CCore × Bool × ℝ≥0∞) := ind (crowded x.1.sd)

theorem game (adv : Adversary Sizes69) {Q : ℕ} (hQ : Q ≤ 2^127) (e : Env) (g : Hash) :
    expectedValue (J4.detGameY e.P g (priced openAns adv e) Q L) flag ≤
      Pr[crowded | tape e.P] + ofQ (1 / 2^367) := by
  have h := (J4.signed_le_tape (P := e.P) crowded mono
    (J3.toAdv g (priced openAns adv e)) Q).trans
      (add_le_add le_rfl (J4.early_tail e.key _ hQ))
  rw [probEvent_eq_ev_ind] at h
  unfold Bgs4.Ext2899.R97.detGame at h
  rw [← J4.runY_fst e.P g (priced openAns adv e) Q S2795.LIFETIME] at h
  simpa only [J4.detGameY,flag,expectedValue_bind,expectedValue_pure] using! h

theorem projected {adv : Adversary Sizes69} {Q : ℕ} (hQ : Q ≤ 2^127)
    {D : Finset Query} {σ : ProbComp Env} (h : Projection openAns adv Q D σ) :
    Pr[first manyPoints | detExp Q adv] ≤
      expectedValue σ (fun e => Pr[crowded | tape e.P]) + ofQ (1 / 2^367) := by
  rw [← J3.expWith_openAns,probEvent_eq_ev_ind,h.law,
    ← ev_const σ (ofQ (1 / 2^367)),← expectedValue_add]
  refine expectedValue_mono_of_support fun e he => ?_
  rw [← ev_const (tableDraw D) (Pr[crowded | tape e.P] + ofQ (1 / 2^367))]
  refine expectedValue_mono _ fun t => le_trans ?_ (game adv hQ e (extend D ∅ t))
  rw [J4.game_law_Y e.P e.absorbs _ _ _ _ _ (by intros; rfl)]
  refine expectedValue_mono_of_support fun z hz => ?_
  obtain ⟨R,link⟩ := h.link e he t z hz
  by_cases hit : first manyPoints (e.w,e.raw,e.finish openAns adv Q (extend D ∅ t) z)
  · unfold flag
    rw [ind_of (recorded adv Q e _ _ link hit)]; exact ind_le_one _
  · rw [ind_of_not hit]; exact bot_le

theorem average {σ : ProbComp Env} (h : S2769.Security.FailLaw σ Env.fails) :
    expectedValue σ (fun e => Pr[crowded | tape e.P]) ≤ ofQ disclosure + ofQ (1 / 2^160) := by
  refine le_trans ?_ (add_le_add le_rfl (KeyW.Security.alive_tail σ Env.fails h).2)
  rw [probEvent_eq_ev_ind,← ev_const σ (ofQ disclosure),← expectedValue_add]
  refine expectedValue_mono _ fun e => ?_
  by_cases bad : wgt (alive e.fails) < Match2769.Zw
  · rw [ind_of bad]
    exact probEvent_le_one.trans le_add_self
  · exact (on_tape e.key (le_of_not_gt bad)).trans le_self_add

end Disclosure

/-- The signer projection alone pays the 125-disclosure term in the
large-budget branch, including both the weak-key and early tails. -/
theorem points_of_projects {adv : Adversary Sizes69} {Q : ℕ}
    (projects : J7.Projects openAns adv Q) (hh : Q ≤ 2^127) :
    Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + J7.tierTail := by
  obtain ⟨D,hD,_⟩ := J3.exists_player_domain openAns adv Q
  obtain ⟨σ,h⟩ := projects D hD
  rw [J7.tierTail,← add_assoc]
  exact (Disclosure.projected hh h).trans (add_le_add (Disclosure.average h.failures) le_rfl)

theorem points (adv : Adversary Sizes69) (Q : ℕ) (hh : Q ≤ 2^127) :
    Pr[first manyPoints | detExp Q adv] ≤ ofQ disclosure + J7.tierTail :=
  points_of_projects (PkJ.projects adv Q) hh

end ShrincsGolfCandidate.S2769.Red

/-! Uniform coins and stopped execution for both budget ranges. -/

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Realization
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open S2795.Security.Proj (Tape TS coinOf)
open S2795.Budgets (extend tableDraw)
open S2795.Red.Gen (ev_unif_true ev_equiv ev_prod unif)
open Bgs4.Ext2899.R97 (ev_congr_S)
open S2795.Transfer
open scoped ENNReal
noncomputable section

/-- Uniform probability on an arbitrary finite nonempty type. -/
def draw (Ω : Type) [Finite Ω] [Nonempty Ω] : ProbComp Ω :=
  @uniformSample _ (S2795.Red.finSampler Ω)

theorem sample (Ω : Type) [SampleableType Ω] (F : Ω → ℝ≥0∞) :
    expectedValue (draw Ω) F = expectedValue ($ᵗ Ω) F :=
  @ev_equiv Ω Ω (S2795.Red.finSampler Ω) _ (Equiv.refl _) F

theorem reindex {Ω Γ : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ]
    (e : Ω ≃ Γ) (F : Γ → ℝ≥0∞) :
    expectedValue (draw Ω) (fun x => F (e x)) = expectedValue (draw Γ) F :=
  @ev_equiv Ω Γ (S2795.Red.finSampler Ω) (S2795.Red.finSampler Γ) e F

theorem product {Ω Γ : Type} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ]
    (F : Ω × Γ → ℝ≥0∞) :
    expectedValue (draw (Ω × Γ)) F =
      expectedValue (draw Ω) fun x => expectedValue (draw Γ) fun y => F (x,y) :=
  @ev_prod Ω Γ (S2795.Red.finSampler Ω) (S2795.Red.finSampler Γ)
    (S2795.Red.finSampler _) F

theorem coordinate {I : Type} [Finite I] [Nonempty I] {Ω : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (i : I) (F : Ω i → ℝ≥0∞) :
    expectedValue (draw (∀ j, Ω j)) (fun x => F (x i)) = expectedValue (draw (Ω i)) F := by
  let : DecidableEq I := Classical.typeDecidableEq I
  refine (reindex (Equiv.piSplitAt i Ω) (fun x => F x.1)).trans ?_
  rw [product]
  congr 1; funext x; dsimp only; rw [expectedValue_const (by simp)]

theorem die (n : ℕ) (F : Fin (n+1) → ℝ≥0∞) :
    expectedValue (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n+1))) F =
      expectedValue (draw (Fin (n+1))) F := by
  rw [sample,expectedValue_def,expectedValue_def]
  refine tsum_congr fun i => ?_
  have h := probOutput_query (spec := unifSpec) n i
  rw [probOutput_uniformSample]
  exact congrArg (· * F i) h

structure Source {α : Type} (p : ProbComp α) where
  Ω : Type
  [fin : Finite Ω]
  [ne : Nonempty Ω]
  read : Ω → α
  law : ∀ F, expectedValue p F = expectedValue (draw Ω) fun x => F (read x)
attribute [instance] Source.fin Source.ne

/-- Separate random draws for all continuations, retaining only the
continuation indexed by the first die. No bound on denominators is needed. -/
theorem source {α : Type} (p : ProbComp α) : Nonempty (Source p) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    refine ⟨{Ω := Unit, read := fun _ => a, law := fun F => ?_}⟩
    rw [expectedValue_pure,expectedValue_const (by simp)]
  | query_bind n k ih =>
    let s (i : Fin (n+1)) := Classical.choice (ih i)
    refine ⟨{Ω := Fin (n+1) × (∀ i, (s i).Ω), read := fun x => (s x.1).read (x.2 x.1), law := fun F => ?_}⟩
    rw [expectedValue_bind,die,product]
    congr 1
    funext i
    exact ((s i).law F).trans (coordinate (Ω := fun j => (s j).Ω) i (fun x => F ((s i).read x))).symm

structure Inputs where
  w : Plant
  pm : MsgTab
  raw : CtrTab
  H : Hash
  tp : Tape

def Inputs.run (x : Inputs) {α : Type} (p : OracleComp PkJ.FSpec α) :=
  PkJ.runV x.w x.pm x.raw x.H x.tp p

def out (adv : Adversary Sizes69) (Q : ℕ) (x : Inputs) : Result :=
  (x.w,x.raw,x.run (PkJ.prog adv x.w) 0 Q LIFETIME ⟨[],[],[]⟩)

structure Bounds (adv : Adversary Sizes69) (Q : ℕ) where
  D : Finset Query
  K : ℕ
  hd : ∀ w pm raw, footprint (detGame w pm raw Q adv) ⊆ D
  hk : ∀ w, PkJ.cb (PkJ.prog adv w) ≤ K
  tape : Source (TS K)

variable {adv : Adversary Sizes69} {Q : ℕ}

theorem bounds (adv : Adversary Sizes69) (Q : ℕ) : Nonempty (Bounds adv Q) := by
  classical
  let : Fintype Plant := Fintype.ofFinite _
  obtain ⟨D,h⟩ := S2795.Red.exists_cover fun x : Plant × MsgTab × CtrTab =>
    footprint (detGame x.1 x.2.1 x.2.2 Q adv)
  let c (w : Plant) := PkJ.cb (PkJ.prog adv w)
  exact ⟨⟨D,Finset.univ.sup c,fun w pm raw => h (w,pm,raw),
    fun w => Finset.le_sup (f := c) (Finset.mem_univ w),Classical.choice (source _)⟩⟩

variable (b : Bounds adv Q)

abbrev Base := Plant × MsgTab × CtrTab × (b.D → Raw) × b.tape.Ω

def input (x : Base b) : Inputs :=
  ⟨x.1,x.2.1,x.2.2.1,extend b.D ∅ x.2.2.2.1,b.tape.read x.2.2.2.2⟩

theorem fixed_game (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) :
    𝒮[simulateQ (fixed H) (detGame w pm raw Q adv)] =
      𝒮[TS b.K >>= fun tp => pure ((out adv Q ⟨w,pm,raw,H,tp⟩).2.2)] := by
  have hk := b.hk w
  change 𝒮[simulateQ (fixed H) (detGame w pm raw Q adv)] = 𝒮[TS b.K >>= fun tp => pure (PkJ.runV w pm raw H tp (PkJ.prog adv w) 0 Q LIFETIME ⟨[],[],[]⟩)]
  rw [← PkJ.detRun_tape w pm raw H b.K (PkJ.prog adv w) 0 Q LIFETIME ⟨[],[],[]⟩ (by omega)]
  unfold detGame
  rw [simulateQ_map, map_eq_bind_pure_comp]; rfl

theorem game (w : Plant) (pm : MsgTab) (raw : CtrTab) (F : Result → ℝ≥0∞) :
    (expectedValue ((simulateQ shared (detGame w pm raw Q adv)).run' ∅) fun st => F (w,raw,st)) =
      expectedValue (draw ((b.D → Raw) × b.tape.Ω)) fun x =>
        F (out adv Q (input b (w,pm,raw,x))) := by
  let : SampleableType (b.D → Raw) := S2795.Budgets.tableSampler b.D
  rw [ev_congr_S (shared_eager _ b.D (b.hd w pm raw) ∅), expectedValue_bind,product,sample]
  unfold tableDraw
  congr 1
  funext t
  rw [ev_congr_S (fixed_game b w pm raw _),expectedValue_bind,b.tape.law]
  simp only [expectedValue_pure]
  rfl

theorem base_law (F : Result → ℝ≥0∞) :
    expectedValue (detExp Q adv) F =
      expectedValue (draw (Base b)) fun x => F (out adv Q (input b x)) := by
  unfold detExp
  simp only [expectedValue_bind,expectedValue_pure]
  rw [product,sample]
  congr 1; funext w
  rw [product,sample]
  congr 1; funext pm
  rw [product,sample]
  congr 1; funext raw
  exact game b w pm raw F

/-! Count external calls, including open calls and repeats. The number of
recorded checks need not agree in two worlds with the same responses. -/
abbrev Tick := Option Query × DetSt

def log (x : Inputs) {α : Type} : OracleComp PkJ.FSpec α → ℕ → ℕ → ℕ → DetSt → List Tick :=
  OracleComp.construct (fun _ _ _ _ _ => []) fun q _ next i n l st =>
    match q, next with
    | .inl (.inl k), next => next (coinOf x.tp i k) (i+1) n l st
    | .inl (.inr q), next => match n with
      | 0 => []
      | n+1 =>
        let y := J3.callT openAns x.w x.raw x.H st q
        (some q,y.2) :: next y.1 i n l y.2
    | .inr m, next => match n,l with
      | n+1,l+1 =>
        let y := PkJ.signV x.w x.pm x.raw x.H st m
        (none,y.2) :: next y.1 i n l y.2
      | _,_ => []

def Earlier (st : DetSt) (ch : Check) (r : List Check) :=
  st.sd ⊆ ch.1 ∧ st.checks ⊆ r

def Located (st : DetSt) (xs : List Tick) (n : ℕ) (ch : Check) (r : List Check) :=
  Earlier st ch r ∧ ∃ i < n, (xs[i]?.bind Prod.fst) = some ch.2.2.1 ∧
    ∀ j < i, ∀ t, xs[j]? = some t → Earlier t.2 ch r

def Find (st : DetSt) (xs : List Tick) (n : ℕ) (fin : DetSt) :=
  ∀ l ch r, fin.checks = l ++ ch :: r →
    (∃ h, st.checks = h ++ ch :: r) ∨ Located st xs n ch r

theorem done (st : DetSt) (n : ℕ) : Find st [] n st :=
  fun l _ _ h => .inl ⟨l,h⟩

theorem step {st st' fin : DetSt} {xs : List Tick} {n : ℕ} (q : Option Query)
    (hs : st.sd ⊆ st'.sd)
    (hc : st'.checks = st.checks ∨
      ∃ c : Check, st'.checks = c :: st.checks ∧ c.1 = st.sd ∧ q = some c.2.2.1)
    (h : Find st' xs n fin) : Find st ((q,st')::xs) (n+1) fin := by
  intro l ch r he
  rcases h l ch r he with ⟨a,ha⟩ | ⟨⟨hs',hr⟩,i,hi,hi',hj⟩
  · rcases hc with h0 | ⟨c,hc,hc',hq⟩
    · exact .inl ⟨a,h0.symm.trans ha⟩
    rw [hc] at ha
    cases a with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj ha
      exact .inr ⟨⟨by rw [hc']; exact List.Subset.refl _,List.Subset.refl _⟩,
        0,Nat.zero_lt_succ _,hq,by simp⟩
    | cons b a => exact .inl ⟨a,(List.cons.inj ha).2⟩
  · have hm : st.checks ⊆ st'.checks := by
      rcases hc with h0 | ⟨c,hc,-⟩
      · rw [h0]; exact List.Subset.refl _
      · rw [hc]; exact List.subset_cons_of_subset _ (List.Subset.refl _)
    refine .inr ⟨⟨fun _ h => hs' (hs h),fun _ h => hr (hm h)⟩,i+1,Nat.succ_lt_succ hi,hi',?_⟩
    rintro (_|j) hj' t ht
    · have h' : (q,st') = t := Option.some.inj ht
      subst t
      exact ⟨hs',hr⟩
    · exact hj j (Nat.lt_of_succ_lt_succ hj') t ht

theorem step_call (x : Inputs) (q : Query) (st : DetSt)
    {fin : DetSt} {xs : List Tick} {n : ℕ}
    (h : Find (J3.callT openAns x.w x.raw x.H st q).2 xs n fin) :
    Find st ((some q,(J3.callT openAns x.w x.raw x.H st q).2)::xs) (n+1) fin := by
  refine step _ ?_ ?_ h
  all_goals
    unfold J3.callT
    split
    · first | exact List.Subset.refl _ | exact .inl rfl
    · dsimp only
      unfold DetSt.record
      split
      · first | exact List.Subset.refl _ | exact .inl rfl
      · split
        all_goals first | exact List.Subset.refl _ | exact .inl rfl | exact .inr ⟨_,rfl,rfl,rfl⟩

theorem step_sign (x : Inputs) (m : Message) (st : DetSt)
    {fin : DetSt} {xs : List Tick} {n : ℕ}
    (h : Find (PkJ.signV x.w x.pm x.raw x.H st m).2 xs n fin) :
    Find st ((none,(PkJ.signV x.w x.pm x.raw x.H st m).2)::xs) (n+1) fin := by
  refine step _ ?_ (.inl (J8.Shared.signDone_checks _ _ _ _ _)) h
  unfold PkJ.signV
  generalize Option.map _ _ = o
  rcases o with _|⟨r,g⟩
  · exact List.Subset.refl _
  · exact fun _ h => J8.Shared.addSig_sd _ _ _ h

theorem find (x : Inputs) {α : Type} (p : OracleComp PkJ.FSpec α) :
    ∀ i n l st, Find st (log x p i n l st) n (x.run p i n l st) := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ _ _ _ => done _ _
  | query_bind q k ih =>
    intro i n l st
    rcases q with (c|q)|m
    · exact ih _ (i+1) n l st
    · cases n with
      | zero => exact done _ _
      | succ n => exact step_call x q st (ih _ i n l _)
    · cases n with
      | zero => exact done _ _
      | succ n =>
        cases l with
        | zero => exact done _ _
        | succ l => exact step_sign x m st (ih _ i n l _)

def history (adv : Adversary Sizes69) (Q : ℕ) (x : Inputs) :=
  log x (PkJ.prog adv x.w) 0 Q LIFETIME ⟨[],[],[]⟩

def Safe (w : Plant) (ch : Check) (st : DetSt) :=
  st.sd ⊆ ch.1 ∧ ¬ J8.guessChecks w st.checks

def Before (w : Plant) (ch : Check) (xs : List Tick) (n : ℕ) :=
  ∀ j < n, ∀ t, xs[j]? = some t → Safe w ch t.2

variable {Ω : Type}

def trace (adv : Adversary Sizes69) (Q : ℕ) (φ : Ω → Inputs) : Trace Ω where
  out x := out adv Q (φ x)
  query x i := (history adv Q (φ x))[i]?.bind Prod.fst
  marked x i ch := J8.Extra.first (fun _ z => ch = z) (out adv Q (φ x)) →
    Before (φ x).w ch (history adv Q (φ x)) i

theorem paid (adv : Adversary Sizes69) (Q : ℕ) (φ : Ω → Inputs) :
    (trace adv Q φ).Paid Q := by
  intro x ch h
  have hw : ∃ l r, (out adv Q (φ x)).2.2.checks = l ++ ch :: r ∧
      (J8.Extra.first (fun _ z => ch = z) (out adv Q (φ x)) →
        ¬ J8.guessChecks (φ x).w r) := by
    by_cases hf : J8.Extra.first (fun _ z => ch = z) (out adv Q (φ x))
    · obtain ⟨_,_,l,c,r,he,hn,_,hc⟩ := hf
      subst c
      exact ⟨l,r,he,fun _ => hn⟩
    · obtain ⟨l,r,he⟩ := List.append_of_mem h
      exact ⟨l,r,he,fun f => (hf f).elim⟩
  obtain ⟨l,r,he,hn⟩ := hw
  rcases find (φ x) (PkJ.prog adv (φ x).w) 0 Q LIFETIME ⟨[],[],[]⟩ l ch r he with
    ⟨l',hl⟩ | ⟨_,i,hi,hq,hb⟩
  · simp at hl
  refine ⟨i,hi,?_,hq⟩
  intro hf j hj t ht
  obtain ⟨hs,hm⟩ := hb j hj t ht
  exact ⟨hs,fun ⟨c,hc,hg⟩ => hn hf ⟨c,hm hc,hg⟩⟩

theorem before {φ : Ω → Inputs} {x : Ω} {i : ℕ} {ch : Check}
    (h : (trace adv Q φ).Until Q x i ch) :
    Before (φ x).w ch (history adv Q (φ x)) i := by
  obtain ⟨n,_,hi,hm,hf⟩ := h
  exact fun j hj => hm hf j (hj.trans_le hi)
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

def pool (e : Equiv.Perm (Pool (Base b))) (w : Pool (Base b)) := input b (e w).1

theorem law (e : Equiv.Perm (Pool (Base b))) [Fintype (Base b)]
    (h : ∃ _ : Pool (Base b), True) (F : Result → ℝ≥0∞) :
    expectedValue (detExp Q adv) F =
      expectedValue (unif (fun _ => True) h) fun w => F ((trace adv Q (pool b e)).out w) := by
  let : SampleableType (Pool (Base b)) := S2795.Red.finSampler _
  rw [ev_unif_true,← sample]
  refine (base_law b F).trans (Eq.trans ?_ (reindex e (fun x => F (out adv Q (input b x.1)))).symm)
  rw [product (Ω := Base b) (Γ := OwnerSlot → Coin)]
  congr 1; funext w
  dsimp only
  rw [expectedValue_const (by simp)]

def Stopped (x : Inputs) (ch : Check) (bad : Query → Prop) (xs : List Tick) (n : ℕ) :=
  ∀ j < n, ∀ t, xs[j]? = some t → Safe x.w ch t.2 ∧ ∀ q, t.1 = some q → ¬ bad q

variable {x y : Inputs} {a c : Check} {u v : Query → Prop}

theorem Stopped.tail {t : Tick} {xs : List Tick} {n : ℕ}
    (h : Stopped x a u (t::xs) (n+1)) : Stopped x a u xs n :=
  fun i hi s hs => h (i+1) (Nat.succ_lt_succ hi) s hs

theorem Stopped.head {t : Tick} {xs : List Tick} {n : ℕ}
    (h : Stopped x a u (t::xs) (n+1)) :
    Safe x.w a t.2 ∧ ∀ q, t.1 = some q → ¬ u q := h 0 (Nat.zero_lt_succ _) t rfl

def Inputs.ask (x : Inputs) := J3.callT openAns x.w x.raw x.H
def Inputs.sign (x : Inputs) := PkJ.signV x.w x.pm x.raw x.H

def Kept (s : DetSt) := ∃ n, J4.Kept n s

/-- Only responses and the sequence of signatures synchronize.
In particular, an evaluated loser can be answered from the search in one
world and from the detached hash in the other. -/
structure Concord (x y : Inputs) (a c : Check) (u v : Query → Prop) : Prop where
  pk : x.w.pk = y.w.pk
  coins : x.tp = y.tp
  hash : ∀ (s t : DetSt) q, s.sigs = t.sigs → Kept s → Kept t → Safe x.w a s → Safe y.w c t →
    Safe x.w a (x.ask s q).2 → Safe y.w c (y.ask t q).2 → ¬ u q → ¬ v q →
    (x.ask s q).1 = (y.ask t q).1
  signer : ∀ (s t : DetSt) m, s.sigs = t.sigs → Safe x.w a s → Safe y.w c t →
    Safe x.w a (x.sign s m).2 → Safe y.w c (y.sign t m).2 →
    (x.sign s m).1 = (y.sign t m).1 ∧ (x.sign s m).2.sigs = (y.sign t m).2.sigs

theorem sigs_ask (x : Inputs) (s : DetSt) (q : Query) : (x.ask s q).2.sigs = s.sigs := by
  unfold Inputs.ask J3.callT
  split
  · rfl
  · dsimp only; unfold DetSt.record
    split
    · rfl
    · split <;> rfl

def probe (xs : List Tick) (i : ℕ) := xs[i]?.bind Prod.fst

theorem Kept.ask {s : DetSt} (hs : Kept s) (x : Inputs) (q : Query) :
    Kept (x.ask s q).2 := by
  obtain ⟨n,h⟩ := hs
  exact ⟨n+1,h.call openAns x.w x.raw x.H q⟩

set_option maxRecDepth 4096 in
theorem Kept.sign {s : DetSt} (hs : Kept s) (x : Inputs) (m : Message) :
    Kept (x.sign s m).2 := by
  obtain ⟨n,h⟩ := hs
  exact ⟨n,h.sign x.w x.raw m _⟩

theorem Kept.nil : Kept ⟨[],[],[]⟩ := ⟨0,le_rfl,by simp⟩

set_option maxRecDepth 4096 in
theorem sync (h : Concord x y a c u v) {α : Type} (p : OracleComp PkJ.FSpec α) :
    ∀ i n l (s t : DetSt) j, s.sigs = t.sigs → Kept s → Kept t → Safe x.w a s → Safe y.w c t →
      Stopped x a u (log x p i n l s) j → Stopped y c v (log y p i n l t) j →
      probe (log x p i n l s) j = probe (log y p i n l t) j := by
  induction p using OracleComp.inductionOn with
  | pure _ => intros; rfl
  | query_bind q k ih =>
    intro i n l s t j he ks kt hs ht hx hy
    rcases q with (d|q)|m
    · change Stopped x a u (log x (k (coinOf x.tp i d)) (i+1) n l s) j at hx
      change probe (log x (k (coinOf x.tp i d)) (i+1) n l s) j = _
      rw [h.coins] at hx ⊢
      exact ih _ (i+1) n l s t j he ks kt hs ht hx hy
    · cases n with
      | zero => rfl
      | succ n =>
        cases j with
        | zero => rfl
        | succ j =>
          change Stopped x a u ((some q,(x.ask s q).2)::log x (k (x.ask s q).1) i n l (x.ask s q).2) (j+1) at hx
          change Stopped y c v ((some q,(y.ask t q).2)::log y (k (y.ask t q).1) i n l (y.ask t q).2) (j+1) at hy
          have hr := h.hash s t q he ks kt hs ht hx.head.1 hy.head.1 (hx.head.2 _ rfl) (hy.head.2 _ rfl)
          have hxt := hx.tail
          change probe (log x (k (x.ask s q).1) i n l (x.ask s q).2) j = _
          rw [hr] at hxt ⊢
          exact ih _ i n l _ _ j ((sigs_ask x s q).trans (he.trans (sigs_ask y t q).symm)) (ks.ask x q) (kt.ask y q) hx.head.1 hy.head.1 hxt hy.tail
    · cases n with
      | zero => rfl
      | succ n =>
        cases l with
        | zero => rfl
        | succ l =>
          cases j with
          | zero => change (none : Option Query) = none; rfl
          | succ j =>
            change Stopped x a u ((none,(x.sign s m).2)::log x (k (x.sign s m).1) i n l (x.sign s m).2) (j+1) at hx
            change Stopped y c v ((none,(y.sign t m).2)::log y (k (y.sign t m).1) i n l (y.sign t m).2) (j+1) at hy
            obtain ⟨hr,hd⟩ := h.signer s t m he hs ht hx.head.1 hy.head.1
            have hxt := hx.tail
            change probe (log x (k (x.sign s m).1) i n l (x.sign s m).2) j = _
            rw [hr] at hxt ⊢
            exact ih _ i n l _ _ j hd (ks.sign x m) (kt.sign y m) hx.head.1 hy.head.1 hxt hy.tail

theorem equal (h : Concord x y a c u v) {j : ℕ}
    (hx : Stopped x a u (history adv Q x) j)
    (hy : Stopped y c v (history adv Q y) j) :
    probe (history adv Q x) j = probe (history adv Q y) j := by
  have he : PkJ.prog adv x.w = PkJ.prog adv y.w := congrArg (withVerify adv) h.pk
  unfold history at hx ⊢
  rw [he] at hx ⊢
  exact sync h _ 0 Q LIFETIME ⟨[],[],[]⟩ ⟨[],[],[]⟩ j rfl Kept.nil Kept.nil
    ⟨List.nil_subset _,by simp [J8.guessChecks]⟩ ⟨List.nil_subset _,by simp [J8.guessChecks]⟩ hx hy

section
variable {B T I K : Type} (e : Ω ≃ B × WorldAt T I) (l r : Side T I K)
  (wire : Pair → Query) (privateAt : Check → Prop) (φ : Ω → Inputs)

def hit (w : Ω) (q : Query) := ∃ ab, q = wire ab ∧ ProductAt l r (e w).2.2 ab

def test (adv : Adversary Sizes69) (Q : ℕ) (w : Ω) (i : ℕ) (ab : Pair) :=
  (trace adv Q φ).query w i = some (wire ab) ∧
    ∃ ch, (trace adv Q φ).Until Q w i ch ∧ privateAt ch

theorem stop {w : Ω} {n : ℕ} {ab : Pair}
    (h : FirstCross e l r (test wire privateAt φ adv Q) w n ab) :
    ∃ ch, privateAt ch ∧ Stopped (φ w) ch (hit e l r wire w) (history adv Q (φ w)) n := by
  obtain ⟨ch,hu,hp⟩ := h.1.1.2
  refine ⟨ch,hp,fun j hj t ht => ⟨before hu j hj t ht,?_⟩⟩
  rintro q hq ⟨xy,rfl,hm⟩
  refine h.2 j hj xy ⟨⟨?_,ch,?_,hp⟩,hm⟩
  · change (history adv Q (φ w))[j]?.bind Prod.fst = _
    rw [ht]; exact hq
  · obtain ⟨k,hk,hkn,hmark,hf⟩ := hu
    exact ⟨k,hk,le_trans hj.le hkn,hmark,hf⟩

def Consistent := ∀ w z, view e l r w = view e l r z →
  ∀ a c, privateAt a → privateAt c →
    Concord (φ w) (φ z) a c (hit e l r wire w) (hit e l r wire z)

theorem determines (adv : Adversary Sizes69) (Q : ℕ) (hw : Function.Injective wire)
    (hs : Consistent e l r wire privateAt φ) :
    Determines e l r (test wire privateAt φ adv Q) := by
  intro w z he n ab cd ha hc
  obtain ⟨a,pa,sa⟩ := stop e l r wire privateAt φ ha
  obtain ⟨c,pc,sc⟩ := stop e l r wire privateAt φ hc
  have heq := equal (hs w z he a c pa pc) sa sc
  exact hw (Option.some.inj (ha.1.1.1.symm.trans (heq.trans hc.1.1.1)))
end

open S2795.Wire (wireBgsNode wireCircuit_inj bgsWord1_lt)
def address (j : OwnerSlot) (d i : ℕ) (ab : Pair) :=
  wireBgsNode j.1.val 0 j.2.val d i ab.1 ab.2

theorem inj (j : OwnerSlot) (d i : ℕ) (hd : d < 2) (hi : i < 2) :
    Function.Injective (address j d i) := by
  intro a c h
  unfold address wireBgsNode at h
  obtain ⟨_,_,_,_,_,_,_,hx⟩ := wireCircuit_inj (by decide) (by decide)
    (by decide) (by decide) (bgsWord1_lt _ _ _) (bgsWord1_lt _ _ _)
    (hi.trans (by decide)) (hi.trans (by decide)) (hd.trans (by decide))
    (hd.trans (by decide)) (by decide) (by decide) (by simp) (by simp) (by simp) h
  exact Prod.ext_iff.mpr (by simpa using hx)

open S2769.SaltCore
open S2795.Wire (wireHMsg)

def Inputs.words (x : Inputs) := wordsOf x.w.vals x.w.sr x.raw

structure Signing (x y : Inputs) (a c : Check) : Prop where
  messages : x.pm = y.pm
  key : PkJ.dK x.w x.raw = PkJ.dK y.w y.raw
  digest : ∀ r m, x.H (wireHMsg r m) = y.H (wireHMsg r m)
  shown : ∀ g ∈ a.1, g ∈ c.1 → ∀ r,
    sigOf x.w x.words r g = sigOf y.w y.words r g

theorem appended (s : DetSt) (m : Message) (r : MRVal) (g : GoodDigest) :
    g ∈ (s.addSig (m,r,g)).sd := by
  exact List.mem_map.mpr ⟨(m,r,g),(J8.Shared.addSig_mem _ _ _).mpr (.inl rfl),rfl⟩

theorem add_same {s t : DetSt} (h : s.sigs = t.sigs) (o : Signed) :
    (s.addSig o).sigs = (t.addSig o).sigs := by
  unfold DetSt.addSig
  rw [h]; split <;> simp [h]

theorem Signing.last (h : Signing x y a c) {s t : DetSt} (he : s.sigs = t.sigs)
    (m : Message) (o : Option (MRVal × GoodDigest))
    (hs : Safe x.w a (signDone x.w x.raw s m o).2)
    (ht : Safe y.w c (signDone y.w y.raw t m o).2) :
    (signDone x.w x.raw s m o).1 = (signDone y.w y.raw t m o).1 ∧
    (signDone x.w x.raw s m o).2.sigs = (signDone y.w y.raw t m o).2.sigs := by
  rcases o with _|⟨r,g⟩
  · exact ⟨rfl,he⟩
  · exact ⟨congrArg some (h.shown g (hs.1 (appended s m r g)) (ht.1 (appended t m r g)) r),
      add_same he (m,r,g)⟩

set_option maxRecDepth 4096 in
theorem Signing.step (h : Signing x y a c) {s t : DetSt} (he : s.sigs = t.sigs)
    (m : Message) (hs : Safe x.w a (x.sign s m).2) (ht : Safe y.w c (y.sign t m).2) :
    (x.sign s m).1 = (y.sign t m).1 ∧ (x.sign s m).2.sigs = (y.sign t m).2.sigs := by
  unfold Inputs.sign PkJ.signV at hs ht ⊢
  rw [h.messages,h.key] at hs ⊢
  simp only [h.digest] at hs ⊢
  generalize ho : Option.map _ _ = o at hs ⊢
  rw [ho] at ht
  exact h.last he m o hs ht

def HiddenRoot (j : OwnerSlot) (u : Bool × Bool) (ch : Check) :=
  Private j ch.1 0 u.1 ∧ Private j ch.1 1 u.2

def HiddenHalf (j : OwnerSlot) (k : Fin 2) (ch : Check) :=
  ∀ i < 2, ¬ EdgeK (posU j.1.val) (hist ch.1 j.1.val) 0 j.2.val 1 (2*k.val+i) 6

variable {A : Type}

/-- Obligations on the change of variables, independent of the coins and
control flow of the adversary. -/
structure Physical (φ : Pool A → Inputs) : Prop where
  load : ∀ w p o, ∃ h, PkF.Menu.Reproduces (φ w).w p h ∧
    Stock h (φ w).w.vals p o.val (w.2 (slot p o))
  root : ∀ j u, Consistent (atSlot j (asRoot u)) (half u.1) (half u.2)
    (address j 0 0) (HiddenRoot j u) φ
  lower : ∀ j k, Consistent (atSlot j (asHalf k)) quarter quarter
    (address j 1 k.val) (HiddenHalf j k) φ

theorem matches_trace (adv : Adversary Sizes69) (Q : ℕ)
    {φ : Pool A → Inputs} (hp : Physical φ) : Matches (trace adv Q φ) Q where
  paid := paid adv Q φ
  loads := hp.load
  upper j u := determines _ _ _ _ _ _ adv Q (inj j 0 0 (by decide) (by decide)) (hp.root j u)
  lower j k := determines _ _ _ _ _ _ adv Q (inj j 1 k.val (by decide) k.isLt) (hp.lower j k)

theorem coupled (e : Equiv.Perm (Pool (Base b))) (hp : Physical (pool b e))
    {K B : Type} [Fintype K] [Fintype B] [Nonempty B]
    (d : Top.Data (Pool (Base b)) K B Q) (hc : Top.Balance d)
    (hl : Top.Linked d (trace adv Q (pool b e))) : Coupled adv Q := by
  let : Fintype (Base b) := Fintype.ofFinite _
  have h : ∃ _ : Pool (Base b), True := ⟨Classical.arbitrary _,trivial⟩
  exact ⟨Base b,K,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    trace adv Q (pool b e),h,d,matches_trace adv Q hp,hc,hl,law b e h⟩

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Realization

/-! Change coordinates from a real first-read stream to a table of
lower answers and a stream of upper answers. The positions of the
swaps depend on the adaptive run, including failed attempts. -/
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open PkF.Transport (fold_first fold_run)
noncomputable section

abbrev Stream := TimeN → Raw
variable {L : Type} (f : L ↪ Query) (ks : List Query)

open Classical in
def pick (q : Query) : Option L :=
  if h : ∃ a, f a = q then some h.choose else none

theorem pick_eq {q : Query} {a : L} : pick f q = some a ↔ f a = q := by
  unfold pick
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg some (f.injective (h.choose_spec.trans e.symm))⟩
  · rename_i h
    exact ⟨by simp,fun e => (h ⟨a,e⟩).elim⟩

abbrev Draw (L : Type) := Stream × (L → Raw)

def swap (x : Draw L) : Draw L :=
  (fun i => ((ks[i.val]?.bind (pick f)).map x.2).getD (x.1 i),
   fun a => if f a ∈ ks then stream x.1 (ks.idxOf (f a)) else x.2 a)

theorem index {n : ℕ} {q : Query} (hd : ks.Nodup) (h : ks[n]? = some q) :
    q ∈ ks ∧ ks.idxOf q = n := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨List.getElem_mem _,hd.idxOf_getElem _ hi⟩

theorem at_pos (x : Draw L) {i : ℕ} (hi : i < TIMES) :
    stream (swap f ks x).1 i =
      ((ks[i]?.bind (pick f)).map x.2).getD (stream x.1 i) := by
  simp only [stream,swap,Nat.mod_eq_of_lt hi]

theorem stored (x : Draw L) (a : L) (hl : ks.length ≤ TIMES) (hm : f a ∈ ks) :
    stream (swap f ks x).1 (ks.idxOf (f a)) = x.2 a := by
  rw [at_pos _ _ _ ((List.idxOf_lt_length_iff.mpr hm).trans_le hl),
    List.getElem?_idxOf hm,Option.bind_some,(pick_eq f).mpr rfl]
  rfl

theorem swap_twice (hd : ks.Nodup) (hl : ks.length ≤ TIMES) :
    Function.Involutive (swap f ks) := by
  intro x
  apply Prod.ext
  · funext i
    change ((ks[i.val]?.bind (pick f)).map (swap f ks x).2).getD (swap f ks x |>.1 <| i) = _
    cases he : ks[i.val]?.bind (pick f) with
    | none => simp only [swap,he,Option.map_none,Option.getD_none]
    | some a =>
      obtain ⟨q,hq,hf⟩ := Option.bind_eq_some_iff.mp he
      rw [← (pick_eq f).mp hf] at hq
      obtain ⟨hm,hi⟩ := index _ hd hq
      simp only [Option.map_some,Option.getD_some,swap,if_pos hm,hi,stream,Nat.mod_eq_of_lt i.isLt]
  · funext a
    by_cases h : f a ∈ ks
    · exact (if_pos h).trans (stored f ks x a hl h)
    · simp [swap,h]

def placed (v : CircuitVals) (t : STree) (x : Draw L) :=
  swap f (callsOf v x.1 t) x

theorem at_key (v : CircuitVals) (t : STree) (x : Draw L)
    {q : Query} {n : ℕ} (h : (callsOf v x.1 t)[n]? = some q) :
    stream x.1 n = ((pick f q).map (placed f v t x).2).getD (stream (placed f v t x).1 n) := by
  have hn := (List.getElem?_eq_some_iff.mp h).choose
  have hi := hn.trans_le (Memo.callsOf_len v x.1 t)
  unfold placed
  rw [at_pos _ _ _ hi,h,Option.bind_some]
  cases he : pick f q with
  | none => rfl
  | some a =>
    have hq := (pick_eq f).mp he
    subst q
    obtain ⟨hm,he'⟩ := index (callsOf v x.1 t) (Memo.distinct _ _ _ [] (by simp)) h
    simp [swap,hm,he']

theorem memo_eq (C : Memo.Fixed) (s z : ℕ → Raw) {α : Type}
    (p : OracleComp HashSpec α) :
    ∀ ks, (∀ n q, (Memo.run C s p ks).keys[n]? = some q →
      (Memo.run C z p ks).keys[n]? = some q → s n = z n) →
    Memo.run C s p ks = Memo.run C z p ks := by
  induction p using OracleComp.inductionOn with
  | pure _ => intros; rfl
  | query_bind q k ih =>
    intro ks h
    have e : Memo.answer C s ks q = Memo.answer C z ks q := by
      unfold Memo.answer
      cases he : C q with
      | some => rfl
      | none =>
        apply h _ q
        all_goals
          rw [← fold_run]
          exact fold_first C _ _ _ he
    rw [Memo.query,Memo.query] at h ⊢
    rw [e] at h ⊢
    rw [ih _ _ h]

theorem same_keys (v : CircuitVals) (t : STree) {x y : Draw L}
    (h : placed f v t x = placed f v t y) : callsOf v x.1 t = callsOf v y.1 t := by
  refine congrArg Memo.Run.keys (memo_eq _ _ _ _ _ fun n q hx hy => ?_)
  rw [at_key f v t x hx,at_key f v t y hy,h]

theorem inj (v : CircuitVals) (t : STree) : Function.Injective (placed f v t) := by
  intro x y he
  have h := same_keys f v t he
  unfold placed at he
  rw [← h] at he
  exact (swap_twice f _ (Memo.distinct _ _ _ [] (by simp)) (Memo.callsOf_len v x.1 t)).injective he

def deal [Finite L] (v : CircuitVals) (t : STree) : Equiv.Perm (Draw L) :=
  Equiv.ofBijective _ ⟨inj f v t,Finite.injective_iff_surjective.mp (inj f v t)⟩

open S2795.Red (asked)

theorem agree (g h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    (∀ q ∈ asked h p, g q = h q) →
    evalWithAnswerFn g p = evalWithAnswerFn h p ∧ asked g p = asked h p := by
  induction p using OracleComp.inductionOn with
  | pure _ => intro; exact ⟨rfl,rfl⟩
  | query_bind q k ih =>
    intro he
    change ∀ r ∈ q :: asked h (k (h q)), g r = h r at he
    obtain ⟨ho,ht⟩ := ih (h q) (fun r hr => he r (List.mem_cons_of_mem q hr))
    change evalWithAnswerFn g (k (g q)) = _ ∧ q :: asked g (k (g q)) = _
    rw [he q List.mem_cons_self,ho,ht]
    exact ⟨rfl,rfl⟩

/-- On every lower address, even one that was never read, this
oracle agrees with the physical table. Other answers use the same
time index into the residual stream. -/
def oracle (v : CircuitVals) (t : STree) (x : Draw L) (q : Query) : Raw :=
  let y := placed f v t x
  ((pick f q).map y.2).getD (Memo.oracle (fixedLeaf v) (stream y.1) (callsOf v x.1 t) q)

theorem low (v : CircuitVals) (t : STree) (x : Draw L) (a : L) :
    oracle f v t x (f a) = (placed f v t x).2 a := by
  unfold oracle
  rw [(pick_eq f).mpr rfl]
  rfl

theorem read (v : CircuitVals) (t : STree) (x : Draw L)
    {q : Query} (hm : q ∈ callsOf v x.1 t) :
    oracle f v t x q = stream x.1 ((callsOf v x.1 t).idxOf q) := by
  have hn := Memo.fresh (fixedLeaf v) (stream x.1) (treeProg v t) [] (by simp) q hm
  simp only [oracle,Memo.oracle,Memo.answer,hn,Option.getD_none]
  exact (at_key f v t x (List.getElem?_idxOf hm)).symm

theorem reproduces (w : Plant) (p : PosN) (z : L → Raw)
    (hf : ∀ a, fixedLeaf w.vals (f a) = none) :
    PkF.Menu.Reproduces w p (oracle f w.vals (.fts p) (w.sr (.fts p),z)) := by
  let t := STree.fts p
  let x := (w.sr t,z)
  have he := PkF.Menu.reproduces w p
  have hh : ∀ q ∈ asked (w.searchHash t) (treeProg w.vals t),
      oracle f w.vals t x q = w.searchHash t q := by
    intro q hq
    cases h : fixedLeaf w.vals q with
    | none =>
      have hm : q ∈ callsOf w.vals (w.sr t) t := by
        refine Memo.on_tape _ _ _ [] _ h ?_
        rw [he.2] at hq
        exact hq
      rw [read f w.vals t x hm]
      simp only [Plant.searchHash,Memo.oracle,Memo.answer,h,Option.getD_none,x]
    | some a =>
      have hp : pick f q = none := by
        rw [Option.eq_none_iff_forall_ne_some]
        intro b hb
        rw [← (pick_eq f).mp hb,hf] at h
        cases h
      simp only [oracle,hp,Option.map_none,Option.getD_none,Plant.searchHash,Memo.oracle,Memo.answer,h]
      rfl
  obtain ⟨ho,ht⟩ := agree _ _ _ hh
  exact ⟨ho.trans he.1,ht.trans he.2⟩

open PkF (Tip)
open PkF.Menu (ctx below_ctx)
abbrev O (p : PosN) := OwnerN p.val 0
abbrev Qtr := Fin 2 × Fin 2
abbrev Wire (p : PosN) := (O p × Fin 2 × Fin 5 × X) ⊕
  (O p × Qtr × Fin 6 × X) ⊕ (O p × Fin 2 × Pair) ⊕ (O p × Qtr × Digit)

variable {p : PosN}

def ix (k : Qtr) : Fin 4 := ⟨2*k.1.val+k.2.val,by omega⟩
theorem ix_inj : Function.Injective ix := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [ix] at he
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def halfGuard (o : O p) (b : Fin 2) (s : Fin 5) (x : X) : GuardRead :=
  ⟨p,o,0,b,s,node x⟩

def qGuard (o : O p) (k : Qtr) (s : Fin 6) (x : X) : GuardRead :=
  ⟨p,o,1,ix k,s,node x⟩

def tip (o : O p) (k : Qtr) (n : Digit) : Tip :=
  ⟨p,4*o.val+(ix k).val,n.val,by have ho : o.val < posU p.val := o.isLt; omega,n.isLt⟩

def pair (o : O p) (b : Fin 2) (a : Pair) : NodeCall :=
  (PairSite.mk p o 1 b).node a

def address (v : CircuitVals) : Wire p → Query
  | .inl (o,b,s,x) => (halfGuard o b s x).q
  | .inr (.inl (o,k,s,x)) => (qGuard o k s x).q
  | .inr (.inr (.inl (o,b,a))) => (pair o b a).q
  | .inr (.inr (.inr (o,k,n))) => ((tip o k n).node v).q

theorem pair_stable (o : O p) (b : Fin 2) (a : Pair) : PkF.Stable (pair o b a).q :=
  PkF.stable_node _ (PkF.Menu.ok _ _) (by change 1 ≠ 0; decide)

theorem frame (v : CircuitVals) (i : Wire p) : Red.frame (address v i) = none := by
  rcases i with ⟨o,b,s,x⟩ | ⟨o,k,s,x⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩
  · exact (halfGuard o b s x).frame_none
  · exact (qGuard o k s x).frame_none
  · exact (pair_stable o b a).1
  · exact PkG.frame_node ((tip o k n).ok v)

theorem pair_guard (o : O p) (b : Fin 2) (a : Pair) (g : GuardRead) :
    (pair o b a).q ≠ g.q := by
  intro e
  have h := PkG.nodeFrame_q (PkF.Menu.ok ⟨p,o,1,b⟩ a)
  change nodeFrame (pair o b a).q = _ at h
  rw [e,(PkG.guard_apart g).1] at h
  cases h

def positionOf (q : Query) : Option PosN :=
  match nodeFrame q with
  | some c => match c.t with
    | .fts p => some p
    | .ht .. => none
  | none => (guardFrame q).map GuardRead.pos

theorem position_of (v : CircuitVals) (i : Wire p) : positionOf (address v i) = some p := by
  rcases i with ⟨o,b,s,x⟩ | ⟨o,k,s,x⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩ <;> simp only [positionOf,address]
  · rw [(PkG.guard_apart _).1,guardFrame_q]; rfl
  · rw [(PkG.guard_apart _).1,guardFrame_q]; rfl
  · rw [pair,PkG.nodeFrame_q (PkF.Menu.ok _ _)]; rfl
  · rw [PkG.nodeFrame_q ((tip o k n).ok v)]; rfl

theorem position (v : CircuitVals) {p' : PosN} (i : Wire p) (j : Wire p')
    (h : address v i = address v j) : p = p' :=
  Option.some.inj ((position_of v i).symm.trans ((congrArg positionOf h).trans (position_of v j)))

theorem address_inj (v : CircuitVals) : Function.Injective (address (p := p) v) := by
  rintro (⟨o,b,s,x⟩ | ⟨o,k,s,x⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩)
    (⟨o',b',s',x'⟩ | ⟨o',k',s',x'⟩ | ⟨o',b',a'⟩ | ⟨o',k',n'⟩) h <;>
    simp only [address] at h
  · have e := GuardRead.q_inj h
    have hx : x = x' := node_inj (congrArg GuardRead.x e)
    cases hx
    cases e
    rfl
  · cases GuardRead.q_inj h
  · exact (pair_guard _ _ _ _ h.symm).elim
  · exact ((PkF.stable_guard _).apart _ _ h).elim
  · cases GuardRead.q_inj h
  · have e := GuardRead.q_inj h
    have hx : x = x' := node_inj (congrArg GuardRead.x e)
    cases hx
    have he : ix k = ix k' := Fin.ext (congrArg (fun g : GuardRead => g.i.val) e)
    cases ix_inj he
    cases e
    rfl
  · exact (pair_guard _ _ _ _ h.symm).elim
  · exact ((PkF.stable_guard _).apart _ _ h).elim
  · exact (pair_guard _ _ _ _ h).elim
  · exact (pair_guard _ _ _ _ h).elim
  · unfold pair at h
    rw [PairSite.node_wire,PairSite.node_wire] at h
    obtain ⟨e,rfl⟩ := PairSite.wire_inj h
    cases e
    rfl
  · exact ((pair_stable _ _ _).apart _ _ h).elim
  · exact ((PkF.stable_guard _).apart _ _ h.symm).elim
  · exact ((PkF.stable_guard _).apart _ _ h.symm).elim
  · exact ((pair_stable _ _ _).apart _ _ h.symm).elim
  · have h' := Tip.inj h
    have e := congrArg Tip.i h'
    have r := congrArg Tip.n h'
    simp only [tip] at e r
    have he : o = o' := Fin.ext (by omega)
    have hk : k = k' := ix_inj (Fin.ext (by omega))
    cases he; cases hk; cases Fin.ext r; rfl

def wires (v : CircuitVals) (p : PosN) : Wire p ↪ Query := ⟨address v,address_inj v⟩

theorem fixed (v : CircuitVals) (i : Wire p) : fixedLeaf v (wires v p i) = none := by
  change fixedLeaf v (address v i) = none
  rw [fixedLeaf,frame v i]

abbrev Bank := Fin 64 → Coin
def owner (o : O p) : Fin 64 := ⟨o.val,o.isLt.trans_le (posU_le p.val)⟩
def select {α : Type} (b : Fin 2) (w : α × α) : α := if b = 0 then w.1 else w.2

def extract (p : PosN) (z : Bank) : Wire p → Raw
  | .inl (o,b,s,x) => (select b (z (owner o)).2).1 s x
  | .inr (.inl (o,k,s,x)) => (select k.2 (select k.1 (z (owner o)).2).2.2).1 s x
  | .inr (.inr (.inl (o,b,a))) => (select b (z (owner o)).2).2.1.1 a
  | .inr (.inr (.inr (o,k,n))) => (select k.2 (select k.1 (z (owner o)).2).2.2).2 n

def makeQ (z : Wire p → Raw) (o : O p) (b k : Fin 2) : Quarter :=
  (fun s x => z (.inr (.inl (o,(b,k),s,x))), fun n => z (.inr (.inr (.inr (o,(b,k),n)))))

def makeH (z : Wire p → Raw) (o : O p) (b : Fin 2) (padding : V → Raw) : HalfCoins :=
  (fun s x => z (.inl (o,b,s,x)),(fun a => z (.inr (.inr (.inl (o,b,a)))),padding),
    makeQ z o b 0,makeQ z o b 1)

def replace (p : PosN) (z : Bank) (t : Wire p → Raw) : Bank := fun i =>
  if h : i.val < posU p.val then
    ((z i).1,makeH t ⟨i.val,h⟩ 0 (z i).2.1.2.1.2,makeH t ⟨i.val,h⟩ 1 (z i).2.2.2.1.2)
  else z i

theorem at_owner (z : Bank) (t : Wire p → Raw) (o : O p) :
    replace p z t (owner o) =
      ((z (owner o)).1,makeH t o 0 (z (owner o)).2.1.2.1.2,makeH t o 1 (z (owner o)).2.2.2.1.2) :=
  dif_pos (show (owner o).val < posU p.val from o.isLt)

theorem extract_replace (z : Bank) (t : Wire p → Raw) : extract p (replace p z t) = t := by
  funext i
  rcases i with ⟨o,b,s,x⟩ | ⟨o,⟨b,k⟩,s,x⟩ | ⟨o,b,a⟩ | ⟨o,⟨b,k⟩,n⟩ <;>
    simp only [extract,at_owner] <;> fin_cases b <;> try rfl
  all_goals fin_cases k <;> rfl

theorem replace_extract (p : PosN) (z : Bank) : replace p z (extract p z) = z := by
  funext i
  unfold replace
  split
  · rfl
  · rfl

theorem replace_twice (z : Bank) (t u : Wire p → Raw) :
    replace p (replace p z t) u = replace p z u := by
  funext i
  simp only [replace]; split <;> rfl

variable {v : CircuitVals} {z : Wire p → Raw} {h : Hash}

theorem loaded_q (h0 : ∀ i, h (wires v p i) = z i) (o : O p) (b k : Fin 2) :
    makeQ z o b k = quarterAt h v p (2*(2*o.val+b.val)+k.val) := by
  let i := 2*(2*o.val+b.val)+k.val
  have he : i = 4*o.val+(ix (b,k)).val := by simp only [i,ix]; omega
  have ho : i/4 = o.val := by simp only [i]; omega
  have hk : i%4 = (ix (b,k)).val := by simp only [i,ix]; omega
  apply Prod.ext
  · funext s x
    change z (.inr (.inl (o,(b,k),s,x))) =
      h (S2795.Wire.wireBgsGuard p.val 0 (i/4) 1 (i%4) (0+s.val) (node x))
    rw [ho,hk,zero_add,← h0]; rfl
  · funext n
    change z (.inr (.inr (.inr (o,(b,k),n)))) = h ((ctx v p).ask 0 i n.val
      ((ctx v p).lv 0 i).1 ((ctx v p).lv 0 i).2)
    rw [← h0,(below_ctx v p).ask 0 (by change 0 < posULog p.val+2; omega),
      (below_ctx v p).lv,he]
    rfl

theorem loaded_h (h0 : ∀ i, h (wires v p i) = z i) (o : O p) (b : Fin 2) (e : V → Raw) :
    Loaded h v p (2*o.val+b.val) (makeH z o b e) := by
  have ho : (2*o.val+b.val)/2 = o.val := by omega
  have hb : (2*o.val+b.val)%2 = b.val := by omega
  refine ⟨?_,?_,Prod.ext (loaded_q h0 o b 0) (loaded_q h0 o b 1)⟩
  · funext s x
    change z (.inl (o,b,s,x)) =
      h (S2795.Wire.wireBgsGuard p.val 0 ((2*o.val+b.val)/2) 0 ((2*o.val+b.val)%2)
        (0+s.val) (node x))
    rw [ho,hb,zero_add,← h0]; rfl
  · funext a
    change z (.inr (.inr (.inl (o,b,a)))) =
      h ((ctx v p).ask 1 (2*o.val+b.val) 0 a.1 a.2)
    rw [← h0,(below_ctx v p).ask 1 (by change 1 < posULog p.val+2; omega)]
    rfl

theorem stock (h0 : ∀ i, h (wires v p i) = z i) (o : O p) (y : Bank) :
    Stock h v p o.val (replace p y z (owner o)) := by
  rw [at_owner]
  exact ⟨loaded_h h0 o 0 _, loaded_h h0 o 1 _⟩

abbrev Bundle := Stream × Bank
def part (p : PosN) (x : Bundle) : Draw (Wire p) := (x.1,extract p x.2)
def insert (p : PosN) (x : Bundle) (y : Draw (Wire p)) : Bundle :=
  (y.1,replace p x.2 y.2)

theorem part_insert (x : Bundle) (y : Draw (Wire p)) : part p (insert p x y) = y :=
  Prod.ext rfl (extract_replace _ _)

def change (v : CircuitVals) (p : PosN) (x : Bundle) : Bundle :=
  insert p x (placed (wires v p) v (.fts p) (part p x))

theorem injective (v : CircuitVals) (p : PosN) : Function.Injective (change v p) := by
  intro x y he
  have h := congrArg (part p) he
  simp only [change,part_insert] at h
  have hp := inj _ _ _ h
  have ht := congrArg (fun z : Bundle => replace p z.2 (part p x).2) he
  simp only [change,insert,replace_twice] at ht
  change replace p x.2 (extract p x.2) = replace p y.2 (part p x).2 at ht
  rw [replace_extract,hp] at ht
  exact Prod.ext (congrArg (fun z : Draw (Wire p) => z.1) hp) (ht.trans (replace_extract p y.2))

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
def shuffle (v : CircuitVals) (p : PosN) : Equiv.Perm Bundle :=
  Equiv.ofBijective _ ⟨injective v p,Finite.injective_iff_surjective.mp (injective v p)⟩

theorem shuffle_load (w : Plant) (p : PosN) (x : Bundle)
    (hs : x.1 = w.sr (.fts p)) (o : O p) :
    ∃ h, PkF.Menu.Reproduces w p h ∧ Stock h w.vals p o.val ((shuffle w.vals p x).2 (owner o)) := by
  obtain ⟨s,z⟩ := x
  dsimp only at hs
  subst s
  exact ⟨_,reproduces (wires w.vals p) w p (extract p z) (fixed _),
    stock (low (wires w.vals p) w.vals (.fts p) (w.sr (.fts p),extract p z)) o z⟩

abbrev AllCoins := OwnerSlot → Coin
def bundle (s : SrchTab) (z : AllCoins) (p : PosN) : Bundle :=
  (s (.fts p),fun i => z (p,i))

def act (e : PosN → Equiv.Perm Bundle) (x : SrchTab × AllCoins) : SrchTab × AllCoins :=
  (fun t => match t with
    | .fts p => (e p (bundle x.1 x.2 p)).1
    | .ht l i => x.1 (.ht l i),
   fun j => (e j.1 (bundle x.1 x.2 j.1)).2 j.2)

theorem act_inv (e : PosN → Equiv.Perm Bundle) (x : SrchTab × AllCoins) :
    act (fun p => (e p).symm) (act e x) = x := by
  apply Prod.ext
  · funext t
    cases t with
    | ht => rfl
    | fts p => exact congrArg Prod.fst ((e p).symm_apply_apply (bundle x.1 x.2 p))
  · funext j
    exact congrArg (fun a : Bundle => a.2 j.2) ((e j.1).symm_apply_apply (bundle x.1 x.2 j.1))

open Realization (Bounds Base input pool)
variable {adv : Adversary Sizes69} {Q : ℕ} (b : Bounds adv Q)

def changeAll (e : CircuitVals → PosN → Equiv.Perm Bundle) (x : Pool (Base b)) :
    Pool (Base b) :=
  let w := x.1.1
  let y := act (e w.vals) (w.sr,x.2)
  (({ w with sr := y.1 },x.1.2),y.2)

theorem change_inv (e : CircuitVals → PosN → Equiv.Perm Bundle) (x : Pool (Base b)) :
    changeAll b (fun v p => (e v p).symm) (changeAll b e x) = x := by
  exact congrArg (fun a : SrchTab × AllCoins => (({ x.1.1 with sr := a.1 },x.1.2),a.2))
    (act_inv (e x.1.1.vals) (x.1.1.sr,x.2))

def fromStreams : Equiv.Perm (Pool (Base b)) where
  toFun := changeAll b shuffle
  invFun := changeAll b (fun v p => (shuffle v p).symm)
  left_inv := change_inv b shuffle
  right_inv := change_inv b (fun v p => (shuffle v p).symm)

theorem load (x : Pool (Base b)) (p : PosN) (o : O p) :
    ∃ h, PkF.Menu.Reproduces x.1.1 p h ∧
      Stock h x.1.1.vals p o.val ((fromStreams b x).2 (slot p o)) :=
  shuffle_load x.1.1 p (bundle x.1.1.sr x.2 p) rfl o

abbrev Index := Σ p, Wire p
def global (v : CircuitVals) : Index ↪ Query where
  toFun i := wires v i.1 i.2
  inj' := by
    rintro ⟨p,i⟩ ⟨r,j⟩ he
    have e : p = r := position v i j he
    subst r
    have e : i = j := address_inj v he
    cases e
    rfl

def wide := ∀ (w : Plant) (i : Index), global w.vals i ∈ b.D

theorem enough (adv : Adversary Sizes69) (Q : ℕ) :
    ∃ b : Bounds adv Q, wide b := by
  classical
  obtain ⟨b⟩ := Realization.bounds adv Q
  obtain ⟨D,h⟩ := S2795.Red.exists_cover (fun x : Plant × Index => {global x.1.vals x.2})
  exact ⟨{b with D := b.D ∪ D,hd := fun w pm raw => (b.hd w pm raw).trans Finset.subset_union_left},
    fun w i => Finset.mem_union_right _ (h (w,i) (Finset.mem_singleton_self _))⟩

/-- Only guard queries and half joins can reveal a losing variant
through a physical table. Quarter starts retain their independent
detached responses outside the evaluated set. -/
def shared : Index → Bool
  | ⟨_,.inr (.inr (.inr _))⟩ => false
  | _ => true

def atCoin (z : AllCoins) (i : Index) := extract i.1 (fun k => z (i.1,k)) i.2

def fill (z : AllCoins) (a : Index → Raw) : AllCoins :=
  fun j => replace j.1 (fun k => z (j.1,k)) (fun l => a ⟨j.1,l⟩) j.2

theorem at_fill (z : AllCoins) (a : Index → Raw) (i : Index) :
    atCoin (fill z a) i = a i :=
  congrFun (extract_replace (fun k => z (i.1,k)) (fun l => a ⟨i.1,l⟩)) i.2

theorem fill_at (z : AllCoins) : fill z (atCoin z) = z := by
  funext j
  exact congrFun (replace_extract j.1 (fun k => z (j.1,k))) j.2

theorem fill_fill (z : AllCoins) (a c : Index → Raw) : fill (fill z a) c = fill z c := by
  funext j
  exact congrFun (replace_twice (fun k => z (j.1,k)) (fun i => a ⟨j.1,i⟩)
    (fun i => c ⟨j.1,i⟩)) j.2

variable {b} (hb : wide b) (w : Plant)
def inside (i : Index) : b.D := ⟨global w.vals i,hb w i⟩

def take (v : CircuitVals) (z : AllCoins) (t : b.D → Raw) (q : b.D) :=
  match pick (global v) q.val with
  | some i => if shared i then atCoin z i else t q
  | none => t q

def give (z : AllCoins) (t : b.D → Raw) : Index → Raw :=
  fun i => if shared i then t (inside hb w i) else atCoin z i

theorem take_inside (z : AllCoins) (t : b.D → Raw) (i : Index) :
    take w.vals z t (inside hb w i) =
      if shared i then atCoin z i else t (inside hb w i) := by
  have he : pick (global w.vals) (inside hb w i).val = some i :=
    (pick_eq _).mpr rfl
  rw [take,he]

theorem take_twice (z : AllCoins) (t : b.D → Raw) :
    take w.vals (fill z (give hb w z t)) (take w.vals z t) = t := by
  funext q
  cases h : pick (global w.vals) q.val with
  | none => simp only [take,h]
  | some i =>
    have e : q = inside hb w i := Subtype.ext ((pick_eq _).mp h).symm
    subst q
    rw [take_inside hb,take_inside hb,at_fill,give]
    split <;> rfl

theorem give_twice (z : AllCoins) (t : b.D → Raw) :
    fill (fill z (give hb w z t))
      (give hb w (fill z (give hb w z t)) (take w.vals z t)) = z := by
  rw [fill_fill]
  refine Eq.trans ?_ (fill_at z)
  congr 1; funext i
  rw [give,take_inside hb,at_fill,give]
  split <;> rfl

def pad (x : Pool (Base b)) : Pool (Base b) :=
  let t := x.1.2.2.2.1
  let w := x.1.1
  ((w,x.1.2.1,x.1.2.2.1,take w.vals x.2 t,x.1.2.2.2.2),fill x.2 (give hb w x.2 t))

theorem pad_twice : Function.Involutive (pad hb) := by
  intro x
  simp only [pad,take_twice hb,give_twice hb]

/-- The uniform pool is obtained from the real experiment by exchanging
unused lower answers, then placing first reads in physical cells. -/
def exchange := ((pad_twice hb).toPerm.trans (fromStreams b)).symm

def play (x : Pool (Base b)) := pool b (exchange hb) x

theorem loads (x : Pool (Base b)) (p : PosN) (o : O p) :
    ∃ h, PkF.Menu.Reproduces (play hb x).w p h ∧
      Stock h (play hb x).w.vals p o.val (x.2 (slot p o)) := by
  let y := exchange hb x
  have h := load b (pad hb y) p o
  have e : fromStreams b (pad hb y) = x := (exchange hb).symm_apply_apply x
  rw [e] at h
  exact h

theorem pool_id (x : Pool (Base b)) :
    fromStreams b (pad hb (exchange hb x)) = x := (exchange hb).symm_apply_apply _

theorem stock_entry (x : Pool (Base b)) (i : Index) :
    atCoin (fromStreams b x).2 i =
      let w := x.1.1
      let t := STree.fts i.1
      (w.readAt t (global w.vals i)).getD (atCoin x.2 i) := by
  obtain ⟨p,l⟩ := i
  have he := extract_replace (fun k => x.2 (p,k))
    (placed (wires x.1.1.vals p) x.1.1.vals (.fts p) (part p (bundle x.1.1.sr x.2 p))).2
  refine (congrFun he l).trans ?_
  dsimp only [Plant.readAt]
  by_cases hm : global x.1.1.vals ⟨p,l⟩ ∈ callsOf x.1.1.vals (x.1.1.sr (.fts p)) (.fts p)
  · rw [if_pos hm]; exact if_pos hm
  · rw [if_neg hm]; exact if_neg hm

open S2795.Budgets (extend)
open Realization (Inputs Safe Kept)

theorem table (x : Pool (Base b)) (i : Index) :
    (input b x.1).H (global x.1.1.vals i) = x.1.2.2.2.1 (inside hb x.1.1 i) := by
  change (if h : global x.1.1.vals i ∈ b.D then x.1.2.2.2.1 ⟨_,h⟩ else 0) = _
  exact dif_pos (hb _ _)

theorem cell (x : Pool (Base b)) (i : Index) (hi : shared i) :
    let a := play hb x
    let q := global a.w.vals i
    (a.w.readAt (.fts i.1) q).getD (a.H q) = atCoin x.2 i := by
  let y := exchange hb x
  have e := stock_entry (pad hb y) i
  rw [pool_id hb] at e
  rw [e]
  have hg : atCoin (pad hb y).2 i = (input b y.1).H (global y.1.1.vals i) := by
    rw [table hb]
    simp only [pad,at_fill,give,if_pos hi]
  rw [hg]
  rfl

theorem frozen (x : Pool (Base b)) :
    let a := play hb x
    a.w.vals = x.1.1.vals ∧ a.pm = x.1.2.1 ∧ a.raw = x.1.2.2.1 ∧
      a.tp = (input b x.1).tp ∧ a.w.av = x.1.1.av ∧ a.w.rt = x.1.1.rt ∧
      ∀ l tr, a.w.sr (.ht l tr) = x.1.1.sr (.ht l tr) := by
  have h : ∀ y : Pool (Base b), let a := input b y.1;
                 let z := fromStreams b (pad hb y);
                 a.w.vals = z.1.1.vals ∧ a.pm = z.1.2.1 ∧ a.raw = z.1.2.2.1 ∧
                  a.tp = (input b z.1).tp ∧ a.w.av = z.1.1.av ∧ a.w.rt = z.1.1.rt ∧
                  ∀ l tr, a.w.sr (.ht l tr) = z.1.1.sr (.ht l tr) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  have he := h (exchange hb x)
  rw [pool_id hb] at he
  exact he

theorem spare (x : Pool (Base b)) (q : Query)
    (hn : ∀ i, global (play hb x).w.vals i = q → ¬ shared i) :
    (play hb x).H q = (input b x.1).H q := by
  let y := exchange hb x
  have he : ∀ d : b.D, d.val = q →
      take y.1.1.vals y.2 y.1.2.2.2.1 d = y.1.2.2.2.1 d := by
    intro d hd
    unfold take
    split
    · rename_i i hi
      exact if_neg (hn i (((pick_eq _).mp hi).trans hd))
    · rfl
  change (input b y.1).H q = _
  have hx : (input b (fromStreams b (pad hb y)).1).H q = (input b y.1).H q := by
    change (if h : q ∈ b.D then take y.1.1.vals y.2 y.1.2.2.2.1 ⟨q,h⟩ else 0) =
      (if h : q ∈ b.D then y.1.2.2.2.1 ⟨q,h⟩ else 0)
    split
    · exact he _ rfl
    · rfl
  rw [pool_id hb] at hx
  exact hx.symm

open S2795.Wire (queryTag wireHMsg queryTag_wireHMsg)
open S2769.SaltCore (hMsgFrameM queryTag_of_hMsgFrameM)

theorem tag (v : CircuitVals) (i : Index) : queryTag (global v i) = 0 := by
  obtain ⟨p,i⟩ := i
  rcases i with ⟨o,b,s,x⟩ | ⟨o,k,s,x⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩
  · exact PkG.tag_guard (halfGuard o b s x)
  · exact PkG.tag_guard (qGuard o k s x)
  · exact PkG.tag_node (pair o b a)
  · exact PkG.tag_node ((tip o k n).node v)

theorem digest (x : Pool (Base b)) (r : S2795.RVal) (m : Message) :
    (play hb x).H (wireHMsg r m) = (input b x.1).H (wireHMsg r m) := by
  refine spare hb x _ fun i he _ => ?_
  have h := tag (play hb x).w.vals i
  rw [he,queryTag_wireHMsg] at h
  exact absurd h (by decide)

variable {a : Inputs} {s : DetSt} {ch : Check}

/-- A closed call always leaves a witness with a subset of the
current signed history, even if an earlier check suppressed the insert. -/
theorem witness (hs : Kept s) {q : Query} (hq : queryTag q = 0)
    (he : openAns a.w a.raw s.sd (s.sw a.words) q = none)
    (hn : Safe a.w ch (a.ask s q).2) :
    ∃ c : Check, c.1 ⊆ s.sd ∧ c.2.2.1 = q ∧ ¬ J3.Guess a.w c := by
  have hm : hMsgFrameM q = none := by
    refine Option.eq_none_iff_forall_ne_some.mpr fun b hb => ?_
    exact absurd (hq.symm.trans (queryTag_of_hMsgFrameM hb)) (by decide)
  have hg := hn.2
  unfold Realization.Inputs.words at he
  simp only [Inputs.ask,J3.callT,he,DetSt.record,hm] at hg
  split at hg
  · rename_i h
    obtain ⟨c,hc,hq⟩ := h
    exact ⟨c,fun _ h => hs.choose_spec.2 c hc _ h,hq,fun g => hg ⟨c,hc,g⟩⟩
  · exact ⟨_,List.Subset.refl _,rfl,fun g => hg ⟨_,List.mem_cons_self,g⟩⟩

theorem guard_reply (hs : Kept s) (g : GuardRead)
    (hn : Safe a.w ch (a.ask s g.q).2) :
    (a.ask s g.q).1 = (a.w.readAt (.fts g.pos) g.q).getD (a.H g.q) := by
  obtain ⟨hn',hr,hw,he⟩ := PkG.guard_apart g
  have h0 : openAns a.w a.raw s.sd (s.sw a.words) g.q =
      openRead a.w (.fts g.pos) g.q (¬ g.hidden s.sd a.w) := by
    simp only [openAns,g.frame_none,hn',hr,hw,he,guardFrame_q]
  have h : ¬ g.hidden s.sd a.w := by
    intro hx
    have hc : openAns a.w a.raw s.sd (s.sw a.words) g.q = none := by
      simp only [h0,openRead,if_neg (not_not.mpr hx)]
    obtain ⟨c,hd,hq,hg⟩ := witness hs (PkG.tag_guard g) hc hn
    have hp := PkG.no_prf (q := g.q) (by rw [PkG.tag_guard]; decide)
    have hm := PkG.no_msg (q := g.q) (by rw [PkG.tag_guard]; decide)
    apply hg
    simp only [J3.Guess,hq,g.frame_none,hn',hr,hw,hp,hm]
    exact ⟨g,rfl,fun e => hx.1 (EdgeK.mono (PkE.hist_mono (fun _ h => hd h) _) e),hx.2⟩
  rw [openRead,if_pos h] at h0
  unfold Inputs.words at h0
  unfold Inputs.ask J3.callT
  rw [h0]
  cases a.w.readAt (.fts g.pos) g.q <;> rfl

theorem half_reply (hs : Kept s) (o : O p) (b : Fin 2) (u : Pair)
    (hn : Safe a.w ch (a.ask s (pair o b u).q).2) :
    (a.ask s (pair o b u).q).1 = (a.w.readAt (.fts p) (pair o b u).q).getD
      (a.H (pair o b u).q) := by
  let d := pair o b u
  have hd : d.Ok := PkF.Menu.ok _ _
  have h0 : openAns a.w a.raw s.sd (s.sw a.words) d.q =
      openRead a.w d.t d.q (¬ EarlyNode s.sd (s.sw a.words) d a.w) := by
    simp only [openAns,PkG.frame_node hd,PkG.nodeFrame_q hd]
  have h : ¬ EarlyNode s.sd (s.sw a.words) d a.w := by
    intro hx
    have hc : openAns a.w a.raw s.sd (s.sw a.words) d.q = none := by
      simp only [h0,openRead,if_neg (not_not.mpr hx)]
    obtain ⟨c,hl,hq,hg⟩ := witness hs (PkG.tag_node d) hc hn
    apply hg
    simp only [J3.Guess,hq,PkG.frame_node hd,PkG.nodeFrame_q hd]
    refine ⟨hx.1,?_⟩
    obtain ⟨n,l,r,he,hi⟩ := hx.2
    refine ⟨n,l,r,he,?_⟩
    have hm := PkE.hist_mono (fun _ h => hl h) p.val
    rcases hi with ⟨hd,hx⟩ | ⟨hd,hx⟩
    · exact .inl ⟨fun he => hd (EdgeK.mono hm he),hx⟩
    · exact .inr ⟨fun he => hd (EdgeK.mono hm he),hx⟩
  rw [openRead,if_pos h] at h0
  unfold Inputs.words at h0
  change (a.ask s d.q).1 = (a.w.readAt d.t d.q).getD (a.H d.q)
  unfold Inputs.ask J3.callT
  rw [h0]
  cases a.w.readAt d.t d.q <;> rfl

theorem shared_reply (x : Pool (Base b)) (i : Index) (hi : shared i)
    (hs : Kept s) (hn : Safe (play hb x).w ch
      ((play hb x).ask s (global (play hb x).w.vals i)).2) :
    ((play hb x).ask s (global (play hb x).w.vals i)).1 = atCoin x.2 i := by
  refine Eq.trans ?_ (cell hb x i hi)
  obtain ⟨p,i⟩ := i
  rcases i with ⟨o,k,s,x'⟩ | ⟨o,k,s,x'⟩ | ⟨o,k,a⟩ | ⟨o,k,n⟩
  · exact guard_reply hs (halfGuard o k s x') hn
  · exact guard_reply hs (qGuard o k s x') hn
  · exact half_reply hs o k a hn
  · cases hi

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open Realization (Bounds Base input hit Safe Kept)
noncomputable section

variable {A R T I K : Type} {x y : Pool A} {j : OwnerSlot}
  {e : Coin ≃ R × WorldAt T I} {l r : Side T I K}

theorem away (h : view (atSlot j e) l r x = view (atSlot j e) l r y) :
    x.1 = y.1 ∧ ∀ i, i ≠ j → x.2 i = y.2 i := by
  have he : (takeSlot j x).1 = (takeSlot j y).1 :=
    congrArg (fun z => z.1.1) h
  refine ⟨congrArg (fun z : Others A => z.1) he,?_⟩
  intro i hi
  let f := Equiv.swap j default
  have hn : f i ≠ default := by
    rw [← show f j = default from Equiv.swap_apply_left _ _]
    exact f.injective.ne hi
  have hc := congrFun (congrArg Prod.snd he) ⟨f i,hn⟩
  change x.2 (f.symm (f i)) = y.2 (f.symm (f i)) at hc
  simpa only [Equiv.symm_apply_apply] using hc

def localView (e : Coin ≃ R × WorldAt T I) (l r : Side T I K) (z : Coin) :=
  ((e z).1,l.peek (e z).2.2.1,r.peek (e z).2.2.2,
    fun i => (e z).2.1.1 (keys l r (e z).2.2 i))

theorem here (h : view (atSlot j e) l r x = view (atSlot j e) l r y) :
    localView e l r (x.2 j) = localView e l r (y.2 j) := by
  have he := congrArg (fun z => (z.1.2,z.2)) h
  change localView e l r (takeSlot j x).2 = localView e l r (takeSlot j y).2 at he
  rw [takeSlot_read,takeSlot_read] at he
  exact he

def visible (p q : HalfCoins) (except : Pair → Prop) : Prop :=
  p.1 = q.1 ∧ p.2.2.1.1 = q.2.2.1.1 ∧ p.2.2.2.1 = q.2.2.2.1 ∧
  ∀ a, ¬ except a → p.2.1.1 a = q.2.1.1 a

theorem side_visible (u : Bool) {p q : HalfCoins}
    (h : (asSide u p).1 = (asSide u q).1)
    (ht : (asSide u p).2.1 = (asSide u q).2.1) :
    visible p q (fun _ => False) := by
  have h1 : (splitTable p.2.1.1).1 = (splitTable q.2.1.1).1 := congrArg (fun z : Residue => z.1) h
  have h2 : (splitTable p.2.1.1).2 = (splitTable q.2.1.1).2 :=
    congrArg (fun z => z.2.2.1) ht
  have e := splitTable.injective (Prod.ext h1 h2)
  have he := congrArg (fun z => z.2.2.2) ht
  cases u
  · exact ⟨he,congrArg (fun z => z.2.1) ht,congrArg (fun z => z.1.1) ht,
      fun a _ => congrFun e a⟩
  · exact ⟨he,congrArg (fun z => z.1.1) ht,congrArg (fun z => z.2.1) ht,
      fun a _ => congrFun e a⟩

theorem root_visible {u : Bool × Bool}
    (h : view (atSlot j (asRoot u)) (half u.1) (half u.2) x =
      view (atSlot j (asRoot u)) (half u.1) (half u.2) y) (b : Fin 2) :
    visible (select b (x.2 j).2) (select b (y.2 j).2) (fun _ => False) := by
  have he := here h
  fin_cases b
  · exact side_visible u.1 (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1.1) he)
  · exact side_visible u.2 (congrArg (fun z => z.1.2) he) (congrArg (fun z => z.2.2.1.1) he)

def insideHalf (x : Pool A) (j : OwnerSlot) (k : Fin 2) (a : Pair) :=
  ProductAt quarter quarter (asHalf k (x.2 j)).2.2 a

theorem half_visible {k : Fin 2}
    (h : view (atSlot j (asHalf k)) quarter quarter x =
      view (atSlot j (asHalf k)) quarter quarter y) (b : Fin 2) :
    visible (select b (x.2 j).2) (select b (y.2 j).2)
      (fun a => b = k ∧ (insideHalf x j k a ∨ insideHalf y j k a)) := by
  have he := here h
  by_cases hb : b = k
  · subst b
    have hu : ∀ a, ¬ (k = k ∧ (insideHalf x j k a ∨ insideHalf y j k a)) →
        (partitionHalf k (x.2 j)).2.1.1 a = (partitionHalf k (y.2 j)).2.1.1 a := by
      intro a hn
      rw [← half_off k _ _ (fun hx => hn ⟨rfl,.inl hx⟩),
        ← half_off k _ _ (fun hy => hn ⟨rfl,.inr hy⟩)]
      exact congrArg (fun z => z.1.1.1 a) he
    fin_cases k <;> exact ⟨congrArg (fun z => z.1.2.2) he,congrArg (fun z => z.2.1.1) he,
      congrArg (fun z => z.2.2.1.1) he,hu⟩
  · have hu : select b (x.2 j).2 = select b (y.2 j).2 := by
      fin_cases b <;> fin_cases k <;> first | exact (hb rfl).elim | exact congrArg (fun z => z.1.2.1) he
    rw [hu]
    exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

def Observed (x y : Pool A) (u v : Query → Prop) :=
  ∀ (i : Index), shared i → ∀ w, ¬ u (global w i) → ¬ v (global w i) →
    atCoin x.2 i = atCoin y.2 i

theorem pair_wire {p : PosN} (o : O p) (b : Fin 2) (a : Pair) (w : CircuitVals) :
    global w ⟨p,.inr (.inr (.inl (o,b,a)))⟩ = Realization.address (slot p o) 1 b.val a :=
  PairSite.node_wire ⟨p,o,1,b⟩ a

theorem observed {u v : Query → Prop}
    (h : ∀ i, i ≠ j → x.2 i = y.2 i)
    (h0 : ∀ b, visible (select b (x.2 j).2) (select b (y.2 j).2)
      (fun a => u (Realization.address j 1 b.val a) ∨ v (Realization.address j 1 b.val a))) :
    Observed x y u v := by
  rintro ⟨p,i⟩ hi w hu hv
  rcases i with ⟨o,b,s,z⟩ | ⟨o,⟨b,k⟩,s,z⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩
  · change (select b (x.2 (slot p o)).2).1 s z = (select b (y.2 (slot p o)).2).1 s z
    by_cases hj : slot p o = j
    · rw [hj,(h0 b).1]
    · rw [h _ hj]
  · change (select k (select b (x.2 (slot p o)).2).2.2).1 s z =
      (select k (select b (y.2 (slot p o)).2).2.2).1 s z
    by_cases hj : slot p o = j
    · rw [hj]
      fin_cases k
      · exact congrArg (fun d : Deck 6 => d s z) (h0 b).2.1
      · exact congrArg (fun d : Deck 6 => d s z) (h0 b).2.2.1
    · rw [h _ hj]
  · change (select b (x.2 (slot p o)).2).2.1.1 a = (select b (y.2 (slot p o)).2).2.1.1 a
    by_cases hj : slot p o = j
    · rw [pair_wire,hj] at hu hv
      rw [hj]
      exact (h0 b).2.2.2 a (not_or.mpr ⟨hu,hv⟩)
    · rw [h _ hj]
  · cases hi

theorem upper {u : Bool × Bool}
    (h : view (atSlot j (asRoot u)) (half u.1) (half u.2) x =
      view (atSlot j (asRoot u)) (half u.1) (half u.2) y) :
    Observed x y
      (hit (atSlot j (asRoot u)) (half u.1) (half u.2) (Realization.address j 0 0) x)
      (hit (atSlot j (asRoot u)) (half u.1) (half u.2) (Realization.address j 0 0) y) := by
  refine observed (away h).2 fun b => ?_
  obtain ⟨h1,h2,h3,h4⟩ := root_visible h b
  exact ⟨h1,h2,h3,fun a _ => h4 a id⟩

theorem lower {k : Fin 2}
    (h : view (atSlot j (asHalf k)) quarter quarter x =
      view (atSlot j (asHalf k)) quarter quarter y) :
    Observed x y
      (hit (atSlot j (asHalf k)) quarter quarter (Realization.address j 1 k.val) x)
      (hit (atSlot j (asHalf k)) quarter quarter (Realization.address j 1 k.val) y) := by
  refine observed (away h).2 fun b => ?_
  obtain ⟨h1,h2,h3,h4⟩ := half_visible h b
  refine ⟨h1,h2,h3,fun a hn => h4 a ?_⟩
  rintro ⟨rfl,hx | hy⟩
  · exact hn (.inl ⟨a,rfl,by rw [at_read]; exact hx⟩)
  · exact hn (.inr ⟨a,rfl,by rw [at_read]; exact hy⟩)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {a c : Check} {u v : Query → Prop}

section
variable {x y : Pool (Base b)}

structure Same (hb : wide b) (x y : Pool (Base b)) : Prop where
  env : x.1 = y.1
  vals : (play hb x).w.vals = (play hb y).w.vals
  ht : ∀ l tr, (play hb x).w.sr (.ht l tr) = (play hb y).w.sr (.ht l tr)
  av : (play hb x).w.av = (play hb y).w.av
  rt : (play hb x).w.rt = (play hb y).w.rt
  top : (play hb x).w.sr topTree = (play hb y).w.sr topTree

theorem same (hb : wide b) (h : x.1 = y.1) : Same hb x y := by
  obtain ⟨hx,_,_,_,ha,hr,ht⟩ := frozen hb x
  obtain ⟨hy,_,_,_,he,hu,hs⟩ := frozen hb y
  rw [h] at hx ha hr ht
  have H := fun l tr => (ht l tr).trans (hs l tr).symm
  exact ⟨h,hx.trans hy.symm,H,ha.trans he.symm,hr.trans hu.symm,H _ _⟩

theorem Same.pk (h : Same hb x y) : (play hb x).w.pk = (play hb y).w.pk := by
  unfold Plant.pk rootPair
  rw [h.vals,h.top,h.rt]

theorem Same.sig (h : Same hb x y) (hw : (play hb x).words = (play hb y).words)
    {g : GoodDigest} (hg : ftsOut (play hb x).w g = ftsOut (play hb y).w g) (r) :
    sigOf (play hb x).w (play hb x).words r g = sigOf (play hb y).w (play hb y).words r g := by
  unfold sigOf
  rw [hw,hg]
  simp only [layerOut,h.vals,h.ht]

theorem Same.signing (h : Same hb x y) (hw : (play hb x).words = (play hb y).words)
    (hg : ∀ g ∈ a.1, g ∈ c.1 → ftsOut (play hb x).w g = ftsOut (play hb y).w g) :
    Realization.Signing (play hb x) (play hb y) a c where
  messages := by rw [(frozen hb x).2.1,(frozen hb y).2.1,h.env]
  key := by
    have he := hw
    unfold Realization.Inputs.words at he
    unfold PkJ.dK
    rw [he]; unfold l3CarryOf; rw [h.vals,h.top]
  digest := by intro r m; rw [digest,digest,h.env]
  shown _ hx hy := h.sig hw (hg _ hx hy)

/-- Search claims still needed after the physical exchange. The oracle
claim excludes steps in the two products and all shared lower wires. -/
structure Search (hb : wide b) (x y : Pool (Base b)) (a c : Check) (u v : Query → Prop) : Prop where
  words : (play hb x).words = (play hb y).words
  fts : ∀ g ∈ a.1, g ∈ c.1 → ftsOut (play hb x).w g = ftsOut (play hb y).w g
  opens : ∀ sd : List GoodDigest, sd ⊆ a.1 → sd ⊆ c.1 → ∀ q, ¬ u q → ¬ v q →
    (∀ i, global (play hb x).w.vals i = q → ¬ shared i) →
    ∀ sw, sw = signedWords (play hb x).words.words sd →
      openAns (play hb x).w (play hb x).raw sd sw q =
        openAns (play hb y).w (play hb y).raw sd sw q

theorem concord (h : x.1 = y.1) (ho : Observed x y u v)
    (hr : Search hb x y a c u v) : Realization.Concord (play hb x) (play hb y) a c u v := by
  have he := same hb h
  refine ⟨he.pk,?_,?_,?_⟩
  · rw [(frozen hb x).2.2.2.1,(frozen hb y).2.2.2.1,h]
  · intro s t q st ks kt hs ht sx sy hu hv
    by_cases hw : ∃ i, global (play hb x).w.vals i = q ∧ shared i
    · obtain ⟨i,rfl,hi⟩ := hw
      have hq := ho i hi _ hu hv
      have hx := shared_reply hb x i hi ks sx
      rw [he.vals] at sy ⊢
      rw [he.vals] at hx
      exact hx.trans (hq.trans (shared_reply hb y i hi kt sy).symm)
    · have hnx : ∀ i, global (play hb x).w.vals i = q → ¬ shared i :=
        fun i e hi => hw ⟨i,e,hi⟩
      have hny : ∀ i, global (play hb y).w.vals i = q → ¬ shared i := he.vals ▸ hnx
      have hh : (play hb x).H q = (play hb y).H q := by rw [spare hb x q hnx,spare hb y q hny,h]
      have hd : s.sd = t.sd := congrArg digests st
      have hc := ht.1
      rw [← hd] at hc
      have hop := hr.opens s.sd hs.1 hc q hu hv hnx _ rfl
      unfold Realization.Inputs.ask J3.callT DetSt.sw
      unfold Realization.Inputs.words at hop
      rw [← hd,hop,hh]
      have he := hr.words
      unfold Realization.Inputs.words at he
      rw [he]; split <;> rfl
  · exact fun _ _ _ e _ _ hs ht => (he.signing hr.words hr.fts).step e _ hs ht

end

def replay (hb : wide b) (e : Pool (Base b) ≃ R × WorldAt T I) (l r : Side T I K)
    (wire : Pair → Query) (priv : Check → Prop) :=
  ∀ x y, view e l r x = view e l r y →
    ∀ a c, priv a → priv c → Search hb x y a c (hit e l r wire x) (hit e l r wire y)

structure Replay (hb : wide b) : Prop where
  root : ∀ j u, replay hb (atSlot j (asRoot u)) (half u.1) (half u.2)
    (Realization.address j 0 0) (Realization.HiddenRoot j u)
  half : ∀ j k, replay hb (atSlot j (asHalf k)) quarter quarter
    (Realization.address j 1 k.val) (Realization.HiddenHalf j k)

theorem physical (h : Replay hb) : Realization.Physical (play hb) where
  load := loads hb
  root j u _ _ hv a c ha hc := concord (away hv).1 (upper hv) (h.root j u _ _ hv a c ha hc)
  lower j k _ _ hv a c ha hc := concord (away hv).1 (lower hv) (h.half j k _ _ hv a c ha hc)

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal

/-! A public losing pair can occur before an unpublished upper input.
Account for a trace with such a probe in the Cartesian event once. -/
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open Realization (Bounds Base input hit Safe Kept trace)
open J8.Extra (first)
open S2795.Red.Gen (unif)
open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

section
variable {A : Type} {t : Trace (Pool A)} {Q : ℕ}

def Miss (t : Trace (Pool A)) (Q : ℕ) (w : Pool A) :=
  ¬ Global (roots t Q) (halves t Q) Q w

/-- At every unsigned position, even off the successful search, every
earlier external probe misses the entire root menu on this event. -/
theorem no_root (hm : Matches t Q) {w : Pool A} (h : Miss t Q w)
    {i : ℕ} {ch : Check} (hu : t.Until Q w i ch)
    (j : OwnerSlot) (hp : ¬ Pub ch.1 ch.2.1 (.fts j.1))
    (ab : Pair) (hq : t.query w i = some (Realization.address j 0 0 ab)) :
    ¬ ProductAt (half false) (half false) (asRoot (false,false) (w.2 j)).2.2 ab := by
  intro hc
  obtain ⟨l,hl⟩ := private_choice j ch.1 0
    (fun e => hp (PkE.edgeK_nonempty e (by decide)))
  obtain ⟨r,hr⟩ := private_choice j ch.1 1
    (fun e => hp (PkE.edgeK_nonempty e (by decide)))
  have hi : i < Q := by obtain ⟨n,hn,hi,-⟩ := hu; exact hi.trans_lt hn
  refine h ⟨j,.inl ⟨(l,r),crossing _ _ _ (hm.upper j (l,r)) hi
    (a := ab) ⟨⟨hq,ch,hu,hl,hr⟩,?_⟩⟩⟩
  rw [at_read]
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hc
  refine ⟨⟨if l then a.swap else a,?_⟩,⟨if r then b.swap else b,?_⟩⟩
  · exact (congrArg node (side_input l (w.2 j).2.1 a)).trans ha
  · exact (congrArg node (side_input r (w.2 j).2.2 b)).trans hb

end

namespace Upper
variable {adv : Adversary Sizes69} {Q : ℕ} (b : Bounds adv Q)

abbrev Other := {t : STree // t ≠ .fts 0} → Stream
abbrev Part := SecretKey × PkACD.StartTab × PkACD.SiteTab × RootTab × Other

def streams (p : PosN) : SrchTab ≃ Stream × Other :=
  (Equiv.arrowCongr (Equiv.swap (STree.fts p) (.fts 0)) (Equiv.refl Stream)).trans
    (Equiv.funSplitAt (STree.fts 0) Stream)

theorem streams_at (p : PosN) (s : SrchTab) : (streams p s).1 = s (.fts p) := by
  simp [streams,Equiv.funSplitAt,Equiv.piSplitAt]

def divide (p : PosN) : Plant ≃ Part × Stream where
  toFun w := ((w.key,(w.draws,w.co),w.av,w.rt,(streams p w.sr).2),(streams p w.sr).1)
  invFun y := ⟨y.1.1,y.1.2.1.1,y.1.2.1.2,y.1.2.2.1,
    (streams p).symm (y.2,y.1.2.2.2.2),y.1.2.2.2.1⟩
  left_inv w := by simp
  right_inv y := by simp

abbrev Aux := Part × MsgTab × CtrTab × (b.D → Raw) × b.tape.Ω
abbrev K := Pool (Aux b)

def split (p : PosN) : Pool (Base b) ≃ K b × Stream where
  toFun x := ((((divide p x.1.1).1,x.1.2),x.2),(divide p x.1.1).2)
  invFun y := (((divide p).symm (y.1.1.1,y.2),y.1.1.2),y.1.2)
  left_inv x := by simp
  right_inv y := by simp

theorem stream_at (p : PosN) (x : Pool (Base b)) :
    (split b p x).2 = x.1.1.sr (.fts p) := streams_at p _

theorem finiteK : Finite (K b) := by
  let : Finite (K b × Stream) := Finite.of_injective _ (split b 0).symm.injective
  exact Finite.of_injective (fun k : K b => (k,((fun _ => 0) : Stream)))
    (fun _ _ h => congrArg Prod.fst h)

variable {b} (hb : wide b)
abbrev log := trace adv Q (play hb)

def alive (p : PosN) (x : Pool (Base b)) :=
  let w := (play hb x).w
  (pairA w.vals (w.sr (.fts p)) (.fts p)).isSome

def target (q : Query) : Pair :=
  match nodeFrame q with
  | some d => (d.a,d.b)
  | none => match wotsFrame q with
    | some (_,_,a,b) => (a,b)
    | none => (0,0)

/-- Only compare two executions when the corresponding unpublished
position has not been signed and no earlier product probe was made. -/
def Candidate (p : PosN) (x : Pool (Base b)) (i : Fin Q) (q : Query) :=
  Miss (log hb) Q x ∧ (log hb).query x i.val = some q ∧
  ∃ ch, (log hb).marked x i.val ch ∧ q = ch.2.2.1 ∧
    first (fun _ z => ch = z) ((log hb).out x) ∧ ¬ Pub ch.1 ch.2.1 (.fts p) ∧
    q ∈ callsOf (play hb x).w.vals ((play hb x).w.sr (.fts p)) (.fts p) ∧
    ((∃ d : NodeCall, nodeFrame q = some d ∧ d.t = .fts p ∧ 3 ≤ d.k) ∨
      ∃ f n a b, wotsFrame q = some (f,n,a,b) ∧ f.sub = .fts p)

def sameBit (p : PosN) (x y : Pool (Base b)) :=
  (split b p x).1 = (split b p y).1 ∧ alive hb p x = alive hb p y

def predict (p : PosN) (k : K b) (z : Bool) (i : Fin Q) : Pair :=
  Classical.epsilon fun u => ∃ x q, Candidate hb p x i q ∧
    (split b p x).1 = k ∧ alive hb p x = z ∧ u = target q

end Upper
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
noncomputable section

def High (q : Query) :=
  (∀ c : NodeCall, c.Ok → q = c.q → 3 ≤ c.k) ∧ (∀ g : GuardRead, q ≠ g.q)

def Source (h : Hash) (q : Query) := ∃ d e : NodeCall, d.Ok ∧ e.Ok ∧
  2 ≤ d.k ∧ 2 ≤ e.k ∧ d.q ≠ e.q ∧
    (merkleNodeOf (h d.q),merkleNodeOf (h e.q)) = target q

variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 2)

theorem no_chain (hq : High q) :
    ∀ n o d i s x, o < posU p.val → d < 2 → i < 2^(d+1) → s+n ≤ cap 0 d →
      q ∉ asked h (ftsChainM p.val 0 o d i s n x)
  | 0,_,_,_,_,_,_,_,_,_ => by rw [ftsChainM,asked_pure]; simp
  | n+1,o,d,i,s,x,ho,hd,hi,hs => by
    let g : GuardRead := ⟨p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨s,by change s < cap 0 d; omega⟩,x⟩
    rw [ftsChainM,asked_bind,asked_hQuery,List.mem_append,List.mem_singleton]
    exact not_or.mpr ⟨hq.2 g,no_chain hq n o d i (s+1) _ ho hd hi (by omega)⟩

theorem entry (hq : High q) {k i : ℕ} (hi : i < 2^(K0-k)) {r : Query}
    (hm : q ∈ entryLog h C k i r) : q = r := by
  rw [entryLog,List.mem_append,List.mem_singleton,(below_ctx ..).finish] at hm
  refine hm.resolve_right ?_
  match k with
  | 0 =>
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change q ∉ asked h (ftsChainSaveM p.val 0 (i/4) 1 (i%4) 0 _)
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact no_chain hq _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 4)) (by omega)
  | 1 =>
    rw [show K0-1 = posULog p.val+1 by omega,pow_succ'] at hi
    change q ∉ asked h (ftsChainSaveM p.val 0 (i/2) 0 (i%2) 0 _)
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact no_chain hq _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 2)) (by omega)
  | _+2 => exact List.not_mem_nil

theorem output {t : Tr} {k i : ℕ} {a : Node} (ht : All FShape t k i)
    (hk : k < K0) (hi : i < 2^(K0-k)) (hk' : 2 ≤ k) (hm : a ∈ E h C t k i) :
    ∃ d : NodeCall, d.Ok ∧ d.i = i ∧ d.k = k ∧ merkleNodeOf (h d.q) = a := by
  cases t with
  | tip => exact absurd ht.2 (by omega)
  | join b n l r =>
    obtain ⟨⟨u,w⟩,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨⟨T,k,i,0,u,w⟩,⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩,rfl,rfl,?_⟩
    unfold jv joinOut finishAt
    rw [(below_ctx ..).ask _ hk,(below_ctx ..).finish]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [Nat.add_comm 2 k]
    rfl

theorem siblings {k i : ℕ} {t u : Tr} {l r : Node}
    (ht : All FShape t (k-1) (2*i)) (hu : All FShape u (k-1) (2*i+1))
    (hk : k ≤ K0) (hi : i < 2^(K0-k)) (hk' : 3 ≤ k)
    (hl : l ∈ E h C t (k-1) (2*i)) (hr : r ∈ E h C u (k-1) (2*i+1))
    (he : target q = (l,r)) : Source h q := by
  have hi' : 2*i+1 < 2^(K0-(k-1)) := by
    rw [show K0-(k-1) = K0-k+1 by omega,pow_succ]
    omega
  obtain ⟨d,hd,di,dk,dx⟩ := output ht (by omega) (by omega) (by omega) hl
  obtain ⟨e,he',ei,ek,ex⟩ := output hu (by omega) hi' (by omega) hr
  refine ⟨d,e,hd,he',by omega,by omega,?_,by rw [dx,ex,he]⟩
  intro eq
  have h := congrArg NodeCall.i (PkACD.nodeCall_inj hd he' eq)
  omega

theorem source_log (hq : High q) :
    ∀ {t : Tr} {k i : ℕ} {s : St}, All FShape t k i → k < K0 → i < 2^(K0-k) →
      Pre h C t k i s → q ∈ (lt s).log h C k i → Source h q
  | .tip _,_,_,.join ..,_,_,_,hs,_ => hs.elim
  | .join ..,_,_,.tip _,_,_,_,hs,_ => hs.elim
  | .tip n,k,i,.tip seen,ht,hk,hi,hs,hm => by
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hm
    have hh := entry hq hi he
    have h0 := ht.2; subst k
    rw [(below_ctx ..).ask _ hk,(below_ctx ..).lv] at hh
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    let t : Tip := ⟨p,i,a,hi,((List.mem_range.mp ha).trans_le hs.1).trans_eq ht.1⟩
    exact absurd (hq.1 _ (t.ok v) hh) (by change ¬ 3 ≤ 0; decide)
  | .join b n l r,k,i,.join ps L R xs ys qs,ht,hk,hi,hs,hm => by
    simp only [lt,Lt.log,List.mem_append] at hm
    have hk0 : 0 < k := ht.1
    have hi' : 2*i+1 < 2^(K0-(k-1)) := by
      rw [show K0-(k-1) = K0-k+1 by omega,pow_succ]
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hm
      have hh := entry hq hi he
      rw [(below_ctx ..).ask _ hk] at hh
      let d : NodeCall := ⟨T,k,i,0,a.1,a.2⟩
      have hd : d.Ok := ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      change q = d.q at hh
      have hk3 : 3 ≤ k := hq.1 _ hd hh
      obtain ⟨m,_,e,_⟩ := hs.1
      rw [e,List.map_map] at ha
      simp only [Function.comp_def,List.map_id_fun'] at ha
      obtain ⟨_,hl,hr⟩ := mem_disc _ _ _ _ _ (List.mem_of_mem_take ha)
      exact siblings ht.2.1 ht.2.2 hk.le hi hk3 (List.mem_of_mem_take hl)
        (List.mem_of_mem_take hr) (by rw [target,hh,PkG.nodeFrame_q hd])
    · exact source_log hq ht.2.1 (by omega) (by omega) hs.2.1 hm
    · exact source_log hq ht.2.2 (by omega) hi' hs.2.2 hm

theorem sub_log (hq : High q) {t u : Tr} {l r : St}
    (ht : All FShape t (K0-1) 0) (hu : All FShape u (K0-1) 1)
    (hl : Pre h C t (K0-1) 0 l) (hr : Pre h C u (K0-1) 1 r)
    (hm : q ∈ (lt l).log h C (K0-1) 0 ++ (lt r).log h C (K0-1) 1) : Source h q := by
  have he : 2^(K0-(K0-1)) = 2 := by rw [show K0-(K0-1) = 1 by omega]; rfl
  rcases List.mem_append.mp hm with hm | hm
  · exact source_log hq ht (by omega) (by rw [he];decide) hl hm
  · exact source_log hq hu (by omega) (by rw [he];decide) hr hm

theorem decoded_msg (x y : Node) :
    target ((C).ask K0 0 0 x y) = (x,y) := by
  have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf v T) 0 0 x y
  rw [ftsLeaf_sub] at hh
  have hn := (PkG.no_circuit (q := msgQ (ftsLeaf p) x y) (by rw [Unsent4.msg_tag]; decide)).2.1
  change target ((C).ask (T).height 0 0 x y) = _
  rw [show (C).ask (T).height 0 0 x y = _ from hh,target,hn,msgQ,
    PkG.wotsFrame_wotsQuery _ (by decide)]

theorem retry (hq : High q) {b : Nat} {t u : Tr}
    (ht : All FShape t (K0-1) 0) (hu : All FShape u (K0-1) 1) (A : Judge) :
    ∀ (n j m s : Nat) (H : Half), Flt h C b t u K0 0 m s H →
      (∀ s' < s, (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length ≤ m) →
      q ∈ asked h (tryM C A restU b t u K0 n j H) → Source h q
  | 0,_,_,_,_,_,_,hm => by cases hm
  | n+1,j,m,s,H,f,hs,hm => by
    obtain ⟨hl,hf⟩ := fill_spec h C (b := b) (next_spec h C t (K0-1) (2*0))
      (next_spec h C u (K0-1) (2*0+1)) m (t.cap + u.cap) H s f hs (Nat.le_add_right _ _)
    rw [tryM,asked_bind] at hm
    generalize evalWithAnswerFn h (fillM b (nextM C t (K0-1) (2*0))
      (nextM C u (K0-1) (2*0+1)) (t.cap+u.cap) H) = z at hl hf hm
    obtain ⟨ok,⟨l,r,xs,ys,ps⟩⟩ := z
    rcases List.mem_append.mp hm with hm | hm
    · have hq' := hl.mem_iff.mp (List.mem_append_left _ hm)
      rcases hf with ⟨_,_,_,g,_⟩ | ⟨_,_,gl,gr,_⟩
      · exact sub_log hq ht hu g.l.pre g.r.pre hq'
      · exact sub_log hq ht hu gl gr hq'
    rcases hf with ⟨_,hne,s',g,hs'⟩ | ⟨_,he,_⟩
    · dsimp only at hne g hm
      obtain ⟨a,ps,rfl⟩ := List.exists_cons_of_ne_nil hne
      dsimp only at hm
      rw [asked_bind,asked_hQuery,evalWithAnswerFn_hQuery] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain rfl := List.mem_singleton.mp hm
        have hxy := g.gq a (List.mem_cons_self ..)
        refine siblings (v := v) (i := 0) (k := K0) ht hu le_rfl (by simp) (by unfold posULog; omega)
          (l := a.1.val) (r := a.2.val) ?_ ?_ (decoded_msg ..)
        · apply List.mem_of_mem_take (i := (s'+1)/2)
          rw [← g.xs]; exact List.mem_map.mpr ⟨_,hxy.1,rfl⟩
        · apply List.mem_of_mem_take (i := s'/2)
          rw [← g.ys]; exact List.mem_map.mpr ⟨_,hxy.2,rfl⟩
      split_ifs at hm
      · cases hm
      · cases hm
      have hh := g.q
      have hlen : m < (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (le_of_not_gt hn)] at hh
        cases hh
      rw [List.drop_eq_getElem_cons hlen,List.map_cons] at hh
      exact retry hq ht hu A n _ (m+1) s' ⟨l,r,xs,ys,ps⟩
        ⟨g.l,g.r,g.xs,g.ys,(List.cons.inj hh).2,g.gx,g.gy,
         fun p h => g.gq p (List.mem_cons_of_mem _ h),g.lx,g.ly,hlen⟩
        (fun j hj => (hs' j hj).trans (Nat.le_succ m)) hm
    · dsimp only at he hm
      subst ps
      cases hm

theorem source (hq : High q) (hm : q ∈ asked h (treeProg v T)) : Source h q := by
  have eq : treeProg v T =
      fullU C (accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0) (T).shape (T).height := by
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,ctx]
  rw [eq,STree.height] at hm
  have hs : All FShape (T).shape K0 0 := fshape _ _ _ _
  cases et : (T).shape with
  | tip => rw [et] at hs; exact absurd hs.2 (by omega)
  | join b n t u =>
    rw [et] at hs hm
    have i0 := inv_init h C (.join b n t u) K0 0
    have e0 : ta h C b t u K0 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_,_,_,_,i0⟩ := i0
    rw [e0] at i0
    exact retry hq hs.2.1 hs.2.2 _ n _ 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) hm

theorem separate (d : NodeCall) (hd : d.Ok) (hk : 2 ≤ d.k) :
    pick (wires v p) d.q = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun i h => ?_
  have he : address v i = d.q := (pick_eq _).mp h
  rcases i with ⟨o,b,s,x⟩ | ⟨o,k,s,x⟩ | ⟨o,b,a⟩ | ⟨o,k,n⟩ <;>
    simp only [address] at he
  · have hh := PkG.nodeFrame_q hd
    rw [← he,(PkG.guard_apart _).1] at hh
    cases hh
  · have hh := PkG.nodeFrame_q hd
    rw [← he,(PkG.guard_apart _).1] at hh
    cases hh
  · have hh : 1 = d.k :=
      congrArg NodeCall.k (PkACD.nodeCall_inj (PkF.Menu.ok ⟨p,o,1,b⟩ a) hd he)
    omega
  · have hh : 0 = d.k :=
      congrArg NodeCall.k (PkACD.nodeCall_inj ((tip o k n).ok v) hd he)
    omega

open PkF.HT.Trace (TwoIn avoid mem_tape)

def masked (v : CircuitVals) (p : PosN) (f : Stream) (z : Raw) : Hash :=
  fun q => (fixedLeaf v q).getD
    (if q ∈ callsOf v f (.fts p) then stream f ((callsOf v f (.fts p)).idxOf q) else z)

theorem masked_log (f : Stream) (z : Raw) :
    asked (masked v p f z) (treeProg v T) = (treeRun v f T).tape := by
  refine (Memo.replay (fixedLeaf v) (stream f) (treeProg v T) [] (masked v p f z) ?_ ?_).2
  · intro q _ r h
    simp [masked,h]
  · intro i q h
    change (callsOf v f T)[i]? = some q at h
    obtain ⟨hm,he⟩ := index _ (Memo.callsOf_once v f T) h
    simp only [masked,Memo.callsOf_fresh hm,Option.getD_none,if_pos hm,he]

theorem actual (f : Stream) {z : Raw} (d : NodeCall) (hd : d.Ok)
    {a : Node} (hx : merkleNodeOf z ≠ a)
    (he : merkleNodeOf (masked v p f z d.q) = a) :
    d.q ∈ callsOf v f T := by
  by_contra hn
  simp only [masked,fixedLeaf,PkG.frame_node hd,Option.getD_none,if_neg hn] at he
  exact hx he

theorem upper_read (f : Stream) (z : Raw) (c : Bank) (d : NodeCall)
    (hd : d.Ok) (hk : 2 ≤ d.k) (hm : d.q ∈ callsOf v f T) :
    masked v p f z d.q = stream ((shuffle v p (f,c)).1) ((callsOf v f T).idxOf d.q) := by
  rw [masked,Memo.callsOf_fresh hm,Option.getD_none,if_pos hm,
    at_key (wires v p) v T (f,extract p c) (List.getElem?_idxOf hm),separate d hd hk]
  rfl

open Realization (Bounds Base)
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}

theorem high {x : Pool (Base b)} {i} (hc : Candidate hb p x i q) : High q := by
  obtain ⟨_,_,ch,_,_,_,_,hm,hd⟩ := hc
  rcases hd with ⟨d,hd,_,hk⟩ | ⟨f,n,a,b,hf,hs⟩
  · refine ⟨fun e he h => ?_,fun g h => ?_⟩
    · rw [h,PkG.nodeFrame_q he] at hd
      cases hd
      exact hk
    · rw [h,(PkG.guard_apart g).1] at hd
      cases hd
  · rw [← hs] at hm
    have e := PkG.msg_frame hf hm
    have ht : queryTag q ≠ 0 := by rw [e,Unsent4.msg_tag]; decide
    exact ⟨fun d _ hd => (ht ((congrArg queryTag hd).trans (PkG.tag_node d))).elim,
      fun g hg => ht ((congrArg queryTag hg).trans (PkG.tag_guard g))⟩

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper

/-! Only the first reads of node addresses can supply either input.
The search makes at most 2^16 of these, even on failure. Partition the
residual stream online by the kind of address, preserving its uniform law.
This saves 2^10 for a pair of indices. Paying for both success bits at
each of 2^37 positions therefore costs at most 2^28 times the old mass. -/

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
open Realization (Bounds Base)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Pack
variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 2)

def nodeKey (q : Query) := (nodeFrame q).isSome
def count (ks : List Query) := (ks.filter nodeKey).length

theorem append (ks ls : List Query) : count (ks ++ ls) = count ks + count ls := by
  simp [count]

theorem chain (o d i s n : ℕ) (x : Node) (ho : o < posU p.val)
    (hd : d < 2) (hi : i < 2^(d+1)) (hs : s+n ≤ cap 0 d) :
    count (asked h (ftsChainM p.val 0 o d i s n x)) = 0 := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    let g : GuardRead := ⟨p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨s,by change s < cap 0 d; omega⟩,x⟩
    rw [ftsChainM,asked_bind,asked_hQuery,append,ih _ _ (by omega)]
    change count [g.q] + 0 = 0
    simp [count,nodeKey,(PkG.guard_apart g).1]

theorem finish {k i : ℕ} (hi : i < 2^(K0-k)) (r : Query) :
    count (asked h ((C).finish k i (h r))) = 0 := by
  rw [(below_ctx ..).finish]
  match k with
  | 0 =>
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change count (asked h (ftsChainSaveM p.val 0 (i/4) 1 (i%4) 0 _)) = 0
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact chain _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 4)) (by omega)
  | 1 =>
    rw [show K0-1 = posULog p.val+1 by omega,pow_succ'] at hi
    change count (asked h (ftsChainSaveM p.val 0 (i/2) 0 (i%2) 0 _)) = 0
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact chain _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 2)) (by omega)
  | _+2 => rfl

theorem entries {α : Type} {k i : ℕ} (hi : i < 2^(K0-k)) (f : α → Query) (xs : List α) :
    count (xs.flatMap fun x => entryLog h C k i (f x)) ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,append,entryLog,append,finish hi,List.length_cons]
    have : count [f x] ≤ 1 := List.length_filter_le _ _
    omega

theorem pre : ∀ {t k i s}, All FShape t k i → k ≤ K0 → i < 2^(K0-k) → Pre h C t k i s →
    count ((lt s).log h C k i) ≤ t.lazyAt (fun _ => 1) k
  | .tip r, k, i, .tip seen, _, _, hi, e => by
    rw [lt,Lt.log,Tr.lazyAt,mul_one]
    exact (entries hi _ _).trans (by rw [List.length_range]; exact e.1)
  | .join b n tl tr, k, i, .join seen l r xs ys q, ht, hh, hi, e => by
    obtain ⟨⟨m, hm, he, _⟩, el, er⟩ := e
    have hk : 0 < k := ht.1
    have hj : 2*i+1 < 2^(K0-(k-1)) := by
      rw [show K0-(k-1) = K0-k+1 by omega,pow_succ]; omega
    rw [lt,Lt.log,append,append,Tr.lazyAt,mul_one,← add_assoc]
    refine add_le_add (add_le_add ((entries hi _ _).trans ?_) (pre ht.2.1 (by omega) (by omega) el))
      (pre ht.2.2 (by omega) hj er)
    rw [List.length_map,he,List.length_map,List.length_take]
    exact (min_le_left ..).trans hm
  | .tip _, _, _, .join .., _, _, _, e => e.elim
  | .join .., _, _, .tip _, _, _, _, e => e.elim

def spent (H : Half) :=
  count ((lt H.l).log h C (K0-1) 0 ++ (lt H.r).log h C (K0-1) 1)

theorem spent_le {l r : Tr} (hl : All FShape l (K0-1) 0) (hr : All FShape r (K0-1) 1)
    (H : Half) (el : Pre h C l (K0-1) 0 H.l) (er : Pre h C r (K0-1) 1 H.r) :
    spent (h := h) (v := v) (p := p) H ≤ l.lazyAt (fun _ => 1) (K0-1) + r.lazyAt (fun _ => 1) (K0-1) := by
  have hc : 2^(K0-(K0-1)) = 2 := by rw [show K0-(K0-1) = 1 by omega]; rfl
  rw [spent,append]
  exact add_le_add (pre hl (by omega) (by omega) el) (pre hr (by omega) (by omega) er)

theorem offer (a b : Node) : count [(C).ask K0 0 0 a b] = 0 := by
  have he : (C).ask K0 0 0 a b = msgQ (ftsLeaf p) a b := by
    simp only [ctx,ctxU,upCtx,ftsLeaf_sub,STree.height,if_true]; rfl
  rw [he]
  have hn := (PkG.no_circuit (q := msgQ (ftsLeaf p) a b)
    (by rw [Unsent4.msg_tag]; decide)).2.1
  simp [count,nodeKey,hn]

theorem limit {b : Nat} {t u : Tr}
    (ht : All FShape t (K0-1) 0) (hu : All FShape u (K0-1) 1) (A : Judge) :
    ∀ (n j m s : Nat) (H : Half), Flt h C b t u K0 0 m s H →
      (∀ s' < s, (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length ≤ m) →
      count (asked h (tryM C A restU b t u K0 n j H)) + spent (h := h) (v := v) (p := p) H ≤
        t.lazyAt (fun _ => 1) (K0-1) + u.lazyAt (fun _ => 1) (K0-1)
  | 0,_,_,_,H,f,_ => by
    rw [tryM,asked_pure,show count [] = 0 from rfl,zero_add]
    exact spent_le ht hu H f.l.pre f.r.pre
  | n+1,j,m,s,H,f,hs => by
    obtain ⟨hl,hf⟩ := fill_spec h C (b := b) (next_spec h C t (K0-1) (2*0))
      (next_spec h C u (K0-1) (2*0+1)) m (t.cap + u.cap) H s f hs (Nat.le_add_right _ _)
    have pay := (hl.filter nodeKey).length_eq
    rw [← count,← count,append] at pay
    unfold spent
    rw [tryM,asked_bind,append,add_right_comm,pay]
    generalize evalWithAnswerFn h (fillM b (nextM C t (K0-1) (2*0))
      (nextM C u (K0-1) (2*0+1)) (t.cap+u.cap) H) = z at hf ⊢
    obtain ⟨ok,⟨l,r,xs,ys,ps⟩⟩ := z
    rw [add_comm]
    rcases hf with ⟨_,hne,s',g,hs'⟩ | ⟨_,he,gl,gr,_⟩
    · dsimp only at hne g
      obtain ⟨a,ps,rfl⟩ := List.exists_cons_of_ne_nil hne
      dsimp only
      rw [asked_bind,asked_hQuery,append,offer,zero_add]
      have hbound := spent_le ht hu ⟨l,r,xs,ys,a::ps⟩ g.l.pre g.r.pre
      split_ifs
      · rw [asked_pure,show count [] = 0 from rfl,zero_add]; exact hbound
      · rw [asked_pure,show count [] = 0 from rfl,zero_add]; exact hbound
      have hh := g.q
      have hlen : m < (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (le_of_not_gt hn)] at hh
        cases hh
      rw [List.drop_eq_getElem_cons hlen,List.map_cons] at hh
      exact limit ht hu A n _ (m+1) s' ⟨l,r,xs,ys,ps⟩
        ⟨g.l,g.r,g.xs,g.ys,(List.cons.inj hh).2,g.gx,g.gy,
         fun p h => g.gq p (List.mem_cons_of_mem _ h),g.lx,g.ly,hlen⟩
        (fun j hj => (hs' j hj).trans (Nat.le_succ m))
    · dsimp only at he
      subst ps
      dsimp only [restU]
      rw [asked_pure,show count [] = 0 from rfl,zero_add]
      exact spent_le ht hu ⟨l,r,xs,ys,[]⟩ gl gr

theorem tape (h : Hash) :
    count (asked h (treeProg v T)) ≤ 65536 := by
  have eq : treeProg v T =
      fullU C (accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0) (T).shape (T).height := by
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,ctx]
  rw [eq,STree.height]
  have hs : All FShape (T).shape K0 0 := fshape _ _ _ _
  have hn : (T).shape.lazyHard (fun _ => 1) K0 ≤ 65536 := by
    have lo : 4 ≤ posULog p.val := Nat.le_add_right _ _
    have hi := posULog_le p.val
    change (ftsShape (posULog p.val)).lazyHard (fun _ => 1) K0 ≤ 65536
    generalize posULog p.val = k at lo hi ⊢
    interval_cases k <;> decide +kernel
  cases et : (T).shape with
  | tip => rw [et] at hs; exact absurd hs.2 (by omega)
  | join b n t u =>
    rw [et] at hs hn
    have i0 := inv_init h C (.join b n t u) K0 0
    have e0 : ta h C b t u K0 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_,_,_,_,i0⟩ := i0
    rw [e0] at i0
    exact (Nat.le_add_right _ _).trans ((limit hs.2.1 hs.2.2 _ n SKIP_K 0 0 _ i0
      (fun _ h => absurd h (Nat.not_lt_zero _))).trans hn)

theorem sizes (f : Stream) :
    count (callsOf v f T) ≤ 65536 ∧ (callsOf v f T).length ≤ 1500000 := by
  have hm := Memo.realizes (fixedLeaf v) (stream f) (treeProg v T)
  constructor
  · have hh := tape (v := v) (p := p) (Memo.oracle (fixedLeaf v) (stream f) (callsOf v f T))
    unfold callsOf treeRun at hh
    rw [hm.2] at hh
    refine le_trans ?_ hh
    apply List.Subperm.length_le
    exact List.Nodup.subperm ((Memo.callsOf_once v f T).filter nodeKey) fun {q} hq => by
      obtain ⟨hq,he⟩ := List.mem_filter.mp hq
      exact List.mem_filter.mpr ⟨(PkF.HT.Trace.mem_tape _ _ _ [] hq).resolve_left List.not_mem_nil,he⟩
  · unfold callsOf treeRun treeProg
    rw [up_fts]
    let w := ftsLeaf p
    have hc : Bud.One (ctxU w (ctxOf v w.sub)) := Bud.one_up (Memo.one v w.sub) _ _ _ _
    have hw : ∀ h, Bud.Weigh h (ctxU w (ctxOf v w.sub)) (Memo.weight w.sub) :=
      fun h => Memo.weigh h v w.sub
    have hh := Memo.fullU_len (fixedLeaf v) (stream f) _ (accU (skipOK w.l.val) w.l.val 0)
      _ hc hw w.sub.shape w.sub.height
    exact hh.1.trans (hh.2.trans (PkF.HT.enough _))

/-- The destination of a first read depends only on the prefix up to that read. -/
def dest (ks : List Query) (q : Query) : ℕ :=
  if nodeKey q then (ks.filter nodeKey).idxOf q else 65536 + ks.idxOf q

theorem prefix_dest {ks ls : List Query} (h : ks <+: ls) (hm : q ∈ ks) :
    dest ls q = dest ks q := by
  obtain ⟨l,rfl⟩ := h
  unfold dest
  split
  · rename_i h
    rw [List.filter_append,List.idxOf_append_of_mem (List.mem_filter.mpr ⟨hm,h⟩)]
  · rw [List.idxOf_append_of_mem hm]

theorem key_lt {ks : List Query} (hs : count ks ≤ 65536) (hm : q ∈ ks) (hq : nodeKey q) :
    dest ks q < 65536 := by
  rw [dest,if_pos hq]
  exact (List.idxOf_lt_length_iff.mpr (List.mem_filter.mpr ⟨hm,hq⟩)).trans_le hs

theorem diff {ks : List Query} {r : Query} (hm : q ∈ ks) (hn : r ∈ ks)
    (he : ks.idxOf q = ks.idxOf r) : q = r := by
  have hh := List.getElem?_idxOf hm
  rw [he,List.getElem?_idxOf hn] at hh
  exact Option.some.inj hh.symm

theorem relocation (ks : List Query) (hs : count ks ≤ 65536) (hl : ks.length ≤ 1500000) :
    ∃ e : Equiv.Perm TimeN, ∀ q ∈ ks, (e ⟨ks.idxOf q % TIMES,Nat.mod_lt _ (by decide)⟩).val = dest ks q := by
  let I := {q // q ∈ ks}
  let : Finite I := Finite.of_injective (fun i : I => (⟨ks.idxOf i.val,List.idxOf_lt_length_iff.mpr i.2⟩ : Fin ks.length))
    (fun a b e => Subtype.ext (diff a.2 b.2 (congrArg Fin.val e)))
  let f (i : I) : TimeN := ⟨ks.idxOf i.val,(List.idxOf_lt_length_iff.mpr i.2).trans_le (hl.trans (by decide))⟩
  let g (i : I) : TimeN := ⟨dest ks i.val,by
    by_cases h : nodeKey i.val
    · exact (key_lt hs i.2 h).trans (by decide)
    · rw [dest,if_neg h]; have := (List.idxOf_lt_length_iff.mpr i.2).trans_le hl
      unfold TIMES; omega⟩
  have hg : Function.Injective g := by
    intro i j e
    have he : dest ks i.val = dest ks j.val := congrArg Fin.val e
    apply Subtype.ext
    by_cases hi : nodeKey i.val <;> by_cases hj : nodeKey j.val
    · simp only [dest,hi,hj,if_true] at he
      exact diff (List.mem_filter.mpr ⟨i.2,hi⟩) (List.mem_filter.mpr ⟨j.2,hj⟩) he
    · have h := key_lt hs i.2 hi
      rw [he,dest,if_neg hj] at h; omega
    · have h := key_lt hs j.2 hj
      rw [← he,dest,if_neg hi] at h; omega
    · rw [dest,dest,if_neg hi,if_neg hj] at he
      exact diff i.2 j.2 (Nat.add_left_cancel he)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g
    (fun a b e => Subtype.ext (diff a.2 b.2 (congrArg Fin.val e))) hg
  refine ⟨e,fun q hq => ?_⟩
  have hh := congrArg Fin.val (he ⟨q,hq⟩)
  simpa only [Nat.mod_eq_of_lt (f ⟨q,hq⟩).isLt,f,g] using hh

def order (ks : List Query) : Equiv.Perm TimeN :=
  if h : count ks ≤ 65536 ∧ ks.length ≤ 1500000 then (relocation ks h.1 h.2).choose
  else Equiv.refl _

def pack (ks : List Query) (f : Stream) : Stream := f ∘ (order ks).symm

theorem placed_at {ks : List Query} (hs : count ks ≤ 65536 ∧ ks.length ≤ 1500000)
    (hm : q ∈ ks) (f : Stream) : stream (pack ks f) (dest ks q) = stream f (ks.idxOf q) := by
  have he : (order ks ⟨ks.idxOf q % TIMES,Nat.mod_lt _ (by decide)⟩).val = dest ks q := by
    rw [order,dif_pos hs]
    exact (relocation ks hs.1 hs.2).choose_spec _ hm
  rw [← he,stream,pack]
  simp only [Nat.mod_eq_of_lt (Fin.isLt _),Fin.eta,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem memo_prefix (C0 : Memo.Fixed) (s z : ℕ → Raw) {α : Type}
    (P : OracleComp HashSpec α) :
    ∀ ks, (∀ ls q, ls <+: (Memo.run C0 s P ks).keys → ls <+: (Memo.run C0 z P ks).keys →
      q ∈ ls → s (ls.idxOf q) = z (ls.idxOf q)) →
    Memo.run C0 s P ks = Memo.run C0 z P ks := by
  induction P using OracleComp.inductionOn with
  | pure _ => intros; rfl
  | query_bind q k ih =>
    intro ks h
    rw [Memo.query,Memo.query] at h ⊢
    have e : Memo.answer C0 s ks q = Memo.answer C0 z ks q := by
      unfold Memo.answer
      cases he : C0 q with
      | some => rfl
      | none =>
        have hm : q ∈ Memo.insert C0 ks q := by by_cases hq : q ∈ ks <;> simp [Memo.insert,he,hq]
        have hi : (Memo.insert C0 ks q).idxOf q = ks.idxOf q := by
          by_cases hq : q ∈ ks
          · simp [Memo.insert,hq]
          · simp [Memo.insert,he,hq,List.idxOf_append]
        have hh := h _ _ (Memo.extends_keys C0 s _ _) (Memo.extends_keys C0 z _ _) hm
        rw [hi] at hh
        exact hh
    rw [e] at h ⊢
    rw [ih _ _ h]

def logs (v : CircuitVals) (p : PosN) (y : Bundle) :=
  callsOf v ((shuffle v p).symm y).1 (.fts p)

theorem encoded (x : Bundle) {ls : List Query} (hl : ls <+: callsOf v x.1 T) (hq : q ∈ ls) :
    stream x.1 (ls.idxOf q) =
      ((pick (wires v p) q).map (extract p (shuffle v p x).2)).getD
        (stream (pack (callsOf v x.1 T) (shuffle v p x).1) (dest ls q)) := by
  have he := at_key (wires v p) v T (part p x) (List.getElem?_idxOf (hl.subset hq))
  have hs : part p (shuffle v p x) = placed (wires v p) v T (part p x) :=
    part_insert x _
  rw [← hs] at he
  rw [← prefix_dest hl hq,placed_at (sizes x.1) (hl.subset hq)]
  have hi : (callsOf v x.1 T).idxOf q = ls.idxOf q := by
    obtain ⟨l,e⟩ := hl
    rw [← e,List.idxOf_append_of_mem hq]
  rw [← hi]; exact he

theorem same_logs (x y : Bundle)
    (hc : (shuffle v p x).2 = (shuffle v p y).2)
    (hf : pack (callsOf v x.1 T) (shuffle v p x).1 =
      pack (callsOf v y.1 T) (shuffle v p y).1) :
    callsOf v x.1 T = callsOf v y.1 T := by
  refine congrArg Memo.Run.keys (memo_prefix _ _ _ _ _ fun ls q hx hy hm => ?_)
  rw [encoded x hx hm,encoded y hy hm,hc,hf]

def compact (v : CircuitVals) (p : PosN) (c : Bank) (f : Stream) :=
  pack (logs v p (f,c)) f

theorem compact_inj (v : CircuitVals) (p : PosN) (c : Bank) :
    Function.Injective (compact v p c) := by
  intro f g h
  have he : logs v p (f,c) = logs v p (g,c) := by
    apply same_logs ((shuffle v p).symm (f,c)) ((shuffle v p).symm (g,c))
    · simp
    · simp only [Equiv.apply_symm_apply]; exact h
  unfold compact at h
  rw [he] at h
  exact (order _).symm.surjective.injective_comp_right h

def perm (v : CircuitVals) (p : PosN) (c : Bank) : Equiv.Perm Stream :=
  Equiv.ofBijective _ ⟨compact_inj v p c,Finite.injective_iff_surjective.mp (compact_inj v p c)⟩

def Short (f : Stream) (a : Pair) :=
  ∃ i j : Fin 65536, i ≠ j ∧ merkleNodeOf (f (i.castLE (by decide))) = a.1 ∧
    merkleNodeOf (f (j.castLE (by decide))) = a.2

theorem packed_read (f : Stream) (z : Raw) (c : Bank) (d : NodeCall)
    (hd : d.Ok) (hk : 2 ≤ d.k) (hm : d.q ∈ callsOf v f T) :
    dest (callsOf v f T) d.q < 65536 ∧
    merkleNodeOf (stream (pack (callsOf v f T) (shuffle v p (f,c)).1) (dest (callsOf v f T) d.q)) =
      merkleNodeOf (masked v p f z d.q) := by
  refine ⟨key_lt (sizes _).1 hm (by rw [nodeKey,PkG.nodeFrame_q hd]; rfl),?_⟩
  rw [upper_read f z c d hd hk hm,placed_at (sizes _) hm]

theorem short (f : Stream) (c : Bank) (hq : High q) (hm : q ∈ callsOf v f T) :
    Short (pack (callsOf v f T) (shuffle v p (f,c)).1) (target q) := by
  obtain ⟨z,hx,hy⟩ := PkF.HT.Trace.avoid (target q).1 (target q).2
  have ht := (PkF.HT.Trace.mem_tape (fixedLeaf v) (stream f) (treeProg v T) [] hm).resolve_left List.not_mem_nil
  have ht' : q ∈ asked (masked v p f z) (treeProg v T) := by rw [masked_log]; exact ht
  obtain ⟨d,e,hd,he,hk,hl,hne,hde⟩ := source hq ht'
  obtain ⟨ha,hb⟩ := Prod.ext_iff.mp hde
  have h1 := actual f d hd hx ha
  have h2 := actual f e he hy hb
  obtain ⟨hi,hx⟩ := packed_read f z c d hd hk h1
  obtain ⟨hj,hy⟩ := packed_read f z c e he hl h2
  replace hx := hx.trans ha
  replace hy := hy.trans hb
  unfold stream at hx hy
  simp only [Nat.mod_eq_of_lt (hi.trans (by decide : 65536 < TIMES))] at hx
  simp only [Nat.mod_eq_of_lt (hj.trans (by decide : 65536 < TIMES))] at hy
  refine ⟨⟨_,hi⟩,⟨_,hj⟩,?_,hx,hy⟩
  intro h
  have hh : dest (callsOf v f T) d.q = dest (callsOf v f T) e.q := congrArg Fin.val h
  have ha' : nodeKey d.q := by rw [nodeKey,PkG.nodeFrame_q hd]; rfl
  have hb' : nodeKey e.q := by rw [nodeKey,PkG.nodeFrame_q he]; rfl
  simp only [dest,ha',hb',if_true] at hh
  exact hne (diff (List.mem_filter.mpr ⟨h1,ha'⟩) (List.mem_filter.mpr ⟨h2,hb'⟩) hh)

open PkF.HT.Trace (union_one answers_unif)
open ShrincsGolfCandidate.Match (pr pr_card pr_mono pr_equiv ex_prod ex_le_ex)
open S2795.Red (Gen.prob_uniform)
theorem small (a : Pair) : pr (fun f => Short f a) ≤ Top.m / 1024 := by
  classical
  have hh : Pr[fun f => Short f a | $ᵗ Stream] ≤
      (65536 : ℝ≥0∞) * (65536 * (mM * mM)) := by
    unfold Short
    have hc : (65536 : ℝ≥0∞) = ((65536 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hc]
    refine union_one _ _ fun i => union_one _ _ fun j => ?_
    by_cases hij : i = j
    · rw [probEvent_eq_zero_iff.mpr fun w _ h => h.1 hij]; exact bot_le
    · exact (probEvent_mono fun w _ h => h.2).trans (answers_unif
        (fun e => hij (Fin.ext (congrArg (fun u : TimeN => u.val) e)))
        (A := fun x => merkleNodeOf x = a.1) (B := fun x => merkleNodeOf x = a.2)
        (J3.Mass.mass_mM a.1) (J3.Mass.mass_mM a.2))
  have hg : (65536 : ℝ≥0∞) * (65536 * (mM * mM)) = mG / 1024 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
    unfold mG TIMES
    push_cast
    ring
  rw [hg,← J8.Extra.twoInputs_eq,Security.ofQ,Gen.prob_uniform,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype] at hh
  refine (ENNReal.ofReal_le_ofReal_iff (div_nonneg Top.m_nonneg (by norm_num))).mp ?_
  rw [pr_card,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  · exact hh
  · exact_mod_cast Fintype.card_pos

variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}

theorem hit (x : Pool (Base b)) (i : Fin Q) (hc : Candidate hb p x i q) :
    Short (compact x.1.1.vals p (fun j => x.2 (p,j)) (x.1.1.sr (.fts p))) (target q) := by
  have hh := high hc
  obtain ⟨_,_,ch,_,_,_,_,hm,_⟩ := hc
  let y := pad hb (exchange hb x)
  have he : fromStreams b y = x := pool_id hb x
  rw [← he]
  let v := y.1.1.vals
  let z := bundle y.1.1.sr y.2 p
  change Short (compact v p (shuffle v p z).2 (shuffle v p z).1) _
  unfold compact logs
  rw [Prod.mk.eta,Equiv.symm_apply_apply]
  exact short (v := v) (p := p) z.1 z.2 hh hm

def Queries (hb : wide b) := ∀ p i x y q r, Candidate hb p x i q → Candidate hb p y i r →
  sameBit hb p x y → q = r

theorem predict_eq (h : Queries hb) {x i} (hx : Candidate hb p x i q) :
    predict hb p (split b p x).1 (alive hb p x) i = target q := by
  unfold predict
  let P := fun u => ∃ y r, Candidate hb p y i r ∧
    (split b p y).1 = (split b p x).1 ∧ alive hb p y = alive hb p x ∧ u = target r
  obtain ⟨y,r,hy,hk,ha,he⟩ := Classical.epsilon_spec (p := P) ⟨_,x,q,hx,rfl,rfl,rfl⟩
  exact he.trans (congrArg target (h p i y x r q hy hx ⟨hk,ha⟩))

theorem tick [Fintype (Base b)] (h : Queries hb) (i : Fin Q) :
    pr (fun x => ∃ p q, Candidate hb p x i q) ≤ (J8.Extra.top : ℝ) := by
  have := finiteK b
  let : Fintype (K b) := Fintype.ofFinite _
  let : Nonempty (K b) := ⟨(split b 0 (Classical.arbitrary _)).1⟩
  refine (union_all (fun p x => ∃ q, Candidate hb p x i q) (2 * (Top.m / 1024)) ?_).trans ?_
  · intro p
    rw [← pr_equiv (split b p).symm]
    refine Match.pr_prod_le _ _ fun k => ?_
    let v := ((split b p).symm (k,fun _ => 0)).1.1.vals
    let e := perm v p (fun j => k.2 (p,j))
    let P (z : Bool) (f : Stream) := Short (e f) (predict hb p k z i)
    have hu := union_all P (Top.m/1024) (fun z =>
      (pr_equiv e (fun f => Short f (predict hb p k z i))).le.trans (small _))
    rw [Fintype.card_bool,Nat.cast_ofNat] at hu
    refine le_trans (pr_mono ?_) hu
    rintro f ⟨q,hq⟩
    let x := (split b p).symm (k,f)
    refine ⟨alive hb p x,?_⟩
    have hh := hit x i hq
    have hp := predict_eq h hq
    have hk : split b p x = (k,f) := Equiv.apply_symm_apply _ _
    rw [← stream_at,hk,← hp,hk] at hh
    exact hh
  · rw [show Fintype.card PosN = 2^37 from Fintype.card_fin _,Nat.cast_pow,Nat.cast_ofNat,← Top.top_eq]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right ?_)
    · ring
    · have := Top.m_nonneg
      unfold rate
      positivity

open J8.Extra (first)
open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind)

theorem covered (hm : Matches (log hb) Q) (x : Pool (Base b))
    (h : first J8.bothHidden ((log hb).out x) ∨ first J8.unpublished ((log hb).out x)) :
    Global (roots (log hb) Q) (halves (log hb) Q) Q x ∨
    ∃ i : Fin Q, ∃ p q, Candidate hb p x i q := by
  rcases h with h | h
  · exact .inl (covers _ _ hm x h)
  refine or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨hb0,hr,l,ch,r,eq,ng,hg,p,hp,hk,hd⟩ := h
  have hc : ch ∈ ((log hb).out x).2.2.checks := by
    rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨n,hq,hn',he⟩ := hm.paid x ch hc
  exact ⟨⟨n,hq⟩,p,ch.2.2.1,hn,he,ch,hn',rfl,⟨hb0,hr,l,ch,r,eq,ng,hg,rfl⟩,hp,hk,hd⟩

theorem paid (hr : Replay hb) (hq : Queries hb) : PairReplay adv Q := by
  let : Fintype (Base b) := Fintype.ofFinite _
  have hn : ∃ _ : Pool (Base b), True := ⟨Classical.arbitrary _,trivial⟩
  have hm := Realization.matches_trace adv Q (physical hr)
  constructor
  let E (w : Pool (Base b)) := first J8.bothHidden ((log hb).out w) ∨
    first J8.unpublished ((log hb).out w)
  have he : Pr[fun r => first J8.bothHidden r ∨ first J8.unpublished r | detExp Q adv] =
      Pr[E | S2795.Red.Gen.unif (fun _ => True) hn] := by
    rw [probEvent_eq_ev_ind,Realization.law b (exchange hb) hn,probEvent_eq_ev_ind]
    rfl
  rw [he]
  refine (probEvent_mono (fun w _ hw => covered hm w hw)).trans
    ((probEvent_or_le _ _ _).trans (add_le_add (global_unif _ _ _ hn) ?_))
  rw [unif_pr,Security.ofQ,← ENNReal.ofReal_natCast Q,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hu := union_all (fun i x => ∃ p q, Candidate hb p x i q) J8.Extra.top (tick hq)
  rw [Fintype.card_fin] at hu
  exact ENNReal.ofReal_le_ofReal hu
end Pack
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
open Realization (Bounds Base)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

/-! Recover the origin of each evaluated FTS query. This includes failed
searches, so the argument uses the precondition of the last fill even
when there is no winning pair. -/
namespace AuditLog
variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 2)
open PkF.Menu (Box Side)

theorem quarter {t i x} (ht : All FShape t 0 i) (hx : x ∈ E h C t 0 i) :
    ∃ n, PkF.Menu.quarter h C i n = x := by
  cases t with
  | join => exact absurd ht.1 (lt_irrefl _)
  | tip =>
    obtain ⟨n,hn,he⟩ := List.mem_map.mp hx
    exact ⟨⟨n,(List.mem_range.mp hn).trans_eq ht.1⟩,he⟩

theorem side {k t i x} (ht : All FShape t (k-1) i) (hx : x ∈ E h C t (k-1) i) :
    PkF.Menu.Side h C k i x := by
  constructor <;> rintro rfl
  · exact quarter ht hx
  cases t with
  | tip => exact absurd ht.2 Nat.one_ne_zero
  | join =>
    obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp hx
    obtain ⟨_,ha,hb⟩ := mem_disc _ _ _ _ _ (List.mem_of_mem_take hab)
    obtain ⟨l,rfl⟩ := quarter ht.2.1 (List.mem_of_mem_take ha)
    obtain ⟨r,rfl⟩ := quarter ht.2.2 (List.mem_of_mem_take hb)
    exact ⟨(l,r),e⟩

def SharedAt (v : CircuitVals) (q : Query) := ∃ i, global v i = q ∧ shared i

theorem gkey (o : O p) (d : Fin 2) (i : Fin (2^(d.val+1))) (s : Fin (cap 0 d.val)) (x : X) :
    SharedAt v (GuardRead.q ⟨p,o,d,i,s,node x⟩) := by
  fin_cases d
  · exact ⟨⟨p,.inl (o,i,s,x)⟩,rfl,rfl⟩
  · let k : Qtr := (⟨i.val/2,by have hi : i.val < 4 := i.isLt; omega⟩,⟨i.val%2,by omega⟩)
    have he : ix k = i := Fin.ext (by simp only [ix,k]; omega)
    exact ⟨⟨p,.inr (.inl (o,k,s,x))⟩,congrArg (fun a =>
      GuardRead.q ⟨p,o,1,a,s,node x⟩) he,rfl⟩

theorem guards : ∀ n o d i s (x : X), o < posU p.val → d < 2 → i < 2^(d+1) →
    s+n ≤ cap 0 d → q ∈ asked h (ftsChainM p.val 0 o d i s n (node x)) → SharedAt v q
  | 0,_,_,_,_,_,_,_,_,_,e => by cases e
  | n+1,o,d,i,s,x,ho,hd,hi,hs,e => by
    rw [ftsChainM,asked_bind,asked_hQuery,evalWithAnswerFn_hQuery] at e
    rcases List.mem_append.mp e with hq|hq
    · obtain rfl := List.mem_singleton.mp hq
      exact gkey ⟨o,ho⟩ ⟨d,hd⟩ ⟨i,hi⟩ ⟨s,by change s < cap 0 d; omega⟩ x
    · rw [ftsRed,if_neg (by simp),← node_red] at hq
      exact guards n o d i _ _ ho hd hi (by omega) hq

def Unguarded (v : CircuitVals) (q : Query) :=
  (¬ SharedAt v q) ∨ ∃ d : NodeCall, d.Ok ∧ d.q = q

theorem read (hn : Unguarded v q) {k i : ℕ} (hk : k < K0) (hi : i < 2^(K0-k)) {r : Query}
    (hm : q ∈ entryLog h C k i r) : q = r := by
  rcases hn with hn | ⟨d,hd,rfl⟩
  case inr => exact PkF.Menu.entry h _ (below_ctx ..) hd hk hi hm
  rw [entryLog,List.mem_append,List.mem_singleton,(below_ctx ..).finish] at hm
  refine hm.resolve_right fun he => hn ?_
  match k with
  | 0 =>
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change q ∈ asked h (ftsChainSaveM p.val 0 (i/4) 1 (i%4) 0 _) at he
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _),← node_red] at he
    exact guards _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 4)) (by omega) he
  | 1 =>
    rw [show K0-1 = posULog p.val+1 by omega,pow_succ'] at hi
    change q ∈ asked h (ftsChainSaveM p.val 0 (i/2) 0 (i%2) 0 _) at he
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _),← node_red] at he
    exact guards _ _ _ _ _ _ (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 2)) (by omega) he
  | _+2 => cases he

def Listed (h : Hash) (v : CircuitVals) (p : PosN) (q : Query) :=
  (∃ d : NodeCall, d.Ok ∧ d.t = .fts p ∧ d.q = q ∧ Box h (ctx v p) d) ∨
    ∃ a b, q = msgQ (ftsLeaf p) a b

theorem source_log (hq : Unguarded v q) :
    ∀ {t : Tr} {k i : ℕ} {s : St}, All FShape t k i → k < K0 → i < 2^(K0-k) →
      Pre h C t k i s → q ∈ (lt s).log h C k i → Listed h v p q
  | .tip _,_,_,.join ..,_,_,_,hs,_ => hs.elim
  | .join ..,_,_,.tip _,_,_,_,hs,_ => hs.elim
  | .tip n,k,i,.tip seen,ht,hk,hi,hs,hm => by
    obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hm
    have hh := read hq hk hi he
    have h0 := ht.2; subst k
    rw [(below_ctx ..).ask _ hk,(below_ctx ..).lv] at hh
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    let t : Tip := ⟨p,i,a,hi,((List.mem_range.mp ha).trans_le hs.1).trans_eq ht.1⟩
    exact .inl ⟨_,t.ok v,rfl,hh.symm,⟨by simp [PkF.Menu.Side,Tip.node],by simp [PkF.Menu.Side,Tip.node]⟩⟩
  | .join b n l r,k,i,.join ps L R xs ys qs,ht,hk,hi,hs,hm => by
    simp only [lt,Lt.log,List.mem_append] at hm
    have hk0 : 0 < k := ht.1
    have hi' : 2*i+1 < 2^(K0-(k-1)) := by
      rw [show K0-(k-1) = K0-k+1 by omega,pow_succ]
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hm
      have hh := read hq hk hi he
      rw [(below_ctx ..).ask _ hk] at hh
      let d : NodeCall := ⟨T,k,i,0,a.1,a.2⟩
      have hd : d.Ok := ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      change q = d.q at hh
      obtain ⟨m,_,e,_⟩ := hs.1
      rw [e,List.map_map] at ha
      simp only [Function.comp_def,List.map_id_fun'] at ha
      obtain ⟨_,hl,hr⟩ := mem_disc _ _ _ _ _ (List.mem_of_mem_take ha)
      exact .inl ⟨d,hd,rfl,hh.symm,side ht.2.1 (List.mem_of_mem_take hl),
        side ht.2.2 (List.mem_of_mem_take hr)⟩
    · exact source_log hq ht.2.1 (by omega) (by omega) hs.2.1 hm
    · exact source_log hq ht.2.2 (by omega) hi' hs.2.2 hm

theorem sub_log (hq : Unguarded v q) {t u : Tr} {l r : St}
    (ht : All FShape t (K0-1) 0) (hu : All FShape u (K0-1) 1)
    (hl : Pre h C t (K0-1) 0 l) (hr : Pre h C u (K0-1) 1 r)
    (hm : q ∈ (lt l).log h C (K0-1) 0 ++ (lt r).log h C (K0-1) 1) : Listed h v p q := by
  have he : 2^(K0-(K0-1)) = 2 := by rw [show K0-(K0-1) = 1 by omega]; rfl
  rcases List.mem_append.mp hm with hm | hm
  · exact source_log hq ht (by omega) (by rw [he];decide) hl hm
  · exact source_log hq hu (by omega) (by rw [he];decide) hr hm

theorem retry (hq : Unguarded v q) {b : Nat} {t u : Tr}
    (ht : All FShape t (K0-1) 0) (hu : All FShape u (K0-1) 1) (A : Judge) :
    ∀ (n j m s : Nat) (H : Half), Flt h C b t u K0 0 m s H →
      (∀ s' < s, (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length ≤ m) →
      q ∈ asked h (tryM C A restU b t u K0 n j H) → Listed h v p q
  | 0,_,_,_,_,_,_,hm => by cases hm
  | n+1,j,m,s,H,f,hs,hm => by
    obtain ⟨hl,hf⟩ := fill_spec h C (b := b) (next_spec h C t (K0-1) (2*0))
      (next_spec h C u (K0-1) (2*0+1)) m (t.cap + u.cap) H s f hs (Nat.le_add_right _ _)
    rw [tryM,asked_bind] at hm
    generalize evalWithAnswerFn h (fillM b (nextM C t (K0-1) (2*0))
      (nextM C u (K0-1) (2*0+1)) (t.cap+u.cap) H) = z at hl hf hm
    obtain ⟨ok,⟨l,r,xs,ys,ps⟩⟩ := z
    rcases List.mem_append.mp hm with hm | hm
    · have hq' := hl.mem_iff.mp (List.mem_append_left _ hm)
      rcases hf with ⟨_,_,_,g,_⟩ | ⟨_,_,gl,gr,_⟩
      · exact sub_log hq ht hu g.l.pre g.r.pre hq'
      · exact sub_log hq ht hu gl gr hq'
    rcases hf with ⟨_,hne,s',g,hs'⟩ | ⟨_,he,_⟩
    · dsimp only at hne g hm
      obtain ⟨a,ps,rfl⟩ := List.exists_cons_of_ne_nil hne
      dsimp only at hm
      rw [asked_bind,asked_hQuery,evalWithAnswerFn_hQuery] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain rfl := List.mem_singleton.mp hm
        have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf v T) 0 0 a.1.val a.2.val
        rw [ftsLeaf_sub] at hh
        exact .inr ⟨_,_,hh⟩
      split_ifs at hm
      · cases hm
      · cases hm
      have hh := g.q
      have hlen : m < (disc (S2769.agree b) (E h C t (K0-1) 0) (E h C u (K0-1) 1) s').length := by
        by_contra hn
        rw [List.drop_eq_nil_of_le (le_of_not_gt hn)] at hh
        cases hh
      rw [List.drop_eq_getElem_cons hlen,List.map_cons] at hh
      exact retry hq ht hu A n _ (m+1) s' ⟨l,r,xs,ys,ps⟩
        ⟨g.l,g.r,g.xs,g.ys,(List.cons.inj hh).2,g.gx,g.gy,
         fun p h => g.gq p (List.mem_cons_of_mem _ h),g.lx,g.ly,hlen⟩
        (fun j hj => (hs' j hj).trans (Nat.le_succ m)) hm
    · dsimp only at he hm
      subst ps
      cases hm

theorem source (hq : Unguarded v q) (hm : q ∈ asked h (treeProg v T)) : Listed h v p q := by
  have eq : treeProg v T =
      fullU C (accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0) (T).shape (T).height := by
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,ctx]
  rw [eq,STree.height] at hm
  have hs : All FShape (T).shape K0 0 := fshape _ _ _ _
  cases et : (T).shape with
  | tip => rw [et] at hs; exact absurd hs.2 (by omega)
  | join b n t u =>
    rw [et] at hs hm
    have i0 := inv_init h C (.join b n t u) K0 0
    have e0 : ta h C b t u K0 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _)
      (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
    obtain ⟨_,_,_,_,i0⟩ := i0
    rw [e0] at i0
    exact retry hq hs.2.1 hs.2.2 _ n _ 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) hm

theorem queried {w : Plant} (hr : PkF.Menu.Reproduces w p h)
    (hm : q ∈ callsOf w.vals (w.sr T) T) : q ∈ asked h (treeProg w.vals T) := by
  rw [hr.2]
  exact (PkF.HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr T))
    (treeProg w.vals T) [] hm).resolve_left List.not_mem_nil

theorem from_calls {w : Plant} (hr : PkF.Menu.Reproduces w p h) (hq : ¬ SharedAt w.vals q)
    (hm : q ∈ callsOf w.vals (w.sr T) T) : Listed h w.vals p q :=
  source (.inl hq) (queried hr hm)

theorem boxed {d : NodeCall} (hd : d.Ok) (hm : d.q ∈ asked h (treeProg v T)) :
    Box h (ctx v p) d := by
  rcases source (.inr ⟨d,hd,rfl⟩) hm with ⟨c,hc,_,he,hb⟩ | ⟨a,b,he⟩
  · obtain rfl := PkACD.nodeCall_inj hc hd he
    exact hb
  · exact absurd ((PkG.tag_node _).symm.trans ((congrArg queryTag he).trans
      (Unsent4.msg_tag ..))) (by decide)
end AuditLog

open Realization (Inputs Safe Kept)
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {p : PosN} {x y : Pool (Base b)} {a c : Check}

/-! Resampling one residual stream can affect the message decoder through
the success bit. For an unsigned position, all signed words and disclosed
answers agree once this bit is fixed, up to the first product probe. -/
namespace MatchBit

theorem away_stream {s r : SrchTab} (h : (streams p s).2 = (streams p r).2)
    {t : STree} (ht : t ≠ .fts p) : s t = r t := by
  let e := Equiv.swap (STree.fts p) (.fts 0)
  have hn : e t ≠ .fts 0 := by
    rw [← show e (.fts p) = .fts 0 from Equiv.swap_apply_left ..]
    exact e.injective.ne ht
  have he := congrFun h ⟨e t,hn⟩
  change s (e.symm (e t)) = r (e.symm (e t)) at he
  simpa only [Equiv.symm_apply_apply] using he

theorem sr (hb : wide b) (x : Pool (Base b)) (r : PosN) :
    (play hb x).w.sr (.fts r) =
      ((shuffle x.1.1.vals r).symm (x.1.1.sr (.fts r),fun j => x.2 (r,j))).1 := by rfl

structure Sync (hb : wide b) (p : PosN) (x y : Pool (Base b)) : Prop where
  other : x.1.2 = y.1.2
  deck : x.2 = y.2
  vals : (play hb x).w.vals = (play hb y).w.vals
  av : (play hb x).w.av = (play hb y).w.av
  rt : (play hb x).w.rt = (play hb y).w.rt
  remote : ∀ t, t ≠ .fts p → (play hb x).w.sr t = (play hb y).w.sr t
  bit : alive hb p x = alive hb p y

theorem split_vals (h : sameBit hb p x y) : x.1.1.vals = y.1.1.vals := by
  have hp := congrArg (fun z : K b => z.1.1) h.1
  have hd : x.1.1.draws = y.1.1.draws := congrArg (fun z : Part => z.2.1.1) hp
  have hc : x.1.1.co = y.1.1.co := congrArg (fun z : Part => z.2.1.2) hp
  have hv : x.1.1.av = y.1.1.av := congrArg (fun z : Part => z.2.2.1) hp
  unfold Plant.vals Plant.gs
  rw [hd,hc,hv]

theorem sync (h : sameBit hb p x y) : Sync hb p x y := by
  have fx := frozen hb x
  have fy := frozen hb y
  have hp := congrArg (fun z : K b => z.1.1) h.1
  have hv := split_vals h
  have hd : x.2 = y.2 := congrArg (fun z : K b => z.2) h.1
  have hm : (streams p x.1.1.sr).2 = (streams p y.1.1.sr).2 :=
    congrArg (fun z : Part => z.2.2.2.2) hp
  have ha : x.1.1.av = y.1.1.av := congrArg (fun z : Part => z.2.2.1) hp
  have hr : x.1.1.rt = y.1.1.rt := congrArg (fun z : Part => z.2.2.2.1) hp
  refine ⟨congrArg (fun z : K b => z.1.2) h.1,hd,fx.1.trans (hv.trans fy.1.symm),
    fx.2.2.2.2.1.trans (ha.trans fy.2.2.2.2.1.symm),
    fx.2.2.2.2.2.1.trans (hr.trans fy.2.2.2.2.2.1.symm),?_,h.2⟩
  intro t hn
  cases t with
  | ht l tr => exact (fx.2.2.2.2.2.2 l tr).trans ((away_stream hm hn).trans (fy.2.2.2.2.2.2 l tr).symm)
  | fts r =>
    rw [sr hb x r,sr hb y r,hv,hd,away_stream hm hn]

theorem Sync.ht (e : Sync hb p x y) (l tr) :
    (play hb x).w.sr (.ht l tr) = (play hb y).w.sr (.ht l tr) := e.remote _ (by simp)

theorem Sync.top (e : Sync hb p x y) :
    (play hb x).w.sr topTree = (play hb y).w.sr topTree := e.ht _ _

theorem Sync.word (e : Sync hb p x y) (f : WotsLeaf) (hn : f.sub ≠ .fts p) :
    (play hb x).words f = (play hb y).words f := by
  simp only [Inputs.words,wordsOf,e.vals,e.remote _ hn]

theorem Sync.success (e : Sync hb p x y) (f : WotsLeaf) :
    ((play hb x).words f).isSome = ((play hb y).words f).isSome := by
  by_cases hn : f.sub = .fts p
  · simp only [Inputs.words,wordsOf,Option.isSome_map,wordU_isSome,← pairA_some (sub_up f),hn]
    exact e.bit
  · rw [e.word f hn]

theorem unsigned {sd : List GoodDigest} {sw : Words} (hp : ¬ Pub sd sw (.fts p))
    {g : GoodDigest} (hg : g ∈ sd) : posFin g.pos ≠ p := by
  intro e
  exact hp ⟨g.ch,g.pos,congrArg Fin.val e,hg⟩

theorem other_tree {z : HTPos} (hn : posFin z ≠ p) (l : Fin 4) :
    (wotsLeafAt l z).sub ≠ .fts p := by
  rcases l with ⟨_|n,h⟩
  · rw [show (⟨0,h⟩ : Fin 4) = 0 from rfl, SignU.sub_zero]
    exact fun e => hn (STree.fts.inj e)
  · rw [SignU.sub_succ z (by omega : n < 3)]
    simp

theorem Sync.signing (e : Sync hb p x y) (hp : ¬ Pub a.1 a.2.1 (.fts p)) :
    Realization.Signing (play hb x) (play hb y) a c where
  messages := by rw [(frozen hb x).2.1,(frozen hb y).2.1,e.other]
  key := by
    funext z
    have he (u : HTPos) : AliveAt (play hb x).words u = AliveAt (play hb y).words u := by
      simp only [AliveAt,e.success]
    unfold Inputs.words at he
    have ht : l3CarryOf (play hb x).w.vals (play hb x).w.sr =
        l3CarryOf (play hb y).w.vals (play hb y).w.sr := by unfold l3CarryOf; rw [e.vals,e.top]
    unfold PkJ.dK PkJ.decKey
    rw [ht]
    refine congrArg (fun f : GoodDigest → Bool => Option.filter f _) ?_
    funext g
    exact decide_eq_decide.mpr (he _).to_iff
  digest := by intro r m; rw [digest,digest]; simp only [Realization.input,e.other]
  shown g hg _ r := by
    have hn := unsigned hp hg
    have hne : STree.fts (posFin g.pos) ≠ .fts p := fun h => hn (STree.fts.inj h)
    have hedge (r : Nat) : edgeOut (play hb x).w g r = edgeOut (play hb y).w g r := by
      funext d
      simp only [edgeOut,Plant.guardAt,Plant.start,Plant.input,Plant.selected,Plant.searchHash,
        e.vals,e.remote _ hne]
    have hf : ftsOut (play hb x).w g = ftsOut (play hb y).w g := by
      simp only [ftsOut,hedge,Plant.input,Plant.selected,
        e.vals,e.remote _ hne]
    rw [sigOf,sigOf,hf]
    apply congrArg encodeSig
    apply SignU.mkSig_congr
    intro l hl
    simp only [dif_pos hl,e.word _ (other_tree hn ⟨l,hl⟩),layerOut,e.vals,e.ht]

theorem absent {sd : List GoodDigest} {sw : Words} (hp : ¬ Pub sd sw (.fts p))
    (W : Words) (f : WotsLeaf) (hf : f.sub = .fts p) : signedWords W sd f = none := by
  apply if_neg
  rintro ⟨g,hg,e⟩
  exact other_tree (unsigned hp hg) f.l ((congrArg WotsLeaf.sub e.symm).trans hf)

theorem Sync.signed (e : Sync hb p x y) {sd : List GoodDigest} {sw : Words}
    (hp : ¬ Pub sd sw (.fts p)) :
    signedWords (play hb x).words.words sd = signedWords (play hb y).words.words sd := by
  funext f
  by_cases hn : f.sub = .fts p
  · rw [absent hp _ f hn,absent hp _ f hn]
  · simp only [signedWords,CWords.words,e.word f hn]

theorem no_guard {w : Plant} {g : GuardRead} (hn : ¬ AuditLog.SharedAt w.vals g.q) :
    w.readAt (.fts g.pos) g.q = none := by
  apply if_neg
  intro hm
  rcases AuditLog.from_calls (PkF.Menu.reproduces w g.pos) hn hm with ⟨d,hd,_,eq,_⟩ | ⟨a,b,he⟩
  · have e := PkG.nodeFrame_q hd
    rw [eq,(PkG.guard_apart g).1] at e
    cases e
  · exact absurd ((PkG.tag_guard g).symm.trans ((congrArg queryTag he).trans
      (Unsent4.msg_tag ..))) (by decide)

def bad (p : PosN) (x : Pool (Base b)) (q : Query) :=
  ∃ (o : O p) (ab : Pair), q = Realization.address (slot p o) 0 0 ab ∧
    ProductAt (half false) (half false) (asRoot (false,false) (x.2 (slot p o))).2.2 ab

theorem bad_root (hb : wide b) (x : Pool (Base b)) (o : O p) (ab : Pair)
    (hm : ((PairSite.mk p o 0 0).node ab).q ∈ callsOf
      (play hb x).w.vals ((play hb x).w.sr (.fts p)) (.fts p)) :
    bad p x ((PairSite.mk p o 0 0).node ab).q := by
  obtain ⟨h,hr,hz⟩ := loads hb x p o
  refine ⟨o,ab,PairSite.node_wire _ _,hit_root h _ p o hz (false,false) ab ?_⟩
  exact AuditLog.boxed (PkF.Menu.ok _ _) (AuditLog.queried hr hm)

theorem one {d : NodeCall} (hd : d.Ok) (ht : d.t = .fts p) (hk : d.k = 1) (v : CircuitVals) :
    AuditLog.SharedAt v d.q := by
  rcases d with ⟨t,k,i,n,a,b⟩
  dsimp only at ht hk
  subst t k
  have hn : n = 0 := hd.2.2 rfl
  subst n
  have hi : i < 2^(posULog p.val+2-1) := hd.1.2
  rw [show posULog p.val+2-1 = posULog p.val+1 from rfl,pow_succ'] at hi
  let o : O p := ⟨i/2,Nat.div_lt_of_lt_mul hi⟩
  let j : Fin 2 := ⟨i%2,by omega⟩
  have e : pair o j (a,b) = ⟨.fts p,1,i,0,a,b⟩ := by
    change NodeCall.mk _ 1 (2 * (i/2) + i%2) _ _ _ = _
    rw [Nat.div_add_mod]
  exact ⟨⟨p,.inr (.inr (.inl (o,j,(a,b))))⟩,congrArg NodeCall.q e,rfl⟩

theorem two {d : NodeCall} (hd : d.Ok) (ht : d.t = .fts p) (hk : d.k = 2)
    (hm : d.q ∈ callsOf (play hb x).w.vals ((play hb x).w.sr (.fts p)) (.fts p)) :
    bad p x d.q := by
  rcases d with ⟨t,k,i,n,a,b⟩
  dsimp only at ht hk
  subst t k
  have hn0 : n = 0 := hd.2.2 rfl
  subst n
  have hi : i < 2^(posULog p.val+2-2) := hd.1.2
  let o : O p := ⟨i,hi⟩
  have e : (PairSite.mk p o 0 0).node (a,b) = ⟨.fts p,2,i,0,a,b⟩ := by
    change NodeCall.mk _ 2 (1*i+0) _ _ _ = _
    rw [one_mul,Nat.add_zero]
  rw [← e] at hm ⊢
  exact bad_root hb x o (a,b) hm

theorem masked {d : NodeCall} (hd : d.Ok) (ht : d.t = .fts p)
    (hn : ¬ AuditLog.SharedAt (play hb x).w.vals d.q) (hu : ¬ bad p x d.q)
    {sd : List GoodDigest} {sw : Words} (hp : ¬ Pub sd sw (.fts p)) :
    openRead (play hb x).w d.t d.q (¬ EarlyNode sd sw d (play hb x).w) = none := by
  unfold openRead
  split
  · rename_i he
    rw [ht]
    apply if_neg
    intro hm
    have h1 : d.k ≠ 1 := fun hk => hn (one hd ht hk _)
    have h2 : d.k ≠ 2 := fun hk => hu (two hd ht hk hm)
    apply he
    refine ⟨ht.symm ▸ hm,?_⟩
    rw [ht]
    generalize d.k = k at *
    match k with
    | 0 | _+3 => exact fun hh => hp hh.1
    | 1 => exact absurd rfl h1
    | 2 => exact absurd rfl h2
  · rfl

theorem Sync.node (e : Sync hb p x y) {d : NodeCall} (hd : d.Ok)
    (hn : ¬ AuditLog.SharedAt (play hb x).w.vals d.q)
    (hu : ¬ bad p x d.q) (hv : ¬ bad p y d.q)
    {sd : List GoodDigest} {sw : Words} (hp : ¬ Pub sd sw (.fts p)) :
    openRead (play hb x).w d.t d.q (¬ EarlyNode sd sw d (play hb x).w) =
      openRead (play hb y).w d.t d.q (¬ EarlyNode sd sw d (play hb y).w) := by
  by_cases ht : d.t = .fts p
  · rw [masked hd ht hn hu hp,masked hd ht (e.vals ▸ hn) hv hp]
  · have he : EarlyNode sd sw d (play hb x).w = EarlyNode sd sw d (play hb y).w := by
      simp only [EarlyNode,Plant.input,Plant.selected,e.vals,e.remote _ ht]
    rw [he]
    simp only [openRead,Plant.readAt,e.vals,e.remote _ ht]

theorem Sync.examined (e : Sync hb p x y) (s : Site) :
    Examined (play hb x).w s = Examined (play hb y).w s := by
  cases s <;> simp only [Examined,e.vals,e.ht]

theorem Sync.opens (e : Sync hb p x y) {sd : List GoodDigest} {sw : Words}
    (hp : ¬ Pub sd sw (.fts p)) {q : Query}
    (hn : ¬ AuditLog.SharedAt (play hb x).w.vals q) (hu : ¬ bad p x q) (hv : ¬ bad p y q)
    (W : Words) :
    openAns (play hb x).w (play hb x).raw sd (signedWords W sd) q =
      openAns (play hb y).w (play hb y).raw sd (signedWords W sd) q := by
  unfold openAns
  split
  · rw [e.examined,e.vals,e.av]
  split
  · rename_i d hd
    obtain ⟨hok,rfl⟩ := S2795.Red.decodeBy_spec hd
    exact e.node hok hn hu hv hp
  split
  · unfold rootPair; rw [e.vals,e.top,e.rt]
  split
  · rename_i f j a b hf
    by_cases ht : f.sub = .fts p
    · simp [openRead,absent hp W f ht]
    · simp only [openRead,Plant.readAt,parentCarry,e.vals,e.ht,e.remote _ ht]
  split
  · rw [e.rt]
  split
  · rename_i g hg
    obtain ⟨_,rfl⟩ := S2795.Red.decodeBy_spec hg
    have hn' : ¬ AuditLog.SharedAt (play hb y).w.vals g.q := e.vals ▸ hn
    simp only [openRead,no_guard hn,no_guard hn',ite_self]
  · rfl

theorem Sync.concord (e : Sync hb p x y) (hp : ¬ Pub a.1 a.2.1 (.fts p)) :
    Realization.Concord (play hb x) (play hb y) a c (bad p x) (bad p y) := by
  refine ⟨?_,?_,?_,fun _ _ _ h _ _ hs ht => (e.signing hp).step h _ hs ht⟩
  · unfold Plant.pk rootPair
    rw [e.vals,e.top,e.rt]
  · rw [(frozen hb x).2.2.2.1,(frozen hb y).2.2.2.1]
    simp only [Realization.input,e.other]
  intro s t q st ks kt hs _ sx sy hu hv
  by_cases hw : AuditLog.SharedAt (play hb x).w.vals q
  · obtain ⟨i,rfl,hi⟩ := hw
    have hx := shared_reply hb x i hi ks sx
    rw [e.vals] at sy ⊢
    rw [e.vals,e.deck] at hx
    exact hx.trans (shared_reply hb y i hi kt sy).symm
  have hnx : ∀ i, global (play hb x).w.vals i = q → ¬ shared i :=
    fun i eq hi => hw ⟨i,eq,hi⟩
  have hny : ∀ i, global (play hb y).w.vals i = q → ¬ shared i := e.vals ▸ hnx
  have hh : (play hb x).H q = (play hb y).H q := by
    rw [spare hb x q hnx,spare hb y q hny]
    simp only [Realization.input,e.other]
  have hd : s.sd = t.sd := congrArg digests st
  have hp' : ¬ Pub s.sd a.2.1 (.fts p) := fun ⟨ch,hch⟩ =>
    hp ⟨ch,PkE.hist_mono (fun _ h => hs.1 h) p.val hch⟩
  have hsw := e.signed hp'
  have hop := e.opens hp' hw hu hv (play hb x).words.words
  unfold Inputs.ask J3.callT DetSt.sw
  unfold Inputs.words at hop hsw
  rw [← hd,hop,hsw,hh]
  split <;> rfl
theorem stop (hm : Matches (log hb) Q) {i : Fin Q} {q : Query}
    (h : Candidate hb p x i q) :
    ∃ a : Check, ¬ Pub a.1 a.2.1 (.fts p) ∧
      Realization.Stopped (play hb x) a (bad p x) (Realization.history adv Q (play hb x)) i.val := by
  obtain ⟨miss,_,a,marked,_,first,hp,_⟩ := h
  refine ⟨a,hp,?_⟩
  intro j hj t ht
  refine ⟨marked first j hj t ht,?_⟩
  rintro q hq ⟨o,ab,rfl,ha⟩
  refine no_root hm miss ⟨i.val,i.isLt,hj.le,marked,first⟩ (slot p o) hp ab ?_ ha
  change ((Realization.history adv Q (play hb x))[j]?.bind Prod.fst) = _
  rw [ht,Option.bind_some,hq]

theorem queries (hm : Matches (log hb) Q) : Pack.Queries hb := by
  intro p i x y q r hx hy h
  obtain ⟨a,hp,hs⟩ := stop hm hx
  obtain ⟨c,_,ht⟩ := stop hm hy
  have he : (log hb).query x i.val = (log hb).query y i.val :=
    Realization.equal ((sync h).concord hp) hs ht
  exact Option.some.inj (hx.2.1.symm.trans (he.trans hy.2.1))

end MatchBit

theorem paid (hr : Replay hb) : PairReplay adv Q :=
  Pack.paid hr (MatchBit.queries (Realization.matches_trace adv Q (physical hr)))

theorem of_replay (adv : Adversary Sizes69) (Q : ℕ)
    (hr : ∀ {b : Bounds adv Q} (hb : wide b), Replay hb) : PairReplay adv Q := by
  obtain ⟨_,hb⟩ := enough adv Q
  exact paid (hr hb)
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
