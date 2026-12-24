-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentTab2
set_option debug.skipKernelTC true

/-! Transfer stopped prices to search costs on actual random oracles.
The guard permutation preserves the order of offers at all three depths. -/
namespace Next60.Cost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2769.BudU ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (Shp errF errG BalAt Mo MoU MoU_eq geo)
open ShrincsGolfCandidate.Match.Cost (S S_pos pwL pwL_le)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.BiasedJoin (bound)
open Match2769.Offers (listErr search valid)

theorem roots : ∀ i < 3, ∃ b l r, htShape i = .join b (mT i) l r := by
  intro i hi
  interval_cases i <;> exact ⟨_,_,_,rfl⟩

theorem rare {l : Nat} (hl : l < 3) :
    bound * errG (1/2^126) (shp (htShape l)) * zr ^ hc60 l ≤ (reserveN l : ℝ) / S := by
  have he := row_errG l (by omega)
  rw [search,if_pos (by omega)] at he
  have hb : 0 ≤ bound := by norm_num [bound]
  have hz := zero_le_one.trans zr_one
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he hb).trans
    (le_add_of_nonneg_right (by positivity))) (pow_nonneg hz _)).trans (rare_guard (by omega) (by omega))

theorem up_inj {l : Nat} (hl : l < 3) (p : HTPos) (ends : List (List Node)) :
    AskInjAt (upOf p l ends) (htShape l) (htHeight l) 0 := by
  obtain ⟨inj, fits⟩ := ask_ht l _ (by omega) (tree_lt l p) ends
  have root : ∀ i n, At (htShape l) (htHeight l) 0 (htHeight l) i n → i = 0 ∧ n = 0 := by
    intro i n atn
    have e := (At.anc fits atn).2
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at e
    have hh : 1 < htHeight l := by unfold htHeight; split <;> decide
    exact ⟨e, (okb_sound (ok_ht l (by omega)).1).2.2.2 _ _ _ _ atn |>.2.2 hh⟩
  have tags (k i n a b) := tag_TQ (by omega : l < 4) (tq_ask (by omega) (tree_lt l p) ends k i n a b)
  intro j j' i i' n n' a a' b b' t t' e
  simp only [upOf, upCtx] at e
  split_ifs at e with h h'
  · subst j j'
    have h1 := root _ _ t
    have h2 := root _ _ t'
    have h3 := wireHWots_inj (by omega : l+1 < 16) (by omega) (tree_lt (l+1) p) (tree_lt (l+1) p)
      (leafAt_lt' p (by omega)) (leafAt_lt' p (by omega)) (by decide) (by decide) e
    exact ⟨rfl,h1.1.trans h2.1.symm,h1.2.trans h2.2.symm,fun _ => h3.2.2.2.2⟩
  · have := tags j' i' n' a' b'; rw [← e,queryTag_wireHWots] at this; contradiction
  · have := tags j i n a b; rw [e,queryTag_wireHWots] at this; contradiction
  · exact inj _ _ _ _ _ _ _ _ _ _ t t' e

/-- The numerical checks depend on the shape and the acceptance
mass alone. In particular the carry and the absorber values are absent. -/
def HTList (l : Nat) : Prop :=
  geo (BudU.hit (l+1)) (tr l).cap (fun m => zr ^ m * Mo merkleNodeOf rsd zr (tr l) m) ≤ limit l

theorem joint60 {l : Nat} (hl : l < 3) (num : HTList l) (p : HTPos) (ends : List (List Node))
    {cr : Nat} (hcr : cr < htCarryT (l+1)) (ch : RCache) (fr : BudU60.OfferFresh (upOf p l ends) ch)
    {α : Type} (P : OracleComp HashSpec α)
    (hg : ∀ h, Gd h (upOf p l ends) (htShape l) (htHeight l) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upOf p l ends) (JudgeAt (l+1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ hc60 l) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ qE (direct l) := by
  obtain ⟨hf,hw,hb,_⟩ := okb_sound (ok_ht l (by omega)).1
  have hi' := up_inj hl p ends
  have hm : MoU merkleNodeOf rsd (JudgeAt (l+1) cr) zr (shp (htShape l)) ≤ limit l := by
    rw [JudgeAt, MoU_eq _ _ _ (mean_acc (by omega) hcr)]
    have he : shp (htShape l) = tr l := by rw [tr,if_pos (by omega)]
    rw [he]; exact num
  have hr := rare hl
  refine le_trans ?_ (charge_le (by omega : l < 7) (by omega))
  rw [zr_eq]
  have h1 := Bud.one_up (one_ht l (htTree l p.nat) ends) (htHeight l) (l+1) (htTree (l+1) p.nat) (p.leafAt (l+1))
  have plain : Signer.Plain (upOf p l ends) := fun _ _ _ => rfl
  obtain ⟨_,a,b,e⟩ := roots l hl
  rw [e] at hf hw hb hi' hg hm hr
  exact (V_unsent_of_tail _ plain _ P hi' hf hw bound (by norm_num [bound]) (valid_tail _ hb).2.2 (fun h g =>
    (hg h g).trans (searchU_lazy h _ plain h1 _ _ hw g)) hh (fresh_at fr.1 _ _) (fun _ => fr.1 ..) zr zr_one).trans
      (ENNReal.ofReal_le_ofReal (add_le_add hm hr))

/-- A finite domain for all one-block messages. This is a type-level
sampling argument. No query table is computed or stored. -/
noncomputable def singles : Finset Query :=
  Finset.univ.image (fun a : Bytes 64 => (⟨0,a⟩ : Query))

theorem V_clear {α : Type} (P : OracleComp HashSpec α) (ch : RCache)
    (fresh : OnlyQueries (fun q => ch q = none) P) : ShrincsGolfCandidate.S2795.Budgets.V zSign P ch = ShrincsGolfCandidate.S2795.Budgets.V zSign P ∅ := by
  have clear : OnlyQueries (fun q => ch q = none) (countBlocks P) := by
    apply only_fst
    rw [countBlocks, fst_countWith]
    exact fresh
  let Q := footprint (countBlocks P)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q (Finset.Subset.refl _) ch (fun x => zSign ^ x.2),
      Signer.ev_run _ Q (Finset.Subset.refl _) ∅ (fun x => zSign ^ x.2)]
  refine congrArg (expectedValue _) (funext fun g => ?_)
  rw [evalWithAnswerFn_congr_of_onlyQueries clear
    (h1 := extend Q ch g) (h2 := extend Q ∅ g) (fun q hq => by simp [extend,hq])]

open Classical in
noncomputable def guardCharge (p : HTPos) (tops : List (Node × Node)) (ds : List Nat)
    (cr : Nat) (h : Hash) : Nat :=
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 3
  if Gd h c t k 0 then compBlocks h (fullU c (PairedVerify.choose0 cr) t k) else hc60 (4+p.sh)

/-- Required F comparison on a uniform oracle. Unlike HTList, the model
here does not assume that equal guards get independent answers. -/
def FList (s : Nat) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    expectedValue (tableDraw Q) (fun g => zSign ^ guardCharge p tops ds cr (extend Q ∅ g)) ≤
      ENNReal.ofReal (limit (4+s) + (reserveN (4+s) : ℝ) / S)

section
open ShrincsGolfCandidate.Match (tries lst Goodn pr ex_prod ex_le_ex)
open ShrincsGolfCandidate.Match.Weighted (work offered offered_eq)
open ShrincsGolfCandidate.Match.Shp (Orc Inp)
open ShrincsGolfCandidate.Match.Cost (Mon rtU Tt)

/-- The numerical F check is independent of carry, position and guard
inputs. The charge at the offer itself is one. -/
def FPrice (s : ℕ) : Prop :=
  geo (BudU.hit 0) (tr (4+s)).cap (fun j => zr ^ j *
    ShrincsGolfCandidate.Match.Weighted.moment merkleNodeOf rsd ftsWeight zr (tr (4+s)) (4+s+3) j) ≤ limit (4+s)

abbrev DrawF (s : ℕ) :=
  Orc Node Ans (tr (4+s)) × (Inp Node (tr (4+s)) → Ans)

def weightF (s cr : ℕ) (o : DrawF s) : ℕ :=
  let t := tr (4+s)
  let j := tries (PairedVerify.choose0 cr) o.2 (lst merkleNodeOf rsd t o.1)
  j + work merkleNodeOf rsd ftsWeight t (4+s+3) j o.1

/-- A coupling may use extra randomness. A collision of the intermediate
guard values is the only exceptional event needed here in addition to
short lists and twins, which are handled by good_fail. -/
def GuardCoupling (s : ℕ) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List ℕ), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ cr, cr < htCarryT 0 → ∀ Q : Finset Query, singles ⊆ Q →
    ∃ (Ω : Type) (_ : Fintype Ω) (real : Ω → Q → Ans) (model : Ω → DrawF s) (bad : Ω → Prop),
      (∀ f : (Q → Ans) → ℝ, (𝔼 i, f (real i)) = 𝔼 g, f g) ∧
      (∀ f : DrawF s → ℝ, (𝔼 i, f (model i)) = 𝔼 o, f o) ∧
      pr bad ≤ bound * (1 / 2^86) ∧
      ∀ i, ¬bad i → Goodn merkleNodeOf rsd (tr (4+s)) (model i).1 →
        guardCharge p tops ds cr (extend Q ∅ (real i)) ≤ weightF s cr (model i)

theorem guard_cap (p : HTPos) (tops : List (Node × Node)) (ds : List ℕ)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) (cr : ℕ) (h : Hash) :
    guardCharge p tops ds cr h ≤ hc60 (4+p.sh) := by
  unfold guardCharge
  dsimp only
  split
  · have sh := sh_lt p
    have hc : Bud.One (upF p tops ds) := Bud.one_up (one_fts _ _ _) _ _ _ _
    refine (full_bound h _ ftsWeight hc (weigh_fts h p.nat tops ds hd) _ _ _).trans ?_
    unfold HTPos.uLog
    rw [(fts_caps _ sh).2, show 4+p.sh+3 = 7+p.sh by omega, Next60.hard_values.2.2 _ sh,
        row60.2 _ sh]
  · exact le_rfl

open Classical in
theorem f_of_coupling {s : ℕ} (hs : s < 3) (price : FPrice s) (matchF : GuardCoupling s) :
    FList s := by
  intro p hps tops ds hd cr hcr Q hQ
  obtain ⟨Ω,inst,real,model,bad,hr,hm,hb,hgood⟩ := matchF p hps tops ds hd cr hcr Q hQ
  let t := tr (4+s)
  let C := hc60 (4+s)
  let G := fun o : DrawF s => Goodn merkleNodeOf rsd t o.1
  let paid := fun o : DrawF s =>
    (if G o then zr ^ weightF s cr o else 0) + (if ¬ G o then 1 else 0) * zr ^ C
  let actual := fun g : Q → Ans => guardCharge p tops ds cr (extend Q ∅ g)
  have z0 := zero_le_one.trans zr_one
  have point (i : Ω) : zr ^ actual (real i) ≤
      paid (model i) + (if bad i then 1 else 0) * zr ^ C := by
    have cap' : actual (real i) ≤ C := by
      unfold C; rw [← hps]; exact guard_cap p tops ds hd cr _
    by_cases b : bad i
    · simp only [paid, b, if_true, one_mul]
      exact (pow_le_pow_right₀ zr_one cap').trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    by_cases g : G (model i)
    · simpa only [paid, g, if_true, b, if_false, not_true, zero_mul, add_zero] using
        pow_le_pow_right₀ zr_one (hgood i b g)
    · simp only [paid, g, if_false, not_false_eq_true, if_true, one_mul, b, zero_mul,
        zero_add, add_zero]
      exact pow_le_pow_right₀ zr_one cap'
  have hnum : offered merkleNodeOf rsd ftsWeight (PairedVerify.choose0 cr) zr t (4+s+3) ≤
      limit (4+s) := by
    rw [offered_eq _ _ _ _ (HT0.mean_acc hcr)]
    exact price
  have hf : pr (fun o : DrawF s => ¬ G o) ≤ bound * ((listErr (4+s) : ℝ) + 1/2^86) := by
    have hu := row_bad (4+s) (by omega)
    rw [search, if_neg (by omega)] at hu
    have e : t = shp (ftsShape (4+s)) := by unfold t tr; rw [if_neg (by omega)]
    refine le_trans (b := pr (fun o : Orc Node Ans t => ¬ Goodn merkleNodeOf rsd t o))
      (le_of_eq ?_) (by rw [e]; exact hu)
    rw [pr,ex_prod,pr]
    exact Finset.expect_congr rfl fun o _ => by
      by_cases good : Goodn merkleNodeOf rsd t o <;> simp [G, good]
  have hx := ex_le_ex (fun i => point i)
  rw [Finset.expect_add_distrib, hm paid, ← Finset.expect_mul, hr (fun g => zr ^ actual g)] at hx
  have hpaid : (𝔼 o, paid o) = offered merkleNodeOf rsd ftsWeight (PairedVerify.choose0 cr) zr t (4+s+3) +
      pr (fun o : DrawF s => ¬ G o) * zr ^ C := by
    unfold paid
    rw [Finset.expect_add_distrib, ← Finset.expect_mul]
    rw [offered, pr]
    congr 1
    · apply congrArg (· * zr ^ C)
      exact Finset.expect_congr rfl fun o _ => by by_cases g : G o <;> simp [g]
  rw [hpaid, add_assoc, ← add_mul] at hx
  have hrare := rare_guard (i := 4+s) (by omega) (by omega)
  have total := hx.trans (add_le_add hnum ((mul_le_mul_of_nonneg_right
    (add_le_add hf hb) (pow_nonneg z0 C)).trans hrare))
  rw [zr_eq]
  simp_rw [← ENNReal.ofReal_pow z0]
  rw [ev_table Q (fun g => zr ^ actual g) (fun _ => pow_nonneg z0 _)]
  exact ENNReal.ofReal_le_ofReal total
end

theorem fts60 (p : HTPos) (num : FList p.sh) (tops : List (Node × Node)) (ds : List Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) {cr : Nat} (hcr : cr < htCarryT 0)
    (ch : RCache) (fr : ∀ q, site 0 p q → ch q = none)
    {α : Type} (P : OracleComp HashSpec α) (ho : OnlyQueries (site 0 p) P)
    (hg : ∀ h, Gd h (upF p tops ds) (ftsShape p.uLog) (p.uLog+3) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upF p tops ds) (PairedVerify.choose0 cr) (ftsShape p.uLog) (p.uLog+3)))
    (hh : ∀ h, compBlocks h P ≤ hc60 (4+p.sh)) :
    ShrincsGolfCandidate.S2795.Budgets.V zSign P ch ≤ qE (direct (4+p.sh)) := by
  classical
  have sh := sh_lt p
  have hc := charge_le (by omega : 4+p.sh < 7) (by omega)
  rw [V_clear P ch (onlyQueries_mono fr ho)]
  let Q := singles ∪ footprint (countBlocks P)
  refine le_trans ?_ ((num p rfl tops ds hd cr hcr Q Finset.subset_union_left).trans hc)
  unfold ShrincsGolfCandidate.S2795.Budgets.V
  rw [Signer.ev_run _ Q Finset.subset_union_right ∅ (fun x => zSign ^ x.2)]
  refine expectedValue_mono _ fun g => ?_
  rw [evalWithAnswerFn_countBlocks]
  apply pow_le_pow_right₀ one_le_zSign
  unfold guardCharge
  dsimp only
  split
  · exact hg _ (by assumption)
  · exact hh _

structure Prices : Prop where
  top : TopPrice 3744996 3
  ht : ∀ l, l < 3 → HTList l
  fts : ∀ s, s < 3 → FList s

end Next60.Cost
