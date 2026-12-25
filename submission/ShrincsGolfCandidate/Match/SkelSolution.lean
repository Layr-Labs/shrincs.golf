-- Modified 2026-12-24. Use the VM-hosted key generator (3,096 bytes; hashsmasher420 3d223292, re-encoded in yukonautominer f43c60f9 / hashsmasher420 05b0b374, wired to the 2,753 line in prasincs 1f14594c S54KgMerged) on the images of sean-regents 1cf8b23e; total 47,440 bytes.
-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- Modified 2026-12-24. Move the linear part of the signer boot stage (162 words) from the appended extension into the 173-word NOP run of Mid.Pack.core at 0x78e0; signer 31,496 bytes, instruction count unchanged; total 46,328 bytes.
-- Grouped 2026-12-19 by Kasimir. Keep the original proof sections together for the opening table archive.
import ShrincsGolfCandidate.Match.UnsentPrice0
import ShrincsGolfCandidate.Match.UnsentMixedChecks
import ShrincsGolfCandidate.Match.UnsentPrice2
import ShrincsGolfCandidate.Match.UnsentFtsChecks
import ShrincsGolfCandidate.Match.UnsentPrice5
import ShrincsGolfCandidate.Match.UnsentPrice6
import ShrincsGolfCandidate.Match.UnsentTop60
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.SkelCorrect
import ShrincsGolfCandidate.Match.UnsentSignFts
import ShrincsGolfCandidate.S2795.Budgets
import ShrincsGolfCandidate.Match.UnsentProgCost
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.SignerCaps
import ShrincsGolfCandidate.Match.PairedProg
import ShrincsGolfCandidate.Match.J6Floor
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SearchP5
import ShrincsGolf
import ShrincsGolfCandidate.Match.Machine.SignAll
set_option debug.skipKernelTC true

section
-- Modified 2026-12-18 by Kasimir. Check the stopped-list prices on the paired searches.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

namespace Next60.Cost.Fraction.Stopped
set_option maxRecDepth 150000
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem shape0 : tr 0 = .join 72 1362260 Price0.x7.shape Price0.x7.shape := rfl
theorem price0 : HTList 0 :=
  ht_paid (l:=0) (by decide) shape0 (by decide) (by decide) rfl
    Price0.bound7.tb Price0.bound7.tb Price0.bound7.len Price0.bound7.len
    Price0.bound7.bd Price0.bound7.bd Price0.tilted_price

theorem shape1 : tr 1 = .join 90 1013044 Price1.x13.shape Price1.x12.shape := rfl
theorem price1 : HTList 1 :=
  ht_paid (l:=1) (by decide) shape1 (by decide) (by decide) rfl
    Price1.bound13.tb Price1.bound12.tb Price1.bound13.len Price1.bound12.len
    Price1.bound13.bd Price1.bound12.bd Price1.tilted_price

theorem shape2 : tr 2 = .join 80 1303258 Price2.x7.shape Price2.x7.shape := rfl
theorem price2 : HTList 2 :=
  ht_paid (l:=2) (by decide) shape2 (by decide) (by decide) rfl
    Price2.bound7.tb Price2.bound7.tb Price2.bound7.len Price2.bound7.len
    Price2.bound7.bd Price2.bound7.bd Price2.tilted_price

theorem shape4 : tr 4 = .join 80 1129759 Price4.x3.shape Price4.x3.shape := rfl
theorem price4 : FPrice 0 :=
  f_paid (s:=0) (by decide) shape4 (by decide) (by decide) rfl
    Price4.bound3.tb Price4.bound3.tb Price4.bound3.len Price4.bound3.len
    Price4.bound3.bd Price4.bound3.bd Price4.tilted_price

theorem shape5 : tr 5 = .join 80 1129759 Price5.x4.shape Price5.x4.shape := rfl
theorem price5 : FPrice 1 :=
  f_paid (s:=1) (by decide) shape5 (by decide) (by decide) rfl
    Price5.bound4.tb Price5.bound4.tb Price5.bound4.len Price5.bound4.len
    Price5.bound4.bd Price5.bound4.bd Price5.tilted_price

theorem shape6 : tr 6 = .join 80 1129759 Price6.x5.shape Price6.x5.shape := rfl
theorem price6 : FPrice 2 :=
  f_paid (s:=2) (by decide) shape6 (by decide) (by decide) rfl
    Price6.bound5.tb Price6.bound5.tb Price6.bound5.len Price6.bound5.len
    Price6.bound5.bd Price6.bound5.bd Price6.tilted_price

theorem prices : (∀ i, i < 3 → HTList i) ∧ (∀ i, i < 3 → FPrice i) := by
  constructor <;> intro i hi <;> interval_cases i
  exacts [price0, price1, price2, price4, price5, price6]

end Next60.Cost.Fraction.Stopped

namespace Next60.Cost

theorem ht : ∀ i, i < 3 → HTList i := Fraction.Stopped.prices.1
theorem fp : ∀ i, i < 3 → FPrice i := Fraction.Stopped.prices.2

end Next60.Cost
end

section
-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! Transfer the stopped moments to both signer implementations.
Permute the owner replies after fixing all three levels of guarded entries. -/
namespace Next60.Cost
open ShrincsGolf OracleComp Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolfCandidate.S2795.Budgets (extend)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.Match (tauH Goodn lst tries vls ex_equiv ex_pull)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped BigOperators
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)
open Match2769.Offers (valid)

/-- Both child searches must stop at the model's lengths. At the offer
itself the ordered endpoint lists and the replies have to agree too. -/
def Follows (h h' : Hash) (c : Ctx) : Tr → ℕ → Prop
  | .tip _, _ => False
  | .join b n l r, k =>
    let o := orcT h' c (.join b n l r) k 0
    Gd h c (.join b n l r) k 0 ∧
    Aligned h c l (k-1) 0 o.1.1.1 ∧ Aligned h c r (k-1) 1 o.1.2.1 ∧
    E h c l (k-1) 0 = vls merkleNodeOf rsd (shp l) o.1.1 ∧
    E h c r (k-1) 1 = vls merkleNodeOf rsd (shp r) o.1.2 ∧
    ∀ a d, h (c.ask k 0 0 a d) = h' (c.ask k 0 0 a d)

theorem follows_cost {h h' : Hash} {c : Ctx} {t : Tr} {k : ℕ} {w : ℕ → ℕ}
    (hc : Bud.One c) (hw : Bud.Weigh h c w) (A : Judge)
    (wf : WFt t) (same : Follows h h' c t k) :
    let o := orcT h' c t k 0
    let j := tries A o.2 (lst merkleNodeOf rsd (shp t) o.1)
    Gd h c t k 0 ∧ compBlocks h (fullU c A t k) ≤
      j + ShrincsGolfCandidate.Match.Weighted.work merkleNodeOf rsd w (shp t) k j o.1 := by
  cases t with
  | tip => exact False.elim same
  | join b n l r =>
    obtain ⟨hg,al,ar,el,er,agreeRoot⟩ := same
    have e : (fun p : Node × Node => h (c.ask k 0 0 p.1 p.2)) =
        (orcT h' c (.join b n l r) k 0).2 := funext fun p => agreeRoot p.1 p.2
    refine ⟨hg,searchU_weighted h c w hc hw A wf hg _ _ ⟨?_,al,ar⟩ ?_⟩
    · intro m
      change tauH (agree b) (E h c l (k-1) 0) (E h c r (k-1) 1) m = _
      rw [el,er,agree_eq]
    · rw [e,D]
      simp only [Nat.mul_zero, Nat.zero_add, el,er,agree_eq]
      rfl

/-- Reading a uniform table along the model's raw addresses gives the
product law, with no restriction on the sign of the test function. -/
theorem raw_uniform {t : Tr} {c : Ctx} {k : ℕ}
    (hc : AskInjAt c t k 0) (hf : Fits t k) (ho : Bud.One c)
    {Q : Finset Query} (all : singles ⊆ Q)
    (F : Orc Node Ans (shp t) × (Inp Node (shp t) → Ans) → ℝ) :
    (𝔼 g : Q → Ans, F (orcT (extend Q ∅ g) c t k 0)) = 𝔼 o, F o := by
  have mem : ∀ q : Query, q.blocks = 1 → q ∈ Q := by
    rintro ⟨n,a⟩ h
    change n+1 = 1 at h
    obtain rfl : n = 0 := by omega
    exact all (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have hQ (x) : cq c t k 0 x ∈ Q := by
    obtain ⟨_,_,_,_,_,_,_,e⟩ := cq_at c t k 0 hf x
    rw [e]; exact mem _ (ho ..)
  have hQ2 (x) : iq c t k 0 x ∈ Q := by
    obtain ⟨_,_,_,_,e⟩ := iq_at c t k 0 x
    rw [e]; exact mem _ (ho ..)
  exact mean_orcU c hc hf (fun _ => rfl) (fun _ => rfl) Q hQ hQ2 F

/-- The guard comparison uses a permutation of the input table. It may depend on the position and saved endpoints. -/
def GuardMap (s : ℕ) : Prop :=
  ∀ (p : HTPos), p.sh = s → ∀ tops (ds : List ℕ), (∀ d, ds.getD d 0 ≤ cap 0 d) →
    ∀ Q : Finset Query, singles ⊆ Q →
    let t := ftsShape p.uLog
    let c := upF p tops ds
    let k := p.uLog + 3
    ∃ (e : Equiv.Perm (Q → Ans)) (bad : (Q → Ans) → Prop),
      ShrincsGolfCandidate.Match.pr bad ≤ bound * (1 / 2^86) ∧
      ∀ g, ¬bad g → Goodn merkleNodeOf rsd (shp t) (orcT (extend Q ∅ (e g)) c t k 0).1 →
        Follows (extend Q ∅ g) (extend Q ∅ (e g)) c t k

theorem coupling_of_map {s : ℕ} (hm : GuardMap s) : GuardCoupling s := by
  intro p hps tops ds hd cr _ Q hQ
  obtain ⟨e,bad,hbad,hs⟩ := hm p hps tops ds hd Q hQ
  subst s
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 3
  have high : p.uLog < 7 := by have := BudU.sh_lt p; unfold HTPos.uLog; omega
  have low : 4 ≤ p.uLog := Nat.le_add_right _ _
  obtain ⟨hin,hfit⟩ := ask_fts p.nat p.uLog low high tops ds
  obtain ⟨_,wf,_,hr⟩ := okb_sound (ok_fts _ high low).1
  have hi : AskInjAt c t k 0 := by
    refine Red.Offer.inj_up (Red.Offer.fts_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have a := (ha.anc hfit).2
    exact ⟨by simpa using a, (hr _ _ _ _ ha).2.2 (by omega)⟩
  have hc : Bud.One c := Bud.one_up (Bud.one_fts _ _ _) _ _ _ _
  have et : tr (4+p.sh) = shp t := by unfold tr; rw [if_neg (by omega)]; rfl
  unfold weightF DrawF
  rw [et]
  refine ⟨Q → Ans,inferInstance,id,(fun g => orcT (extend Q ∅ (e g)) c t k 0),
    bad,fun _ => rfl,?_,hbad,?_⟩
  · intro F
    exact (ex_equiv e (fun g => F (orcT (extend Q ∅ g) c t k 0))).trans
      (raw_uniform hi hfit hc hQ F)
  · intro g hgood good
    have we : Bud.Weigh (extend Q ∅ g) c ftsWeight := Bud.weigh_fts _ p.nat tops ds hd
    have pay := follows_cost hc we (PairedVerify.choose0 cr) wf (hs g hgood good)
    unfold guardCharge
    dsimp only [id]
    rw [if_pos pay.1]
    exact pay.2

/-! ### Coupling the guarded and plain searches
All joins consuming guarded values use modulus one. Collect the owner
keys in tree order. The lists of keys are determined strictly below
height three, so we can permute the owner replies after fixing both lists. -/
namespace Guard
open Red.Offer
open ShrincsGolfCandidate.Match (disc errG pT pr cnt)
noncomputable section
variable {Q : Finset Query} {c : Ctx} {R : ℕ → Query → Prop}
    {h h' : Hash} {t : Tr} {k i : ℕ}

def flat (c : Ctx) : Ctx := { ask := c.ask, lv := c.lv }

theorem flat_plain : Plain (flat c) := fun _ _ _ => rfl

theorem flat_orc (h : Hash) (c : Ctx) : ∀ t k i,
    orcT h (flat c) t k i = orcT h c t k i
  | .tip _, _, _ => rfl
  | .join _ _ l r, k, i => by
    rw [orcT, orcT, flat_orc h c l, flat_orc h c r]
    rfl

/-- Unit-modulus joins with enough pairs for the requested list. -/
def low : Tr → Bool
  | .tip _ => true
  | .join b n l r => decide (b = 1 ∧ n ≤ l.cap * l.cap) && low l && low r

def cut : Tr → ℕ → Bool
  | .tip _, k => decide (k = 3)
  | .join b n l r, k => if k = 3 then low (.join b n l r)
    else cut l (k-1) && cut r (k-1)

theorem cut_fts : ∀ u < 7, 4 ≤ u → cut (ftsShape u) (u+3) = true := by decide +kernel

/-- Only the guarded portion of the real tree must be good in advance. -/
def Safe (h : Hash) (c : Ctx) : Tr → ℕ → ℕ → Prop
  | .tip _, _, _ => True
  | .join b n l r, k, i => if k = 3 then Gd h c (.join b n l r) k i
    else Safe h c l (k-1) (2*i) ∧ Safe h c r (k-1) (2*i+1)

theorem safe_of_good : ∀ {t k i}, Gd h c t k i → Safe h c t k i
  | .tip _, _, _, _ => trivial
  | .join _ _ l r, k, i, hg => by
    rw [Safe]
    split
    · exact hg
    · exact ⟨safe_of_good hg.1.1, safe_of_good hg.1.2⟩

theorem low_err : ∀ t, low t = true → errG (1/2^126) (shp t) = Signer.sqs (shp t) * (1/2^126)
  | .tip _, _ => by simp [shp, errG, Signer.sqs]
  | .join b n l r, he => by
    simp only [low, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨rfl,hn⟩,hl⟩,hr⟩ := he
    have one : ∀ a b : Fin 1, (a = b) ↔ True := by decide
    have z : pT (Fin (ShrincsGolfCandidate.Match.bins 1)) l.cap l.cap n = 0 := by
      simp [ShrincsGolfCandidate.Match.bins,pT,pr,cnt,one,not_lt.mpr hn]
    rw [shp, errG, Signer.sqs, low_err l hl, low_err r hr, cap_shp, z]
    push_cast
    ring

theorem unsafe_bound (s : Stages Q c R) :
    ∀ {t k i}, Hosts c R t k i → AskInjAt c t k i → Fits t k → WFt t → valid t = true → Widths c t k →
      cut t k = true →
      pr (fun g : Table Q => ¬Safe (read g) c t k i) ≤ bound * (Signer.sqs (shp t) * (1/2^126))
  | .tip _, _, _, _, _, _, _, _, _, _ => by simp [pr, Safe, shp, Signer.sqs]
  | .join b n l r, k, i, hs, hc, hf, hw, hb, hd, he => by
    by_cases hk : k = 3
    · simp only [cut, hk, if_true] at he
      simp only [Safe, if_pos hk]
      exact (bad_lists s hs hc hf hw hb hd).trans (by rw [low_err _ he])
    · rw [cut, if_neg hk, Bool.and_eq_true] at he
      simp only [valid, Bool.and_eq_true] at hb
      have a := unsafe_bound s hs.left hc.left hf.2.1 hw.2.2.2.1 hb.1.2 hd.2.1 he.1
      have d := unsafe_bound s hs.right hc.right hf.2.2 hw.2.2.2.2 hb.2 hd.2.2 he.2
      refine (ShrincsGolfCandidate.Match.pr_mono ?_).trans
        ((ShrincsGolfCandidate.Match.pr_or _ _).trans ((add_le_add a d).trans ?_))
      · intro g e
        rw [Safe, if_neg hk] at e
        exact not_and_or.mp e
      · rw [shp, Signer.sqs, Nat.cast_add, Nat.cast_add, add_mul, add_mul, mul_add, mul_add]
        have h0 : 0 ≤ bound := by norm_num [bound]
        exact le_add_of_nonneg_right (by positivity)

def owners (h : Hash) (c : Ctx) : Tr → ℕ → ℕ → List Query
  | .tip n, k, i => keys h c (.tip n) k i
  | .join b n l r, k, i => if k = 3 then keys h c (.join b n l r) k i
    else owners h c l (k-1) (2*i) ++ owners h c r (k-1) (2*i+1)

theorem owners_at {q : Query} : ∀ {t k i}, cut t k = true → q ∈ owners h c t k i →
    ∃ x n a b, At t k i 3 x n ∧ q = c.ask 3 x n a b
  | .tip n, k, i, he, hq => by
    rw [cut, decide_eq_true_eq] at he
    subst k
    exact ⟨i, keys_at (t := .tip n) hq⟩
  | .join b n l r, k, i, he, hq => by
    rw [owners] at hq
    split at hq
    · subst k
      exact ⟨i, keys_at hq⟩
    · rename_i hn
      rw [cut, if_neg hn, Bool.and_eq_true] at he
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨x,u,a,d,hx,e⟩ := owners_at he.1 hq
        exact ⟨x,u,a,d,.inr (.inl hx),e⟩
      · obtain ⟨x,u,a,d,hx,e⟩ := owners_at he.2 hq
        exact ⟨x,u,a,d,.inr (.inr hx),e⟩

theorem owner_mem (hs : Hosts c R t k i) (he : cut t k = true) {q : Query}
    (hq : q ∈ owners h c t k i) : R 3 q := by
  obtain ⟨_,_,a,b,hx,rfl⟩ := owners_at he hq
  exact hs hx a b

theorem distinct : ∀ {t k i}, cut t k = true → Fits t k → AskInjAt c t k i →
    Safe h c t k i → (owners h c t k i).Nodup
  | .tip n, _, _, _, _, hc, _ => keys_nodup hc trivial
  | .join b n l r, k, i, he, hf, hc, hs => by
    rw [owners]
    rw [Safe] at hs
    by_cases hk : k = 3
    · rw [if_pos hk] at hs ⊢
      exact keys_nodup hc hs
    rw [if_neg hk] at hs ⊢
    rw [cut, if_neg hk, Bool.and_eq_true] at he
    refine (distinct he.1 hf.2.1 hc.left hs.1).append (distinct he.2 hf.2.2 hc.right hs.2) ?_
    intro q hl hr
    obtain ⟨x,a,u,v,ax,ex⟩ := owners_at he.1 hl
    obtain ⟨y,d,w,z,ay,ey⟩ := owners_at he.2 hr
    have xy := (hc _ _ _ _ _ _ _ _ _ _ (.inr (.inl ax)) (.inr (.inr ay)) (ex.symm.trans ey)).2.1
    have := (ax.anc hf.2.1).2
    rw [xy, (ay.anc hf.2.2).2] at this
    omega

theorem same_length {d : Ctx} : ∀ {t k i}, Safe h c t k i → Safe h' d t k i →
    (owners h c t k i).length = (owners h' d t k i).length
  | .tip n, k, i, _, _ => by simp [owners, keys]
  | .join b n l r, k, i, a, u => by
    rw [Safe] at a u
    rw [owners,owners]
    by_cases hk : k = 3
    · rw [if_pos hk] at a u
      rw [if_pos hk, if_pos hk, keys_len a, keys_len u]
    rw [if_neg hk] at a u
    rw [if_neg hk, if_neg hk, List.length_append, List.length_append,
        same_length a.1 u.1, same_length a.2 u.2]

theorem fixed_owners (s : Stages Q c R)
    (eq : ∀ j < 3, ∀ q, R j q → h q = h' q) :
    ∀ {t k i}, Hosts c R t k i → Fits t k →
      owners h c t k i = owners h' c t k i
  | .tip _, _, _, _, _ => rfl
  | .join b n l r, k, i, hs, hf => by
    rw [owners, owners]
    split
    · subst k
      exact (below s hs hf eq).1
    · rw [fixed_owners s eq hs.left hf.2.1, fixed_owners s eq hs.right hf.2.2]

theorem flat_stages (s : Stages Q c R) : Stages Q (flat c) R := by
  refine ⟨s.sep,s.mem,?_,?_⟩
  · intro j i q a b _ hq eq
    rw [value, value, finish_plain a _ flat_plain, finish_plain b _ flat_plain, eq q hq]
  · intro j i q r _ _ hq hr ne
    simp only [value, finish_plain _ _ flat_plain]
    exact merkle_twin (s.mem hq) (s.mem hr) ne

/-- Move a list of distinct keys onto another of equal length inside
a single bank. The extension fixes every other query. -/
theorem move {B : Query → Prop} (mem : ∀ {q}, B q → q ∈ Q)
    (X Y : List Query) (hx : ∀ q ∈ X, B q) (hy : ∀ q ∈ Y, B q) :
    ∃ e : Equiv.Perm Q, (∀ q : Q, ¬B q.val → e q = q) ∧
      (X.Nodup → Y.Nodup → X.length = Y.length →
        ∀ g : Table Q, X.map (fun q => merkleNodeOf (read (g ∘ e) q)) = Y.map (fun q => merkleNodeOf (read g q))) := by
  classical
  by_cases ok : X.Nodup ∧ Y.Nodup ∧ X.length = Y.length
  swap
  · exact ⟨Equiv.refl _,fun _ _ => rfl,fun nx ny eq => (ok ⟨nx,ny,eq⟩).elim⟩
  obtain ⟨nx,ny,eq⟩ := ok
  obtain ⟨f,fi,fm,fe⟩ := indexList nx (fun q hq => mem (hx q hq)) eq
  obtain ⟨u,ui,um,ue⟩ := indexList ny (fun q hq => mem (hy q hq)) rfl
  let D := fun q : Q => B q.val
  let a : Fin Y.length → Subtype D := fun j => ⟨f j,hx _ (fm j)⟩
  let b : Fin Y.length → Subtype D := fun j => ⟨u j,hy _ (um j)⟩
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair a b
    (fun _ _ e => fi (congrArg Subtype.val e)) (fun _ _ e => ui (congrArg Subtype.val e))
  let e := p.extendDomain (Equiv.refl (Subtype D))
  refine ⟨e,fun q hq => p.extendDomain_apply_not_subtype _ hq,fun _ _ _ g => ?_⟩
  rw [fe,ue]
  refine congrArg List.ofFn (funext fun j => ?_)
  have step : e (f j) = u j :=
    (p.extendDomain_apply_image (Equiv.refl (Subtype D)) (a j)).trans (congrArg Subtype.val (hp j))
  rw [read_key,read_key,Function.comp_apply,step]

/-- The selected permutation is a function only of entries it fixes.
Consequently reindexing all replies is injective, hence bijective. -/
theorem shuffle (s : Stages Q c R) (hs : Hosts c R t k i) (hf : Fits t k)
    (he : cut t k = true) :
    ∃ e : Equiv.Perm (Table Q), ∀ g,
      (∀ j, j ≠ 3 → ∀ q, R j q → read (e g) q = read g q) ∧
      let X := owners (read (e g)) (flat c) t k i
      let Y := owners (read g) c t k i
      X.Nodup → Y.Nodup → X.length = Y.length → X.map (fun q => merkleNodeOf (read (e g) q)) = Y.map (fun q => merkleNodeOf (read g q)) := by
  classical
  let lock : Table Q → Table Q := fresh (R 3) (fun _ => 0)
  have both (g : Table Q) := move (B := R 3) (Q := Q) s.mem
    (owners (read g) (flat c) t k i) (owners (read g) c t k i)
    (fun _ hq => owner_mem (c := flat c) hs he hq) (fun _ hq => owner_mem hs he hq)
  choose p hp hm using both
  let T : Table Q → Table Q := fun g => g ∘ p (lock g)
  have fixed (g : Table Q) (q : Q) (hq : ¬R 3 q.val) : T g q = g q :=
    congrArg g (hp _ _ hq)
  have const (g : Table Q) : lock (T g) = lock g := by
    funext q
    by_cases hq : R 3 q.val
    · simp [lock, fresh, ShrincsGolfCandidate.S2795.BudF.ov, hq]
    · simp [lock, fresh, ShrincsGolfCandidate.S2795.BudF.ov, hq, fixed g q hq]
  have inj : Function.Injective T := by
    intro g u e
    have same := (const g).symm.trans ((congrArg lock e).trans (const u))
    change g ∘ p (lock g) = u ∘ p (lock u) at e
    rw [same] at e
    exact (p (lock u)).surjective.injective_comp_right e
  refine ⟨Equiv.ofBijective T (Finite.injective_iff_bijective.mp inj), fun g => ?_⟩
  have stable (j) (hj : j ≠ 3) (q) (hq : R j q) : read (T g) q = read g q := by
    let x : Q := ⟨q,s.mem hq⟩
    exact (read_key (T g) x).trans ((fixed g x (fun a => hj (s.sep hq a))).trans (read_key g x).symm)
  refine ⟨stable, ?_⟩
  have lowEq (j) (hj : j < 3) (q) (hq : R j q) : read g q = read (lock g) q :=
    (read_old (fun a => hj.ne (s.sep hq a)) _ _).symm
  have lowEq' (j) (hj : j < 3) (q) (hq : R j q) : read (T g) q = read (lock g) q :=
    (stable j hj.ne q hq).trans (lowEq j hj q hq)
  dsimp only [Equiv.ofBijective, Equiv.coe_fn_mk]
  rw [fixed_owners (flat_stages s) lowEq' hs hf, fixed_owners s lowEq hs hf]
  exact fun nx ny hlen => hm (lock g) nx ny hlen g

/-- At modulus one the stopping time depends only on the lengths. -/
theorem zero_tau {x y u v : List Node} {m : ℕ} (a : x.length = m) (b : y.length = m)
    (d : u.length = m) (e : v.length = m) (j : ℕ) :
    tauH (agree 1) x y j = tauH (agree 1) u v j := by
  have rep (l : List Node) (hl : l.length = m) : ∃ f : Fin m → Node, l = List.ofFn f := by
    rw [← hl]
    exact ⟨l.get,(List.ofFn_get l).symm⟩
  obtain ⟨f,rfl⟩ := rep x a
  obtain ⟨g,rfl⟩ := rep y b
  obtain ⟨p,rfl⟩ := rep u d
  obtain ⟨q,rfl⟩ := rep v e
  simp only [tauH, List.length_ofFn, unit_length]

theorem low_align : ∀ {t k i}, low t = true → WFt t →
    Gd h c t k i → Gd h' (flat c) t k i → Aligned h c t k i (orcT h' c t k i).1
  | .tip _, _, _, _, _, _, _ => trivial
  | .join b n l r, k, i, he, hw, hg, hg' => by
    simp only [low, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨rfl,_⟩,hl⟩,hr⟩ := he
    refine ⟨?_,low_align hl hw.2.2.2.1 hg.1.1 hg'.1.1,
      low_align hr hw.2.2.2.2 hg.1.2 hg'.1.2⟩
    intro m
    rw [ta, ← agree_eq, orcT]
    simp only [← flat_orc h' c, ← E_eq h' (flat c) flat_plain]
    exact zero_tau (Gd.len h c hg.1.1) ((Gd.len h c hg.1.2).trans hw.2.2.1.symm)
      (Gd.len h' _ hg'.1.1) ((Gd.len h' _ hg'.1.2).trans hw.2.2.1.symm) m

def replies (h : Hash) (c : Ctx) (t : Tr) (k i : ℕ) :=
  (owners h c t k i).map (fun q => merkleNodeOf (h q))

theorem split_replies {b n : ℕ} {l r : Tr} (hk : k ≠ 3)
    (hs : Safe h c (.join b n l r) k i) (hg : Gd h' (flat c) (.join b n l r) k i)
    (eq : replies h c (.join b n l r) k i = replies h' (flat c) (.join b n l r) k i) :
    replies h c l (k-1) (2*i) = replies h' (flat c) l (k-1) (2*i) ∧
    replies h c r (k-1) (2*i+1) = replies h' (flat c) r (k-1) (2*i+1) := by
  rw [Safe,if_neg hk] at hs
  simp only [replies, owners, if_neg hk, List.map_append] at eq
  exact List.append_inj eq (by unfold replies; rw [List.length_map,List.length_map,
    same_length hs.1 (safe_of_good hg.1.1)])

def High (c : Ctx) := ∀ j, 3 ≤ j → ∀ h i q, value h c j i q = merkleNodeOf (h q)

structure Track (h h' : Hash) (c : Ctx) (t : Tr) (k i : ℕ) : Prop where
  good : Gd h c t k i
  aligned : Aligned h c t k i (orcT h' c t k i).1
  ends : E h c t k i = E h' (flat c) t k i

theorem Track.model (a : Track h h' c t k i) :
    E h c t k i = vls merkleNodeOf rsd (shp t) (orcT h' c t k i) := by
  rw [a.ends, E_eq _ _ flat_plain, flat_orc]

theorem join_good {b n : ℕ} {l r : Tr}
    (a : Track h h' c l (k-1) (2*i)) (d : Track h h' c r (k-1) (2*i+1))
    (hg : Gd h' (flat c) (.join b n l r) k i) : Gd h c (.join b n l r) k i := by
  refine ⟨⟨a.good,d.good⟩,?_⟩
  rw [D,a.ends,d.ends]
  exact hg.2

theorem owner_track (hi : High c) (hl : low t = true) (hw : WFt t)
    (hg : Gd h c t 3 i) (hg' : Gd h' (flat c) t 3 i)
    (eq : replies h c t 3 i = replies h' (flat c) t 3 i) : Track h h' c t 3 i := by
  refine ⟨hg,low_align hl hw hg hg',?_⟩
  rw [entries, entries]
  have a : value h c 3 i = fun q => merkleNodeOf (h q) := funext (hi 3 le_rfl h i)
  have d : value h' (flat c) 3 i = fun q => merkleNodeOf (h' q) := by
    funext q; rw [value,finish_plain _ _ flat_plain]
  rw [a,d]
  cases t <;> simpa only [replies, owners, if_true] using eq

theorem track (hi : High c) (fixed : ∀ j, j ≠ 3 → ∀ q, R j q → h' q = h q) :
    ∀ {t k i}, 3 ≤ k → cut t k = true → WFt t → Hosts c R t k i →
      Safe h c t k i → Gd h' (flat c) t k i →
      replies h c t k i = replies h' (flat c) t k i → Track h h' c t k i
  | .tip n, k, i, _, he, hw, _, _, hg, eq => by
    rw [cut,decide_eq_true_eq] at he
    subst k
    exact owner_track hi rfl hw trivial hg eq
  | .join b n l r, k, i, hk, he, hw, hs, safe, hg, eq => by
    by_cases h2 : k = 3
    · subst k
      rw [cut, if_pos rfl] at he
      rw [Safe, if_pos rfl] at safe
      exact owner_track hi he hw safe hg eq
    obtain ⟨el,er⟩ := split_replies h2 safe hg eq
    rw [cut, if_neg h2, Bool.and_eq_true] at he
    rw [Safe, if_neg h2] at safe
    have a := track hi fixed (by omega) he.1 hw.2.2.2.1 hs.left safe.1 hg.1.1 el
    have d := track hi fixed (by omega) he.2 hw.2.2.2.2 hs.right safe.2 hg.1.2 er
    refine ⟨join_good a d hg,⟨?_,a.aligned,d.aligned⟩,?_⟩
    · intro m
      rw [ta, a.model, d.model, agree_eq]
      rfl
    · rw [E, E, a.ends, d.ends]
      refine List.map_congr_left fun p _ => ?_
      change value h c k i (c.ask k i 0 p.1 p.2) = value h' (flat c) k i (c.ask k i 0 p.1 p.2)
      rw [hi k hk, value, finish_plain _ _ flat_plain,
        fixed k h2 _ (hs (.inl ⟨rfl,rfl,rfl⟩) p.1 p.2)]

theorem follows (hi : High c) (fixed : ∀ j, j ≠ 3 → ∀ q, R j q → h' q = h q)
    (hk : 4 ≤ k) (he : cut t k = true) (hw : WFt t) (hs : Hosts c R t k i)
    (safe : Safe h c t k i) (hg : Gd h' (flat c) t k i)
    (eq : replies h c t k i = replies h' (flat c) t k i) (zero : i = 0) :
    Follows h h' c t k := by
  subst i
  cases t with
  | tip n =>
    rw [cut,decide_eq_true_eq] at he
    omega
  | join b n l r =>
    have h2 : k ≠ 3 := by omega
    obtain ⟨el,er⟩ := split_replies h2 safe hg eq
    rw [cut, if_neg h2, Bool.and_eq_true] at he
    rw [Safe, if_neg h2] at safe
    have a := track hi fixed (by omega) he.1 hw.2.2.2.1 hs.left safe.1 hg.1.1 el
    have d := track hi fixed (by omega) he.2 hw.2.2.2.2 hs.right safe.2 hg.1.2 er
    exact ⟨join_good a d hg,a.aligned,d.aligned,a.model,d.model,
      fun x y => (fixed k h2 _ (hs (.inl ⟨rfl,rfl,rfl⟩) x y)).symm⟩

theorem couple (s : Stages Q c R) (hs : Hosts c R t k 0) (hc : AskInjAt c t k 0)
    (hf : Fits t k) (hw : WFt t) (hb : valid t = true) (hd : Widths c t k) (hi : High c)
    (hk : 4 ≤ k) (he : cut t k = true) (room : Signer.sqs (shp t) ≤ 2^40) :
    ∃ (e : Equiv.Perm (Table Q)) (bad : Table Q → Prop),
      pr bad ≤ bound * (1 / 2^86) ∧
      ∀ g, ¬bad g → Goodn merkleNodeOf rsd (shp t) (orcT (read (e g)) c t k 0).1 →
        Follows (read g) (read (e g)) c t k := by
  obtain ⟨e,ok⟩ := shuffle s hs hf he
  refine ⟨e,fun g => ¬Safe (read g) c t k 0, (unsafe_bound s hs hc hf hw hb hd he).trans ?_, ?_⟩
  · have hsq : (Signer.sqs (shp t) : ℝ) ≤ 2^40 := by exact_mod_cast room
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hsq (by positivity)).trans (by norm_num)) (by norm_num [bound])
  · intro g safe good
    have sa := not_not.mp safe
    rw [← flat_orc (read (e g)) c, ← Gd_iff _ _ flat_plain] at good
    have sb := safe_of_good good
    have hc' : AskInjAt (flat c) t k 0 := hc
    exact follows hi (ok g).1 hk he hw hs sa good
      ((ok g).2 (distinct he hf hc' sb) (distinct he hf hc sa) (same_length sb sa)).symm rfl

end
end Guard

/-- Only the owner bank is reindexed. Guard addresses and the raw offer
answers remain fixed even when suffixes of guard chains are shared. -/
theorem guard_map (s : ℕ) (hs : s < 3) : GuardMap s := by
  intro p hps tops ds hd Q hQ
  subst s
  have high : p.uLog < 7 := by unfold HTPos.uLog; omega
  have low : 4 ≤ p.uLog := Nat.le_add_right _ _
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 3
  obtain ⟨hin,hfit⟩ := ask_fts p.nat p.uLog low high tops ds
  obtain ⟨_,wf,bits,hr⟩ := okb_sound (ok_fts _ high low).1
  have hi : AskInjAt c t k 0 := by
    refine Red.Offer.inj_up (Red.Offer.fts_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have a := (ha.anc hfit).2
    exact ⟨by simpa using a, (hr _ _ _ _ ha).2.2 (by omega)⟩
  have mem : ∀ {q : Query}, q.blocks = 1 → q ∈ Q := by
    rintro ⟨n,a⟩ h
    obtain rfl : n = 0 := Nat.succ.inj h
    exact hQ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have room : Signer.sqs (shp t) ≤ 2^40 := by
    change Signer.sqs (shp (ftsShape p.uLog)) ≤ _
    generalize p.uLog = u at high low ⊢
    interval_cases u <;> decide +kernel
  open Red.Offer in
    exact Guard.couple (fts_stages hd hi mem) bank_hosts hi hfit wf bits
      (fts_widths (narrow_fts _ high low)) (fun _ a => fts_high a)
      (by omega) (Guard.cut_fts _ high low) room

theorem prices_of (top : TopPrice 3744996 3) (ht : ∀ l, l < 3 → HTList l)
    (fp : ∀ s, s < 3 → FPrice s) : Prices :=
  ⟨top,ht,fun s hs => f_of_coupling hs (fp s hs) (coupling_of_map (guard_map s hs))⟩

end Next60.Cost

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.BudU
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2769.Signer (Like like_searchM Gd WFt okb_sound ok_ht ok_fts)
open Next60.Cost (Prices hc60 row60 joint60 fts60 HTList FPrice prices_of)

theorem V_second {U : WordFn} {c : Ctx} (h1 : Bud.One c) (A : Judge) (t : Tr) (k : Nat) (ch : RCache) :
    V zSign (againU U c A t k) ch ≤ V zSign (U c A t k) ch * zSign := by
  refine V_bind_le zSign _ _ ch zSign fun x _ => ?_
  obtain ⟨o, c'⟩ := x
  rcases o with _ | ⟨q, a⟩
  · dsimp only; rw [V_pure]; exact one_le_zSign
  · refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

theorem V_secondAsk {c : Ctx} (h1 : Bud.One c) (A : Judge) (t : Tr) (k : Nat) (ch : RCache) :
    V zSign (askU fullU c A t k) ch ≤ V zSign (fullU c A t k) ch * zSign := by
  refine V_bind_le zSign _ _ ch zSign fun x _ => ?_
  obtain ⟨o, c'⟩ := x
  rcases o with _ | q
  · dsimp only; rw [V_pure]; exact one_le_zSign
  · refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-- Before any reread, the implementation pays at most the ideal search
on good hashes and the guard-aware hard bound otherwise. -/
structure Reader {β : Type} (P : Ctx → Judge → Tr → Nat → OracleComp HashSpec β) (U : WordFn) : Prop where
  good : ∀ h c A t k, WFt t → Gd h c t k 0 →
    compBlocks h (P c A t k) ≤ compBlocks h (fullU c A t k)
  cap : ∀ h c A (t : Tr) k w, Bud.One c → Weigh h c w → 0 < t.cap →
    compBlocks h (P c A t k) ≤ t.cap + t.lazyHard w k
  only : ∀ {R : Query → Prop} {c : Ctx}, (∀ k i n a b, R (c.ask k i n a b)) →
    (∀ k i a, OnlyQueries R (c.finish k i a)) → ∀ A t k, OnlyQueries R (P c A t k)
  read : ∀ c, Bud.One c → ∀ A t k ch, V zSign (U c A t k) ch ≤ V zSign (P c A t k) ch * zSign

theorem ideal_reader : Reader fullU (askU fullU) where
  good _ _ _ _ _ _ _ := le_rfl
  cap h c A t k w ho hw _ := full_bound h c w ho hw A k t
  only := only_full
  read _ h := V_secondAsk h

theorem again_reader {U : WordFn} (hu : ProgU U) : Reader U (againU U) :=
  ⟨hu.good,hu.cap,hu.only,fun _ h => V_second h⟩

theorem tables60_of {S : SearchFn} {U : WordFn} {β : Type}
    {P : Ctx → Judge → Tr → Nat → OracleComp HashSpec β}
    (prices : Prices) (hS : Like S) (r : Reader P U) : Tables60 S U where
  top := top_from_price hS prices.top
  ht l hl p ends cr hcr ch fr := by
    have hc : Bud.One (upOf p l ends) := Bud.one_up (one_ht _ _ _) _ _ _ _
    have wf := (okb_sound (ok_ht l (by omega)).1).2.1
    have base := joint60 hl (prices.ht l hl) p ends hcr ch fr (P _ _ _ _)
      (fun h => r.good h _ _ _ _ wf) (fun h => by
        refine (r.cap h (upOf p l ends) _ _ _ (fun _ => 1) hc
          (weigh_ht h l (htTree l p.nat) ends) (ht_caps l hl).1).trans ?_
        rw [(ht_caps l hl).2, Next60.hard_values.1 l hl, row60.1 l hl])
    refine (r.read _ hc _ _ _ _).trans ((mul_le_mul' base le_rfl).trans (le_of_eq ?_))
    rw [pow_one, mul_comm]
  fts p tops ds hd cr hcr ch fr := by
    have sh := sh_lt p
    have hc : Bud.One (upF p tops ds) := Bud.one_up (one_fts _ _ _) _ _ _ _
    have wf := (okb_sound (ok_fts p.uLog (by unfold HTPos.uLog; omega) (Nat.le_add_right _ _)).1).2.1
    have a := at_fts p tops ds
    have base := fts60 p (prices.fts _ sh) tops ds hd hcr ch fr (P _ _ _ _)
      (r.only a.ask a.finish _ _ _) (fun h => r.good h _ _ _ _ wf) (fun h => by
        refine (r.cap h (upF p tops ds) _ _ _ ftsWeight hc
          (weigh_fts h p.nat tops ds hd) (fts_caps _ sh).1).trans ?_
        unfold HTPos.uLog
        rw [(fts_caps _ sh).2, show 4+p.sh+3 = 7+p.sh by omega, Next60.hard_values.2.2 _ sh, row60.2 _ sh])
    refine (r.read _ hc _ _ _ _).trans ((mul_le_mul' base le_rfl).trans (le_of_eq ?_))
    rw [pow_one, mul_comm]

section
variable (top_sign : TopPrice 3744996 3) (ht : ∀ l, l < 3 → HTList l)
  (fp : ∀ s, s < 3 → FPrice s)
include top_sign ht fp

theorem V_sign_again60 {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U)
    (sk : SecretKey) (msg : Message) : V zSign (pairedIdeal S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_sign_again_of_tables hL hU (tables60_of (prices_of top_sign ht fp) hS (again_reader hU))
    fresh_laws sk msg

end

/-- All six stopped lists and the signing-rate top list, including
the owner coupling for the guarded F searches. -/
theorem sign_prices : Prices :=
  prices_of Next60.Cost.top_sign Next60.Cost.ht Next60.Cost.fp

/-- The extra read on the winning indexed path is covered by again_reader. -/
theorem V_sign_again60_closed {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U)
    (sk : SecretKey) (msg : Message) : V zSign (pairedIdeal S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_sign_again60 Next60.Cost.top_sign Next60.Cost.ht Next60.Cost.fp hL hS hU sk msg

theorem V_sign60 (sk : SecretKey) (msg : Message) : V zSign (PairedVerify.NewRow.signEncoded encodeSig sk msg) ∅ ≤ 2 ^ 16 :=
  V_sign_of_tables (tables60_of sign_prices like_searchM ideal_reader) fresh_laws sk msg

theorem V_signS60 {S : SearchFn} {U : WordFn}
    (hL : LinkS S) (hS : Like S) (hU : ProgU U) (sk : SecretKey) (msg : Message) :
    V zSign (pairedIdeal S U sk msg) ∅ ≤ 2 ^ 16 := by
  have r : Reader U U :=
    ⟨hU.good,hU.cap,hU.only,fun _ _ _ _ _ _ => le_mul_of_one_le_right' one_le_zSign⟩
  have capU : WordCap U := fun h c A t k w ho hw ht =>
    (hU.cap h c A t k w ho hw ht).trans (Nat.le_succ _)
  have failure : SameFailure U := by
    intro h c A t k ht
    rw [hU.same h c A t k ht]
    exact same_ask h c A t k ht
  exact V_signIdealS60_le ⟨tables60_of sign_prices hS r, fresh_laws, hL, hU.only, capU, failure⟩ sk msg

theorem V_keygenS60 {S : SearchFn} (hS : Like S) (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 :=
  TopCost.keygen hS sk

theorem V_keygen60 (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := by
  rw [← keygenIdealS_searchM]
  exact V_keygenS60 like_searchM sk

end ShrincsGolfCandidate.S2769.BudU60

/-! # Budget exports. ProgU is defined in UnsentProgCost. -/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign V)

/-- **Signing budget with the program's searches.** -/
theorem V_signS {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U)
    (sk : SecretKey) (msg : Message) : V zSign (pairedIdeal S U sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_signS60 hL hS hU sk msg

/-- **Signing budget of the scheme.** -/
theorem V_sign (sk : SecretKey) (msg : Message) : V zSign (PairedVerify.NewRow.signEncoded encodeSig sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign60 sk msg

/-- **Keygen budget with the program's search.** -/
theorem V_keygenS {S : SearchFn} (hS : Like S) (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := BudU60.V_keygenS60 hS sk

/-- **Keygen budget of the scheme.** -/
theorem V_keygen (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 :=
  BudU60.V_keygen60 sk

end ShrincsGolfCandidate.S2769.BudU
end

section
-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! Transfer the all-message bound through verification and machine output refinement. -/
namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 idealProgram Site)
open ShrincsGolfCandidate.S2769.CapU (allSigns eval_allSigns)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map evalWithAnswerFn_countBlocks withRandomOracle_event_le
  expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open scoped BigOperators ENNReal

/-- The machine code returns what `idealProgram` returns, spends the same blocks, and makes at least as many calls. -/
def OutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).output = evalWithAnswerFn h (idealProgram p input)
def CompRefines (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (idealProgram p input)
def CallsDom (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  calls h (idealProgram p input) ≤ calls h ((sub69 layout image).run p input)

end ShrincsGolfCandidate.S2769.Top
end

section
-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-!
# Winning reads and call domination for the cached signer

The extra read is made only on fresh successes. The length proof counts
every guard visit, even visits to the same address with the same input.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Budgets (zSign V)
open ShrincsGolfCandidate.S2795.Transfer (calls calls_bind)

theorem eval_again (h : Hash) (U : WordFn) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (U c A t k) := by
  unfold againU
  rw [evalWithAnswerFn_bind]
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩ <;> rfl

theorem link_again {U : WordFn} (hU : ProgU U) (h : Hash) (c : Ctx) (A : Judge)
    (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (askU fullU c A t k) :=
  (eval_again h U c A t k).trans (hU.same h c A t k ht)

theorem again_len (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    (asked h (askU fullU c A t k)).length ≤ (asked h (againU fullUP c A t k)).length :=
  (againU_refines h c A t k ht).2.1

/-- The signer budget uses the same prices and empty-cache laws as the
ideal program, with the indexed joint search substituted. -/
theorem V_sign_again
    {S : SearchFn} (hL : LinkS S) (hS : Signer.Like S) (sk : SecretKey) (msg : Message) :
    V zSign (pairedIdeal S (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60_closed hL hS Prog.prog_fullUP sk msg

namespace Again

def Dom (h : Hash) {α : Type} (p q : OracleComp HashSpec α) : Prop :=
  evalWithAnswerFn h p = evalWithAnswerFn h q ∧ calls h q ≤ calls h p

theorem Dom.refl {h : Hash} {α : Type} {p : OracleComp HashSpec α} : Dom h p p := ⟨rfl, le_rfl⟩

theorem Dom.bind {h : Hash} {α β : Type} {p q : OracleComp HashSpec α}
    {f g : α → OracleComp HashSpec β} (hp : Dom h p q) (hk : ∀ x, Dom h (f x) (g x)) :
    Dom h (p >>= f) (q >>= g) := by
  unfold Dom
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, calls_bind, calls_bind, hp.1]
  exact ⟨(hk _).1, Nat.add_le_add hp.2 (hk _).2⟩

variable (h : Hash)

theorem calls_length {α : Type} (p : OracleComp HashSpec α) : calls h p = (asked h p).length := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = (asked h (k (h q))).length + 1
    rw [ih, Nat.add_comm]

theorem joint (c : Ctx) (A : Judge) (t : Tr) (k : Nat) (ht : 0 < t.cap) :
    Dom h (againU fullUP c A t k) (askU fullU c A t k) :=
  ⟨link_again Prog.prog_fullUP h c A t k ht, by
    rw [calls_length, calls_length]; exact again_len h c A t k ht⟩

theorem top (nds : List (List Node)) :
    Dom h (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3))
      (searchM (htCtx 3 0 nds) (htShape 3) (htHeight 3)) := by
  have hp : Signer.Plain (htCtx 3 0 nds) := fun _ _ _ => rfl
  have ha := Signer.ask_ht 3 0 (by decide) (by decide) nds
  refine ⟨searchP_eq h _ hp _ _, ?_⟩
  rw [calls_length, calls_length]
  exact searchP_ge h _ hp ha.1 ha.2

theorem keygen (sk : SecretKey) : Dom h (keygenIdealS searchP sk) (keygenIdeal sk) := by
  rw [← keygenIdealS_searchM]
  unfold keygenIdealS htTreeS
  refine Dom.bind ?_ fun _ => Dom.refl
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem tree (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (up : Node) (c : PrefixCache) :
    Dom h (signTreeS (againU fullUP) seed p l up c) (signTreeS (askU fullU) seed p l up c) := by
  have hp : ∀ i < 3, 0 < (htShape i).cap := by decide +kernel
  unfold signTreeS
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat) with
  | some => exact Dom.refl
  | none =>
    refine Dom.bind ?_ fun _ => Dom.refl
    unfold htTreeU
    exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp l hl)) fun _ => Dom.refl

theorem fts (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    Dom h (ftsOfferU (againU fullUP) seed gd sib) (ftsOfferU (askU fullU) seed gd sib) := by
  have hp : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel
  have hu : gd.pos.uLog < 7 ∧ 4 ≤ gd.pos.uLog := by
    unfold HTPos.uLog HTPos.sh shallow
    split_ifs <;> decide
  unfold ftsOfferU
  exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp _ hu.1 hu.2)) fun _ => Dom.refl

theorem attempt (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : GoodDigest) (c : PrefixCache) :
    Dom h (signAttemptS searchP (againU fullUP) seed t3 r gd c)
      (signAttemptS searchM (askU fullU) seed t3 r gd c) := by
  unfold signAttemptS
  dsimp only
  split
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w2, a2, c2⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w1, a1, c1⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w0, a0, c0⟩)
  · exact Dom.refl
  exact Dom.bind (fts h _ _ _) fun _ => Dom.refl

theorem loop (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r : SaltSeed) : ∀ fuel trial rej c,
    Dom h (signLoopS searchP (againU fullUP) seed msg t3 r fuel trial rej c)
      (signLoopS searchM (askU fullU) seed msg t3 r fuel trial rej c)
  | 0, _, _, _ => Dom.refl
  | fuel + 1, trial, rej, c => by
    rw [signLoopS, signLoopS]
    refine Dom.bind Dom.refl fun a => ?_
    have ih := loop seed msg t3 r fuel
    split
    · exact ih _ _ _
    split
    · exact ih _ _ _
    refine Dom.bind (attempt h _ _ _ _ _) ?_
    rintro (c' | sig)
    · dsimp only
      split
      · exact Dom.refl
      exact ih _ _ _
    exact Dom.refl

theorem sparse (seed : BitVec 128) :
    Dom h (Sparse.treeM searchP seed) (Sparse.treeM searchM seed) := by
  unfold Sparse.treeM
  exact Dom.bind Dom.refl fun _ => Dom.bind (top h _) fun _ => Dom.refl

theorem sign (sk : SecretKey) (msg : Message) :
    Dom h (signIdealS searchP (againU fullUP) sk msg) (signIdeal sk msg) := by
  rw [← signIdealS_self]
  unfold signIdealS signWithFuelS
  refine Dom.bind (sparse h _) fun tc => ?_
  dsimp only
  split
  · exact Dom.refl
  exact Dom.bind Dom.refl fun _ => loop h _ _ _ _ _ _ _ _

end Again
end ShrincsGolfCandidate.S2769.BudU

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme Bud ShrincsGolfCandidate.S2769.Top
open Red (Sizes69 idealProgram)
open ShrincsGolfCandidate.S2795.Transfer (calls_map)

namespace BudU.Again

/-- All three programs return the ideal answer and cover its query count. -/
theorem program (h : Hash) (p : Program) (i : Input Sizes69 p) :
    Dom h (idealProgramS searchP (againU fullUP) p i) (idealProgram p i) := by
  cases p with
  | keygen =>
    have d := keygen h i
    change Dom h (some <$> keygenIdealS searchP i) (some <$> keygenIdeal i)
    exact ⟨by rw [evalWithAnswerFn_map, evalWithAnswerFn_map, d.1],
      by rw [calls_map, calls_map]; exact d.2⟩
  | sign => exact sign h i.1 i.2
  | verify => exact Dom.refl

end BudU.Again

namespace Top

variable {layout : Layout} {image : Program → Riscv.Image}

/-- Refinement of the indexed searches suffices for the completeness theorem. -/
theorem outputRefinesP (ok : ∀ p, ProgOkP layout image p) : OutputRefines layout image :=
  fun h p i => (ok p h i).1.trans (BudU.Again.program h p i).1

theorem callsDomP (ok : ∀ p, ProgOkP layout image p) : CallsDom layout image := by
  intro h p i
  rw [(ok p h i).2.2.1]
  exact (BudU.Again.program h p i).2

end Top
end ShrincsGolfCandidate.S2769
end

section
-- Adapted 2026-12-18 by Kasimir from UnsentAgain in Sikloon-btc PR 1008,
-- 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester PR
-- 974, 92c84d219cf3.

namespace ShrincsGolfCandidate.S2769.BudU.PairedAgain
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2769.BudU.Again (Dom joint sparse)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable (h : Hash)

theorem tree (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (up : Node) (c : PrefixCache) :
    Dom h (pairedTreeS (againU fullUP) seed p l up c) (pairedTreeS (askU fullU) seed p l up c) := by
  have hp : ∀ i < 3, 0 < (htShape i).cap := by decide +kernel
  unfold pairedTreeS
  dsimp only
  cases c.wins.lookup (l, htTree l p.nat) with
  | some => exact Dom.refl
  | none =>
    refine Dom.bind ?_ fun _ => Dom.refl
    unfold pairedTreeU
    exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp l hl)) fun _ => Dom.refl

theorem fts (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) :
    Dom h (pairedOffer (againU fullUP) seed gd sib) (pairedOffer (askU fullU) seed gd sib) := by
  have hp : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel
  have hu : gd.pos.uLog < 7 ∧ 4 ≤ gd.pos.uLog := by
    unfold HTPos.uLog HTPos.sh shallow
    split_ifs <;> decide
  unfold pairedOffer
  exact Dom.bind Dom.refl fun _ => Dom.bind (joint h _ _ _ _ (hp _ hu.1 hu.2)) fun _ => Dom.refl

theorem attempt (seed : BitVec 128) (t3 : Scheme.Top) (r : MRVal) (gd : PairedVerify.Item) (c : PrefixCache) :
    Dom h (pairedAttempt searchP (againU fullUP) seed t3 r gd c)
      (pairedAttempt searchM (askU fullU) seed t3 r gd c) := by
  unfold pairedAttempt
  dsimp only
  split
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w2, a2, c2⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w1, a1, c1⟩)
  · exact Dom.refl
  refine Dom.bind (tree h _ _ (by decide) _ _) ?_
  rintro (_ | ⟨w0, a0, c0⟩)
  · exact Dom.refl
  exact Dom.bind (fts h _ _ _) fun _ => Dom.refl

theorem loop (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r : SaltSeed) : ∀ fuel trial rej c,
    Dom h (pairedLoop searchP (againU fullUP) seed msg t3 r fuel trial rej c)
      (pairedLoop searchM (askU fullU) seed msg t3 r fuel trial rej c)
  | 0, _, _, _ => Dom.refl
  | fuel + 1, trial, rej, c => by
    rw [pairedLoop, pairedLoop]
    refine Dom.bind Dom.refl fun a => ?_
    have ih := loop seed msg t3 r fuel
    split
    · exact ih _ _ _
    split
    · exact ih _ _ _
    refine Dom.bind (attempt h _ _ _ _ _) ?_
    rintro (c' | sig)
    · dsimp only
      split
      · exact Dom.refl
      exact ih _ _ _
    exact Dom.refl

theorem sign (sk : SecretKey) (msg : Message) :
    Dom h (pairedIdeal searchP (againU fullUP) sk msg) (PairedVerify.NewRow.signEncoded encodeSig sk msg) := by
  rw [← PairedVerify.NewRow.pairedIdeal_self]
  unfold pairedIdeal pairedFuel
  refine Dom.bind (sparse h _) fun tc => ?_
  dsimp only
  split
  · exact Dom.refl
  exact Dom.bind Dom.refl fun _ => loop h _ _ _ _ _ _ _ _

theorem accepted (roundtrip : ∀ sg, PairedVerify.NewRow.Encodable sg → decodeSig (encodeSig sg) = some sg)
    (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (pairedIdeal searchP (againU fullUP) sk msg) = some sig) :
    evalWithAnswerFn h (PairedVerify.verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  rw [(sign h sk msg).1] at hs
  rw [PairedVerify.verifyIdeal_eq]
  exact PairedVerify.NewRow.verify_encoded encodeSig decodeSig roundtrip h sk msg sig hs

end ShrincsGolfCandidate.S2769.BudU.PairedAgain

namespace ShrincsGolfCandidate.S2769.BudU.PairedAgain
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP

theorem program_correct (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : evalWithAnswerFn h (pairedIdeal searchP (againU fullUP) sk msg) = some sig) :
    evalWithAnswerFn h (PairedVerify.verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  accepted h PairedVerify.NewRow.wire_roundtrip sk msg sig hs

end ShrincsGolfCandidate.S2769.BudU.PairedAgain
end

section
-- Modified 2026-12-18 by Kasimir for the paired reference program and signing floor.
-- Modified 2026-12-18 by Kasimir. Use the paired program, compression, correctness and call interfaces.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! The two program interfaces use the same signature bytes and verification operation.
Only the indexed search implementation adds rereads. Adapted from ProgramDefs,
ProgramSearchDefs, SkelTop and UnsentAgain in Sikloon-btc PR 1008. -/
namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme Bud
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
namespace Top
open Red (Sizes69 pairedProgram)
def pairedProgramS (S : SearchFn) (U : WordFn) : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdealS S sk
  | .sign, (sk, msg) => pairedIdeal S U sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> PairedVerify.verifyIdeal pk msg sig

/-- Output, compressions, calls and termination of one program. -/
def PairedProgOkS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) (p : Program) : Prop := ∀ (h : Hash) (input : Input Sizes69 p),
  let r := evalWithAnswerFn h ((sub69 layout image).run p input)
  r.output = evalWithAnswerFn h (pairedProgramS S U p input) ∧ r.compressions = compBlocks h (pairedProgramS S U p input) ∧
    calls h ((sub69 layout image).run p input) = calls h (pairedProgramS S U p input) ∧ r.cycles < CYCLE_LIMIT

/-- **What the program proofs must show**, for each of the three programs. -/
abbrev PairedProgOkP := PairedProgOkS searchP (againU fullUP)

def PairedOutputRefines (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).output = evalWithAnswerFn h (pairedProgram p input)
def PairedCallsDom (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  calls h (pairedProgram p input) ≤ calls h ((sub69 layout image).run p input)

end Top
end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec Scheme Bud ShrincsGolfCandidate.S2769.Top
open Red (Sizes69 pairedProgram)
open ShrincsGolfCandidate.S2795.Transfer (calls_map)

namespace BudU.Again

/-- All three programs return the ideal answer and cover its query count. -/
theorem pairedProgram_dom (h : Hash) (p : Program) (i : Input Sizes69 p) :
    Dom h (pairedProgramS searchP (againU fullUP) p i) (pairedProgram p i) := by
  cases p with
  | keygen =>
    have d := keygen h i
    change Dom h (some <$> keygenIdealS searchP i) (some <$> keygenIdeal i)
    exact ⟨by rw [evalWithAnswerFn_map, evalWithAnswerFn_map, d.1],
      by rw [calls_map, calls_map]; exact d.2⟩
  | sign => exact BudU.PairedAgain.sign h i.1 i.2
  | verify => exact Dom.refl

end BudU.Again

namespace Top

variable {layout : Layout} {image : Program → Riscv.Image}

/-- Refinement of the indexed searches suffices for the completeness theorem. -/
theorem pairedOutputRefinesP (ok : ∀ p, PairedProgOkP layout image p) : PairedOutputRefines layout image :=
  fun h p i => (ok p h i).1.trans (BudU.Again.pairedProgram_dom h p i).1

theorem pairedCallsDomP (ok : ∀ p, PairedProgOkP layout image p) : PairedCallsDom layout image := by
  intro h p i
  rw [(ok p h i).2.2.1]
  exact (BudU.Again.pairedProgram_dom h p i).2

end Top
end ShrincsGolfCandidate.S2769
/-! Transfer the indexed programs' compression moments to the honest experiment.
Output refinement and call domination count repeated guard visits in the signer. -/
namespace ShrincsGolfCandidate.S2769.Top

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 pairedProgram)
open ShrincsGolfCandidate.S2769.Bud (SearchFn WordFn againU keygenIdealS pairedIdeal)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map
  evalWithAnswerFn_countBlocks expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (IdealSecure security_of_ideal)
open scoped ENNReal

variable {S : SearchFn} {U : WordFn}

def CompRefinesS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) : Prop := ∀ (h : Hash) (p : Program) (input : Input Sizes69 p),
  (evalWithAnswerFn h ((sub69 layout image).run p input)).compressions = compBlocks h (pairedProgramS S U p input)

attribute [local irreducible] signIdeal keygenIdeal verifyIdeal pairedIdeal keygenIdealS

/-! ### Compression budgets -/

private theorem expectedValue_countBlocks_eq_V {α : Type} (z : ENNReal) (oa : OracleComp HashSpec α) :
    expectedValue (withRandomOracle (Prod.snd <$> countBlocks oa)) (fun n => z ^ n) = V z oa ∅ := by
  rw [withRandomOracle, StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map, ev_map]
  rfl

private theorem evalWithAnswerFn_honest_keygen_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hk : (evalWithAnswerFn h (sub.run .keygen sk)).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .keygen = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkg : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkg] at hk
  cases hkgOut : kgRes.output with
  | none =>
    simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hk]
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsg : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hk]

private theorem evalWithAnswerFn_honest_sign_comp_aux (sub : Submission)
    (h : Hash) (sk : SecretKey) (msg : Message) (n : Nat)
    (hkg : (evalWithAnswerFn h (sub.run .keygen sk)).output.isSome)
    (hsg : (evalWithAnswerFn h (sub.run .sign (sk, msg))).compressions = n) :
    (evalWithAnswerFn h (sub.honest sk msg)).compressions .sign = n := by
  unfold Submission.honest
  rw [evalWithAnswerFn_bind]
  generalize hkgRun : evalWithAnswerFn h (sub.run .keygen sk) = kgRes
  rw [hkgRun] at hkg
  cases hkgOut : kgRes.output with
  | none => simp [hkgOut] at hkg
  | some pk =>
    dsimp only; rw [evalWithAnswerFn_bind]
    generalize hsgRun : evalWithAnswerFn h (sub.run .sign (sk, msg)) = sgRes
    rw [hsgRun] at hsg
    cases hsgOut : sgRes.output with
    | none => simp only [evalWithAnswerFn_pure, Function.update_apply, ↓reduceIte, hsg]
    | some sig =>
      dsimp only; rw [evalWithAnswerFn_bind]
      generalize evalWithAnswerFn h (sub.run .verify (msg, pk, sig)) = vrRes
      simp only [evalWithAnswerFn_pure, Function.update_apply, reduceCtorEq, ↓reduceIte, hsg]

theorem compBlocks_pairedProgram_verify_le (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    compBlocks h (pairedProgramS S U .verify (msg, pk, sig)) ≤ VERIFY_COMPS :=
  (compBlocks_map h (fun ok : Bool => if ok then some () else none) (PairedVerify.verifyIdeal pk msg sig)).trans_le
    (PairedVerify.compBlocks_verifyIdeal_le h pk msg sig)

private theorem evalWithAnswerFn_honest_keygen_comp {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .keygen = compBlocks h (keygenIdealS S sk) := by
  apply evalWithAnswerFn_honest_keygen_comp_aux (sub69 layout image) h sk msg
  rw [hcomp h .keygen sk]
  exact compBlocks_map h some (keygenIdealS S sk)

private theorem evalWithAnswerFn_honest_sign_comp {layout : Layout} {image : Program → Riscv.Image}
    (href : PairedOutputRefines layout image) (hcomp : CompRefinesS S U layout image)
    (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).compressions .sign =
      compBlocks h (pairedIdeal S U sk msg) := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output.isSome := by
    rw [href h .keygen sk]
    change (evalWithAnswerFn h (some <$> keygenIdeal sk)).isSome = true
    rw [evalWithAnswerFn_map]
    rfl
  exact evalWithAnswerFn_honest_sign_comp_aux (sub69 layout image) h sk msg _ hkg (hcomp h .sign (sk, msg))

private theorem withRandomOracle_map' {α β : Type} (f : α → β) (oa : OracleComp HashSpec α) :
    withRandomOracle (f <$> oa) = f <$> withRandomOracle oa := by
  simp only [withRandomOracle, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- **Compression budgets**: both are moments now. -/
theorem budgetsS {layout : Layout} {image : Program → Riscv.Image} (H : ∀ sk msg, V zSign (pairedIdeal S U sk msg) ∅ ≤ 2 ^ 16) (K : ∀ sk, V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16)
    (href : PairedOutputRefines layout image) (hcomp : CompRefinesS S U layout image) : (sub69 layout image).CompressionBudgets := by
  intro sk program budget hbudget
  rw [ev_bind]
  apply expectedValue_le_of_le
  intro msg
  cases program with
  | verify => simp [Program.budget] at hbudget
  | keygen =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_KEYGEN) = Match2769.zKey ^ n := by
      intro n; unfold Match2769.zKey
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => Match2769.zKey ^ (r.compressions .keygen)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg)) (fun n => Match2769.zKey ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .keygen) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (keygenIdealS S sk)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_keygen_comp hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V Match2769.zKey (keygenIdealS S sk)]
    exact K sk
  | sign =>
    simp only [Program.budget, Option.some.injEq] at hbudget
    subst hbudget
    have hpowEq : ∀ n : Nat, (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) = zSign ^ n := by
      intro n; unfold zSign
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, div_mul_eq_mul_div]
    simp_rw [hpowEq]
    have hmap1 : expectedValue (withRandomOracle ((sub69 layout image).honest sk msg)) (fun r => zSign ^ (r.compressions .sign)) =
        expectedValue (withRandomOracle ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg)) (fun n => zSign ^ n) := by
      rw [withRandomOracle_map', ev_map]
    rw [hmap1]
    have heq : ∀ h : Hash, evalWithAnswerFn h ((fun r => r.compressions .sign) <$> (sub69 layout image).honest sk msg) =
        evalWithAnswerFn h (Prod.snd <$> countBlocks (pairedIdeal S U sk msg)) := fun h => by
      rw [evalWithAnswerFn_map, evalWithAnswerFn_map, evalWithAnswerFn_countBlocks]
      exact evalWithAnswerFn_honest_sign_comp href hcomp h sk msg
    rw [expectedValue_withRandomOracle_congr _ _ heq, expectedValue_countBlocks_eq_V zSign (pairedIdeal S U sk msg)]
    exact H sk msg

theorem verifyLimitS {layout : Layout} {image : Program → Riscv.Image}
    (hcomp : CompRefinesS S U layout image) : (sub69 layout image).VerificationCompressionLimit := by
  intro h input
  rw [hcomp h .verify input]
  rcases input with ⟨msg, pk, sig⟩
  refine le_trans (Nat.mul_le_mul_left _ (compBlocks_pairedProgram_verify_le h msg pk sig)) ?_
  exact Bud.verify_compression_allowance

/-- Transfer the ideal security guarantee and the indexed search budgets. -/
theorem certificate_of_programs (hsec : IdealSecure (sizes := Sizes69) pairedProgram)
    {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (H : ∀ sk msg, V zSign (pairedIdeal searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16)
    (K : ∀ sk, V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16)
    (hadm : (sub69 layout image).Admission) (hok : ∀ p, PairedProgOkP layout image p)
    (complete : PairedOutputRefines layout image → (sub69 layout image).Completeness)
    (hcyc : (sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) :
    ShrincsGolf.Certificate (sub69 layout image) C :=
  have href := pairedOutputRefinesP hok
  have hcomp : CompRefinesS searchP (againU fullUP) layout image := fun h p i => (hok p h i).2.1
  { admission := hadm
    completeness := complete href
    compressionBudgets := budgetsS H K href hcomp
    verificationCycles := hcyc
    verificationCycleLimit := hclim
    verificationCompressionLimit := verifyLimitS hcomp
    security := security_of_ideal (sub := sub69 layout image) hsec href (pairedCallsDomP hok)
    termination := fun h p i => (hok p h i).2.2.2 }

end ShrincsGolfCandidate.S2769.Top
end

section
-- Modified 2026-12-18 by Kasimir. Use the paired program, compression, correctness and call interfaces.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.

/-! Indexed top-tree search, including batch recovery, and both honest budgets. -/

namespace ShrincsGolfCandidate.S2769.SearchP

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign OnlyQueries onlyQueries_pure onlyQueries_bind)
open ShrincsGolfCandidate.S2769.Bud (pairedIdeal keygenIdealS againU)
open ShrincsGolfCandidate.S2769.BudU (LinkS asked_only)
open ShrincsGolfCandidate.S2769.BudU.Prog (prog_fullUP only_fillP only_nextP only_askP only_tipP)

section
variable {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
variable (hf : ∀ k i a, OnlyQueries P (c.finish k i a))
include hc hf

private theorem only_tipsP (k i : Nat) : ∀ m es, OnlyQueries P (tipsP c k i m es)
  | 0, _ => onlyQueries_pure _ _
  | m + 1, _ => onlyQueries_bind (only_tipP hc hf _ _ _) fun _ => only_tipsP k i m _

private theorem only_moreP (b n k i : Nat) (l r : PSt) (X Y : List PEnt) :
    ∀ fuel es s q, OnlyQueries P (moreP c b n k i l r X Y fuel es s q)
  | 0, _, _, _ => onlyQueries_pure _ _
  | fuel + 1, es, s, q => by
    rw [moreP.eq_def]
    dsimp only
    split
    · exact onlyQueries_pure _ _
    cases q with
    | cons p ps =>
      exact onlyQueries_bind (only_askP hc hf _ _ _ _ _) fun _ =>
        only_moreP b n k i l r X Y fuel _ _ _
    | nil =>
      dsimp only
      split
      · exact only_moreP b n k i l r X Y fuel _ _ _
      · exact onlyQueries_pure _ _

private theorem only_useP (k i : Nat) (l r : PSt) (F : List PEnt) :
    ∀ ps es out, OnlyQueries P (useP c k i l r F ps es out)
  | [], _, _ => onlyQueries_pure _ _
  | p :: ps, es, out => by
    rw [useP]
    split
    · exact only_useP k i l r F ps _ _
    · exact onlyQueries_bind (only_askP hc hf _ _ _ _ _) fun _ => only_useP k i l r F ps _ _

private theorem only_batchP : ∀ t k i s, OnlyQueries P (batchP c t k i s)
  | .tip _, _, _, .tip _ =>
    onlyQueries_bind (only_tipsP hc hf _ _ _ _) fun _ => onlyQueries_pure _ _
  | .join _ _ tl tr, _, _, .join .. =>
    onlyQueries_bind (only_batchP tl _ _ _) fun _ =>
    onlyQueries_bind (only_batchP tr _ _ _) fun _ =>
    onlyQueries_bind (only_moreP hc hf _ _ _ _ _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (only_useP hc hf _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | .tip _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, .tip _ => onlyQueries_pure _ _

theorem only_searchP : ∀ t k, OnlyQueries P (searchP c t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b n tl tr, k => by
    refine onlyQueries_bind (only_fillP (only_nextP hc hf tl _ _) (only_nextP hc hf tr _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batchP hc hf _ _ _ _) fun _ =>
        onlyQueries_bind (only_batchP hc hf _ _ _ _) fun _ => onlyQueries_pure _ _

end

theorem searchP_ok : LinkS searchP := ⟨only_searchP⟩

theorem blocks_searchP {c : Ctx} (plain : Plain c) (h1 : One c) (h : Hash) (t : Tr) (k : Nat) :
    compBlocks h (searchP c t k) = (asked h (searchP c t k)).length := by
  have e : ∀ q ∈ asked h (searchP c t k), q.blocks = 1 :=
    asked_only h _ (only_searchP (P := fun q => q.blocks = 1) h1
      (fun i j a => by rw [plain i j a]; exact onlyQueries_pure _ _) t k)
  rw [compBlocks_asked, List.map_congr_left e]
  simp

theorem searchP_like : Like searchP where
  good h c t k plain h1 _ _ w g := by
    rw [blocks_searchP plain h1, blocks_search2 c plain h1, (searchP_good h c plain t k w g).length_eq]
  hard h c t k plain h1 _ _ _ := by
    rw [blocks_searchP plain h1]
    exact searchP_calls h c plain t k

theorem searchP_sign (sk : SecretKey) (msg : Message) :
    V zSign (pairedIdeal searchP (againU fullUP) sk msg) ∅ ≤ 2 ^ 16 :=
  BudU60.V_sign_again60_closed searchP_ok searchP_like prog_fullUP sk msg

theorem searchP_key (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS searchP sk) ∅ ≤ 2 ^ 16 :=
  BudU60.V_keygenS60 searchP_like sk

theorem certificateP (hsec : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
    (sizes := Red.Sizes69) Red.pairedProgram) {layout : Layout} {image : Program → Riscv.Image}
    {C : Nat} (hadm : (Top.sub69 layout image).Admission) (hok : ∀ p, Top.PairedProgOkP layout image p)
    (complete : Top.PairedOutputRefines layout image → (Top.sub69 layout image).Completeness)
    (hcyc : (Top.sub69 layout image).VerificationCycles C)
    (hclim : C ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE) :
    ShrincsGolf.Certificate (Top.sub69 layout image) C :=
  Top.certificate_of_programs hsec searchP_sign searchP_key hadm hok complete hcyc hclim

end ShrincsGolfCandidate.S2769.SearchP
end

section
-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Based on SkelTop at PR 1008, 95b69c39d6fd, by PiHiker and matejbester.

namespace ShrincsGolfCandidate.S2769.Top.Paired

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red (Sizes69 pairedProgram Site)
open ShrincsGolfCandidate.S2769.CapU (allSigns eval_allSigns)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Budgets (V zSign countBlocks compBlocks_map ev_bind ev_map evalWithAnswerFn_countBlocks withRandomOracle_event_le
  expectedValue_withRandomOracle_congr)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open scoped BigOperators ENNReal

attribute [local irreducible] PairedVerify.NewRow.signEncoded keygenIdeal PairedVerify.verifyIdeal

/-! ### Completeness and costs -/

theorem evalWithAnswerFn_honest_success_of_sign {layout : Layout} {image : Program → Riscv.Image}
    (href : PairedOutputRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg)).isSome) :
    (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h ((sub69 layout image).run .keygen sk)).output =
      some (evalWithAnswerFn h (keygenIdeal sk)) :=
    (href h .keygen sk).trans (by
      change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
      rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure])
  have hsg : (evalWithAnswerFn h ((sub69 layout image).run .sign (sk, msg))).output =
      evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg) with
  | none => simp [hsig] at hsign
  | some sig =>
    have accepted := hsig
    rw [← PairedVerify.NewRow.pairedIdeal_self] at accepted
    have hvr : (evalWithAnswerFn h ((sub69 layout image).run .verify
        (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output = some () :=
      (href h .verify (msg, evalWithAnswerFn h (keygenIdeal sk), sig)).trans (by
        change evalWithAnswerFn h ((fun ok => if ok then some () else none) <$>
          PairedVerify.verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = some ()
        rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure,
          PairedVerify.NewRow.reference_correct h sk msg sig accepted, if_pos rfl])
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h ((sub69 layout image).run .verify
      (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output.isSome = true
    exact congrArg Option.isSome hvr

theorem evalWithAnswerFn_everyMessageSucceeds_of_good {layout : Layout} {image : Program → Riscv.Image}
    (href : PairedOutputRefines layout image) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (PairedVerify.NewRow.signEncoded encodeSig sk msg)).isSome) :
    evalWithAnswerFn h ((sub69 layout image).everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h ((sub69 layout image).honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← (sub69 layout image).honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- All messages use one oracle, one set of leaves and one selected top tree. -/
theorem signer_total (sk : SecretKey) :
    Pr[= false | withRandomOracle (allSigns sk)] ≤ (2 ^ 136)⁻¹ + (2 ^ 146)⁻¹ := by
  let _ : Finite Site := Red.PkACD.finite_site
  let _ : Fintype Site := Fintype.ofFinite _
  exact CapU.signerCap_exact (simulates CapU.listLaws) sk

/-- Only the output correspondence depends on the choice of machine images. -/
theorem submission_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : PairedOutputRefines layout image) : (sub69 layout image).Completeness := by
  intro sk
  have hsum : Pr[= true | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] +
      Pr[= false | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] = 1 := by
    have hc := probEvent_compl (withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)) (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  have hle : Pr[= false | withRandomOracle ((sub69 layout image).everyMessageSucceeds sk)] ≤ FAILURE := by
    rw [FAILURE, one_div]
    refine le_trans ?_ ((signer_total sk).trans CapU.total_le)
    rw [← probEvent_eq_eq_probOutput, ← probEvent_eq_eq_probOutput]
    refine withRandomOracle_event_le _ _ _ _ fun h hf => ?_
    by_contra hne
    have hgood := (eval_allSigns h sk).mp (Bool.eq_true_of_not_eq_false hne)
    rw [evalWithAnswerFn_everyMessageSucceeds_of_good href h sk hgood] at hf
    cases hf
  exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hle)

end ShrincsGolfCandidate.S2769.Top.Paired
end

section
-- Modified 2026-12-18 by Kasimir. Apply the paired completeness proof.
-- Modified 2026-12-18 by Kasimir. Use the paired program, compression, correctness and call interfaces.
-- Modified 2026-12-17. Count 1743 code words and 368 data bytes for the key generator from nakpolatpublic-creator PR 1013.
-- Modified 2026-12-17. The fold from yukonautominer PR 1012 saves 70 words. The verifier now has 2256 code words and 1296 data bytes.
-- Modified 2026-12-17. Count the 2326 instruction words and 1296 data bytes of the verifier with generated fold tables.
-- Modified 2026-12-17. Place the PR 1008 fold generator in the conversion gap at 0x156c and remove 28 appended words.
-- Modified 2026-12-17. Reuse the unpacker's memory limit for the stack base in the PR 998 key generator from Sikloon-btc PR 1008.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): signer 6,760 code words and 2,400 data bytes (29,440 bytes); total 47,925 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): signer 6,732 code words and 3,024 data bytes (29,952 bytes); total 48,437 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): verifier 2,332 code words and 1,776 data bytes (11,104 bytes); total 49,509 bytes.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generator 1,752 words + 373 bytes (PR 998); total 50,821 bytes.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Share conversion digits and place the signer NTT driver at 0x1604.
-- Modified 2026-12-16. Decode the fold indices and dictionary in place before verifier startup.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Integrate PiHiker PR 993 key generation with the independently packed signer.
-- Modified 2026-12-16. Integrate PiHiker PR 993 short verifier fold and retargeted boot with our packed signer.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Share keygen loops and relocate the subsequent code. Based on the observation in Sikloon-btc PR 991.
-- Modified 2026-12-16. Share the keygen setup constant and reuse zero bytes in the unpacking region.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier is 122 words shorter (17,784 bytes); total 63,225 bytes.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier is 210 words shorter (18,272 bytes); total 63,713 bytes.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier is 250 words shorter (19,112 bytes); total 64,553 bytes.
-- Modified 2026-12-16 (Yukon, group loop): the verifier is 580 words shorter (20,112 bytes); total 65,553 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- The 136-word generator from @prasincs PR 978 runs in both images.
-- The signer also rebuilds 34,096 bytes of reflected DP data using 118 words.
-- Modified 2026-12-16 (Yukon, packed data): sizes for the packed key-generator and signer data segments.
-- Modified 2026-12-16 (Yukon, two unpack passes): signer image size and cycle constants for the 4,384-byte data segment and the two-pass stage.

namespace ShrincsGolfCandidate.S2769.Draft
open ShrincsGolf Machine

/-- The signer schedule bounds seven routines before padding each slot. -/
abbrev SignerCode := Survive.Loop.Row.Final.Blocks

/-- The 231-word packer at 0x6dac ends where Mid.Pack.core starts at 0x7148. -/
def SignerCode.bytes : Nat := 3064 + 29280 + 11736

open Survive Sr.UO.Retry in
/-- Byte counts before any assumptions about how the seven routines execute. -/
theorem scheduled_extent (src : SignerCode) :
    (S54Kg.emuKeygenImage.code.length = 150 ∧
      S54Kg.emuKeygenImage.data.length = 2464) ∧
    (src.parts.image.code.length = 6592 ∧ src.parts.image.data.length = 2912) ∧
    (Survive.verifyImage.code.length = 2546 ∧ Survive.verifyImage.data.length = 1552) := by
  have lens := src.parts.image_lengths (Signer.parts_fit src.length src.limit)
  exact ⟨⟨S54Kg.keygen_extent'.1, S54Kg.keygen_extent'.2.1⟩,
    lens,
    by dsimp only [Survive.verifyImage]; exact verifyCode_length,
    by dsimp only [Survive.verifyImage]; exact verifyDisk_length⟩

theorem scheduled_bytes (sub : Submission) (h : sub.image = Survive.images69) :
    (sub.image .keygen).byteSize + (sub.image .sign).byteSize +
      (sub.image .verify).byteSize = SignerCode.bytes := by
  rw [h]
  exact Survive.algorithm_bytes

set_option maxRecDepth 8000 in
theorem paired_programs : ∀ p, Top.PairedProgOkP layout69 Survive.images69 p := by
  intro p
  cases p with
  | keygen => exact Survive.programs_ok .keygen
  | sign => exact Survive.programs_ok .sign
  | verify => exact Survive.programs_ok .verify

theorem certificate_of_open
    (ideal_secure_j9 : ShrincsGolfCandidate.S2795.Transfer.IdealSecure
      (sizes := Red.Sizes69) Red.pairedProgram) :
    ShrincsGolf.Certificate Survive.submission69 550600 :=
  SearchP.certificateP ideal_secure_j9 Survive.admission69 paired_programs
    (fun h => Top.Paired.submission_completeness h)
    (verify_cycles_shared rfl) (by decide)

end ShrincsGolfCandidate.S2769.Draft
end
