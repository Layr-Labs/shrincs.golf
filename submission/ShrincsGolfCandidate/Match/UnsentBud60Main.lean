import ShrincsGolfCandidate.Match.Unsent60Cost

/-! # Transfer the stopped moments to both signer implementations.
The owner coupling and the two empty-cache laws close the signing tables.
-/

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

-- These checks use the owner rows and the tilted root probabilities from
-- UnsentTab60. Group them by tree before elaborating the coupling proof.
def gF1 := grid Nat.mul rate 543 (ownerRow 4) (ownerRow 4)
def gF51 := grid Nat.mul rate 275 (ownerRow 5) (ownerRow 5)
def gF61 := grid Nat.mul rate 225 (ownerRow 6) (ownerRow 6)

mutual
  theorem hullF1l_ok : hullF1l.valid 8 gF1 = true := by decide +kernel
  theorem hullF1r_ok : hullF1r.valid 8 gF1 = true := by decide +kernel
  theorem hullF1_ok : hullF1.valid 8 gF1 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF1l_ok, hullF1r_ok⟩
  theorem cdfF1 : segment (cdf 8 gF1) startF1 1 1 = true := by decide +kernel
end

theorem rootF4 : sparseTest rate (2*8758) faceF faceF stepF
    (tilt (params 4)) 925 (params 4).R0 = true :=
  root_checked 4 RootChecks.f4

mutual
  theorem hullF51l_ok : hullF51l.valid 8 gF51 = true := by decide +kernel
  theorem hullF51r_ok : hullF51r.valid 8 gF51 = true := by decide +kernel
  theorem hullF51_ok : hullF51.valid 8 gF51 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF51l_ok, hullF51r_ok⟩
  theorem cdfF51 : segment (cdf 8 gF51) startF51 1 1 = true := by decide +kernel
end

theorem rootF5 : sparseTest rate (2*8758) faceF5 faceF5 rootStep (tilt (params 5)) 1146 (params 5).R0 = true :=
  root_checked 5 RootChecks.f5

mutual
  theorem hullF61ll_ok : hullF61ll.valid 8 gF61 = true := by decide +kernel
  theorem hullF61lr_ok : hullF61lr.valid 8 gF61 = true := by decide +kernel
  theorem hullF61l_ok : hullF61l.valid 8 gF61 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF61ll_ok, hullF61lr_ok⟩
  theorem hullF61rl_ok : hullF61rl.valid 8 gF61 = true := by decide +kernel
  theorem hullF61rr_ok : hullF61rr.valid 8 gF61 = true := by decide +kernel
  theorem hullF61r_ok : hullF61r.valid 8 gF61 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF61rl_ok, hullF61rr_ok⟩
  theorem hullF61_ok : hullF61.valid 8 gF61 = true :=
    Bool.and_eq_true_iff.mpr ⟨hullF61l_ok, hullF61r_ok⟩
  theorem cdfF61 : segment (cdf 8 gF61) startF61 1 1 = true := by decide +kernel
end

theorem rootF6 : sparseTest rate (2*8758) faceF6 faceF6 rootStep (tilt (params 6)) 1146 (params 6).R0 = true :=
  root_checked 6 RootChecks.f6

end
end Next60.Cost.Fraction

namespace Next60.Cost
open ShrincsGolf OracleComp Finset
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU60
open ShrincsGolfCandidate.S2795.Budgets (extend)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.Match (tauH Goodn lst tries vls ex_equiv ex_pull)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped BigOperators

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
    let k := p.uLog + 2
    ∃ (e : Equiv.Perm (Q → Ans)) (bad : (Q → Ans) → Prop),
      ShrincsGolfCandidate.Match.pr bad ≤ 1 / 2^86 ∧
      ∀ g, ¬bad g → Goodn merkleNodeOf rsd (shp t) (orcT (extend Q ∅ (e g)) c t k 0).1 →
        Follows (extend Q ∅ g) (extend Q ∅ (e g)) c t k

theorem coupling_of_map {s : ℕ} (hm : GuardMap s) : GuardCoupling s := by
  intro p hps tops ds hd cr _ Q hQ
  obtain ⟨e,bad,hbad,hs⟩ := hm p hps tops ds hd Q hQ
  subst s
  let c := upF p tops ds
  let t := ftsShape p.uLog
  let k := p.uLog + 2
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
    have pay := follows_cost hc we (JudgeAt 0 cr) wf (hs g hgood good)
    unfold guardCharge
    dsimp only [id]
    rw [if_pos pay.1]
    exact pay.2

/-! ### Coupling the guarded and plain searches
All joins consuming guarded values match zero bits. Collect the owner
keys in tree order. The lists of keys are determined strictly below
height two, so we can permute the owner replies after fixing both lists. -/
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

/-- Zero-width joins with enough pairs for the requested list. -/
def low : Tr → Bool
  | .tip _ => true
  | .join b n l r => decide (b = 0 ∧ n ≤ l.cap * l.cap) && low l && low r

def cut : Tr → ℕ → Bool
  | .tip _, k => decide (k = 2)
  | .join b n l r, k => if k = 2 then low (.join b n l r)
    else cut l (k-1) && cut r (k-1)

theorem cut_fts : ∀ u < 7, 4 ≤ u → cut (ftsShape u) (u+2) = true := by decide +kernel

/-- Only the guarded portion of the real tree must be good in advance. -/
def Safe (h : Hash) (c : Ctx) : Tr → ℕ → ℕ → Prop
  | .tip _, _, _ => True
  | .join b n l r, k, i => if k = 2 then Gd h c (.join b n l r) k i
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
    have z : pT (Fin (2^0)) l.cap l.cap n = 0 := by
      simp [pT,pr,cnt,one,not_lt.mpr hn]
    rw [shp, errG, Signer.sqs, low_err l hl, low_err r hr, cap_shp, z]
    push_cast
    ring

theorem unsafe_bound (s : Stages Q c R) :
    ∀ {t k i}, Hosts c R t k i → AskInjAt c t k i → Fits t k → WFt t → Bits t → Widths c t k →
      cut t k = true →
      pr (fun g : Table Q => ¬Safe (read g) c t k i) ≤ Signer.sqs (shp t) * (1/2^126)
  | .tip _, _, _, _, _, _, _, _, _, _ => by simp [pr, Safe, shp, Signer.sqs]
  | .join b n l r, k, i, hs, hc, hf, hw, hb, hd, he => by
    by_cases hk : k = 2
    · simp only [cut, hk, if_true] at he
      simp only [Safe, if_pos hk]
      exact (bad_lists s hs hc hf hw hb hd).trans (low_err _ he).le
    · rw [cut, if_neg hk, Bool.and_eq_true] at he
      have a := unsafe_bound s hs.left hc.left hf.2.1 hw.2.2.2.1 hb.2.1 hd.2.1 he.1
      have d := unsafe_bound s hs.right hc.right hf.2.2 hw.2.2.2.2 hb.2.2 hd.2.2 he.2
      refine (ShrincsGolfCandidate.Match.pr_mono ?_).trans
        ((ShrincsGolfCandidate.Match.pr_or _ _).trans ((add_le_add a d).trans ?_))
      · intro g e
        rw [Safe, if_neg hk] at e
        exact not_and_or.mp e
      · rw [shp, Signer.sqs, Nat.cast_add, Nat.cast_add, add_mul, add_mul]
        exact le_add_of_nonneg_right (by positivity)

def owners (h : Hash) (c : Ctx) : Tr → ℕ → ℕ → List Query
  | .tip n, k, i => keys h c (.tip n) k i
  | .join b n l r, k, i => if k = 2 then keys h c (.join b n l r) k i
    else owners h c l (k-1) (2*i) ++ owners h c r (k-1) (2*i+1)

theorem owners_at {q : Query} : ∀ {t k i}, cut t k = true → q ∈ owners h c t k i →
    ∃ x n a b, At t k i 2 x n ∧ q = c.ask 2 x n a b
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
    (hq : q ∈ owners h c t k i) : R 2 q := by
  obtain ⟨_,_,a,b,hx,rfl⟩ := owners_at he hq
  exact hs hx a b

theorem distinct : ∀ {t k i}, cut t k = true → Fits t k → AskInjAt c t k i →
    Safe h c t k i → (owners h c t k i).Nodup
  | .tip n, _, _, _, _, hc, _ => keys_nodup hc trivial
  | .join b n l r, k, i, he, hf, hc, hs => by
    rw [owners]
    rw [Safe] at hs
    by_cases hk : k = 2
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
    by_cases hk : k = 2
    · rw [if_pos hk] at a u
      rw [if_pos hk, if_pos hk, keys_len a, keys_len u]
    rw [if_neg hk] at a u
    rw [if_neg hk, if_neg hk, List.length_append, List.length_append,
        same_length a.1 u.1, same_length a.2 u.2]

theorem fixed_owners (s : Stages Q c R)
    (eq : ∀ j < 2, ∀ q, R j q → h q = h' q) :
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
      (∀ j, j ≠ 2 → ∀ q, R j q → read (e g) q = read g q) ∧
      let X := owners (read (e g)) (flat c) t k i
      let Y := owners (read g) c t k i
      X.Nodup → Y.Nodup → X.length = Y.length → X.map (fun q => merkleNodeOf (read (e g) q)) = Y.map (fun q => merkleNodeOf (read g q)) := by
  classical
  let lock : Table Q → Table Q := fresh (R 2) (fun _ => 0)
  have both (g : Table Q) := move (B := R 2) (Q := Q) s.mem
    (owners (read g) (flat c) t k i) (owners (read g) c t k i)
    (fun _ hq => owner_mem (c := flat c) hs he hq) (fun _ hq => owner_mem hs he hq)
  choose p hp hm using both
  let T : Table Q → Table Q := fun g => g ∘ p (lock g)
  have fixed (g : Table Q) (q : Q) (hq : ¬R 2 q.val) : T g q = g q :=
    congrArg g (hp _ _ hq)
  have const (g : Table Q) : lock (T g) = lock g := by
    funext q
    by_cases hq : R 2 q.val
    · simp [lock, fresh, ShrincsGolfCandidate.S2795.BudF.ov, hq]
    · simp [lock, fresh, ShrincsGolfCandidate.S2795.BudF.ov, hq, fixed g q hq]
  have inj : Function.Injective T := by
    intro g u e
    have same := (const g).symm.trans ((congrArg lock e).trans (const u))
    change g ∘ p (lock g) = u ∘ p (lock u) at e
    rw [same] at e
    exact (p (lock u)).surjective.injective_comp_right e
  refine ⟨Equiv.ofBijective T (Finite.injective_iff_bijective.mp inj), fun g => ?_⟩
  have stable (j) (hj : j ≠ 2) (q) (hq : R j q) : read (T g) q = read g q := by
    let x : Q := ⟨q,s.mem hq⟩
    exact (read_key (T g) x).trans ((fixed g x (fun a => hj (s.sep hq a))).trans (read_key g x).symm)
  refine ⟨stable, ?_⟩
  have lowEq (j) (hj : j < 2) (q) (hq : R j q) : read g q = read (lock g) q :=
    (read_old (fun a => hj.ne (s.sep hq a)) _ _).symm
  have lowEq' (j) (hj : j < 2) (q) (hq : R j q) : read (T g) q = read (lock g) q :=
    (stable j hj.ne q hq).trans (lowEq j hj q hq)
  dsimp only [Equiv.ofBijective, Equiv.coe_fn_mk]
  rw [fixed_owners (flat_stages s) lowEq' hs hf, fixed_owners s lowEq hs hf]
  exact fun nx ny hlen => hm (lock g) nx ny hlen g

/-- At width zero the stopping time depends only on the lengths. -/
theorem zero_tau {x y u v : List Node} {m : ℕ} (a : x.length = m) (b : y.length = m)
    (d : u.length = m) (e : v.length = m) (j : ℕ) :
    tauH (agree 0) x y j = tauH (agree 0) u v j := by
  have rep (l : List Node) (hl : l.length = m) : ∃ f : Fin m → Node, l = List.ofFn f := by
    rw [← hl]
    exact ⟨l.get,(List.ofFn_get l).symm⟩
  obtain ⟨f,rfl⟩ := rep x a
  obtain ⟨g,rfl⟩ := rep y b
  obtain ⟨p,rfl⟩ := rep u d
  obtain ⟨q,rfl⟩ := rep v e
  simp only [tauH, List.length_ofFn, zero_length]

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

theorem split_replies {b n : ℕ} {l r : Tr} (hk : k ≠ 2)
    (hs : Safe h c (.join b n l r) k i) (hg : Gd h' (flat c) (.join b n l r) k i)
    (eq : replies h c (.join b n l r) k i = replies h' (flat c) (.join b n l r) k i) :
    replies h c l (k-1) (2*i) = replies h' (flat c) l (k-1) (2*i) ∧
    replies h c r (k-1) (2*i+1) = replies h' (flat c) r (k-1) (2*i+1) := by
  rw [Safe,if_neg hk] at hs
  simp only [replies, owners, if_neg hk, List.map_append] at eq
  exact List.append_inj eq (by unfold replies; rw [List.length_map,List.length_map,
    same_length hs.1 (safe_of_good hg.1.1)])

def High (c : Ctx) := ∀ j, 2 ≤ j → ∀ h i q, value h c j i q = merkleNodeOf (h q)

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
    (hg : Gd h c t 2 i) (hg' : Gd h' (flat c) t 2 i)
    (eq : replies h c t 2 i = replies h' (flat c) t 2 i) : Track h h' c t 2 i := by
  refine ⟨hg,low_align hl hw hg hg',?_⟩
  rw [entries, entries]
  have a : value h c 2 i = fun q => merkleNodeOf (h q) := funext (hi 2 le_rfl h i)
  have d : value h' (flat c) 2 i = fun q => merkleNodeOf (h' q) := by
    funext q; rw [value,finish_plain _ _ flat_plain]
  rw [a,d]
  cases t <;> simpa only [replies, owners, if_true] using eq

theorem track (hi : High c) (fixed : ∀ j, j ≠ 2 → ∀ q, R j q → h' q = h q) :
    ∀ {t k i}, 2 ≤ k → cut t k = true → WFt t → Hosts c R t k i →
      Safe h c t k i → Gd h' (flat c) t k i →
      replies h c t k i = replies h' (flat c) t k i → Track h h' c t k i
  | .tip n, k, i, _, he, hw, _, _, hg, eq => by
    rw [cut,decide_eq_true_eq] at he
    subst k
    exact owner_track hi rfl hw trivial hg eq
  | .join b n l r, k, i, hk, he, hw, hs, safe, hg, eq => by
    by_cases h2 : k = 2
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

theorem follows (hi : High c) (fixed : ∀ j, j ≠ 2 → ∀ q, R j q → h' q = h q)
    (hk : 3 ≤ k) (he : cut t k = true) (hw : WFt t) (hs : Hosts c R t k i)
    (safe : Safe h c t k i) (hg : Gd h' (flat c) t k i)
    (eq : replies h c t k i = replies h' (flat c) t k i) (zero : i = 0) :
    Follows h h' c t k := by
  subst i
  cases t with
  | tip n =>
    rw [cut,decide_eq_true_eq] at he
    omega
  | join b n l r =>
    have h2 : k ≠ 2 := by omega
    obtain ⟨el,er⟩ := split_replies h2 safe hg eq
    rw [cut, if_neg h2, Bool.and_eq_true] at he
    rw [Safe, if_neg h2] at safe
    have a := track hi fixed (by omega) he.1 hw.2.2.2.1 hs.left safe.1 hg.1.1 el
    have d := track hi fixed (by omega) he.2 hw.2.2.2.2 hs.right safe.2 hg.1.2 er
    exact ⟨join_good a d hg,a.aligned,d.aligned,a.model,d.model,
      fun x y => (fixed k h2 _ (hs (.inl ⟨rfl,rfl,rfl⟩) x y)).symm⟩

theorem couple (s : Stages Q c R) (hs : Hosts c R t k 0) (hc : AskInjAt c t k 0)
    (hf : Fits t k) (hw : WFt t) (hb : Bits t) (hd : Widths c t k) (hi : High c)
    (hk : 3 ≤ k) (he : cut t k = true) (room : Signer.sqs (shp t) ≤ 2^40) :
    ∃ (e : Equiv.Perm (Table Q)) (bad : Table Q → Prop),
      pr bad ≤ 1 / 2^86 ∧
      ∀ g, ¬bad g → Goodn merkleNodeOf rsd (shp t) (orcT (read (e g)) c t k 0).1 →
        Follows (read g) (read (e g)) c t k := by
  obtain ⟨e,ok⟩ := shuffle s hs hf he
  refine ⟨e,fun g => ¬Safe (read g) c t k 0, (unsafe_bound s hs hc hf hw hb hd he).trans ?_, ?_⟩
  · have bound : (Signer.sqs (shp t) : ℝ) ≤ 2^40 := by exact_mod_cast room
    exact (mul_le_mul_of_nonneg_right bound (by positivity)).trans (by norm_num)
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
  let k := p.uLog + 2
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
    have et : tr (4+p.sh) = shp t := by unfold tr; rw [if_neg (by omega)]; rfl
    rw [← et]; exact sq60 _ (by omega)
  open Red.Offer in
    exact Guard.couple (fts_stages hd hi mem) bank_hosts hi hfit wf bits
      (fts_widths (narrow_fts _ high low)) (fun _ a => fts_high a)
      (by omega) (Guard.cut_fts _ high low) room

theorem prices_of (top : TopList 3744996 topLimit)
    (fp : ∀ s, s < 3 → FPrice s) (gm : ∀ s, s < 3 → GuardMap s) : Prices :=
  ⟨top,ht_lists,fun s hs => f_of_coupling hs (fp s hs) (coupling_of_map (gm s hs))⟩

end Next60.Cost

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

/-! The 16-owner F list. Both joins above the owners use width eight.
The upper three levels all charge one block per list entry. -/

def halfF4 := double 9 8758 (double 8 2228 (double 8 836 (shp (ownerShape 4))))
theorem shapeF4 : tr 4 = .join 6 mF halfF4 halfF4 := by rfl

theorem majorF : Major 8758 outF3 faceF := by
  refine major_row (by decide) ?_
  intro i hi he
  by_cases a : i < 3001
  · exact segment_ok monoFa i hi a
  by_cases b : i < 6001
  · exact segment_ok monoFb i (by omega) b
  · exact segment_ok monoFc i (by omega) he

theorem f_paid {s n : ℕ} (hs : s < 3) {l r : Shp}
    (shape : tr (4+s) = .join 6 n l r) (hc : l.cap = r.cap) (hC : l.cap ≤ mCap 4 1)
    {A D : List ℕ} (a : Mon A) (d : Mon D)
    (ba : Weighted.Bound merkleNodeOf rsd ftsWeight zr l (4+s+1) A)
    (bd : Weighted.Bound merkleNodeOf rsd ftsWeight zr r (4+s+1) D)
    (check : RootPay (params (4+s)) zr A D) : FPrice s := by
  have hx : (↑(BudU.hit 0) : ℝ) = ((params (4+s)).B : ℝ) / Tt := by
    change (↑(BudU.hit 0) : ℝ) = (↑(K_HIT_144 * N_SKIP (lay (4+s))) : ℝ) / Tt
    rw [(row60.2 s hs).2.1, BudU.hit, Tt]
    push_cast
    norm_num
  have cap' : l.cap ≤ (params (4+s)).C := by
    change l.cap ≤ mCap (min (4+s) 4) 1
    rwa [min_eq_right (by omega)]
  have z0 := zero_le_one.trans zr_one
  unfold FPrice
  rw [hx,shape]
  refine geo_pay check zr_one cap' a d (fun T => Finset.expect_nonneg fun o _ =>
    by split_ifs <;> positivity) ?_
  intro la ld T
  have e := Weighted.join_bound merkleNodeOf rsd ftsWeight zr_one 6 n (4+s+1) T l r
    (bal_rsd (by decide)) hc a d la ld ba bd
  have unit : ftsWeight (4+s+1) = 1 := by rw [show 4+s+1 = s+5 by omega]; rfl
  rw [unit,pow_one] at e
  exact e

theorem priceF4 : FPrice 0 := by
  have bal : BalAt merkleNodeOf rsd (tr 4) :=
    (okb_sound (ok_fts 4 (by decide) (by decide)).1).2.2.1.bal
  rw [shapeF4] at bal
  have hu : zr * S ≤ rate := by rw [zr_zR']; exact zS_rate.1
  have b9 := bal.2.1
  have b8 := b9.2.1
  have bo := b8.2.1
  obtain ⟨ta,la,ba⟩ := owner_bd zr_one hu 4 bo.2.1
  have p : Bounds 8 543 836 zr (ownerRow 4) (ownerRow 4) outF1 :=
    curve_ok zr_one hu ta ta (by decide) la la hullF1_ok
      (fun i a b => segment_ok cdfF1 i a (by omega))
  have q : Bounds 8 836 2228 zr outF1 outF1 outF2 :=
    curve_ok zr_one hu p.1 p.1 (by decide) p.2.1 p.2.1 hullF2_ok
      (fun i a b => segment_ok cdfF2 i a (by omega))
  have r : Bounds 9 2228 8758 zr outF2 outF2 outF3 :=
    curve_ok zr_one hu q.1 q.1 (by decide) q.2.1 q.2.1 hullF3_ok
      (fun i a b => segment_ok cdfF3 i a (by omega))
  have wp (k : ℕ) (h : 2 ≤ k) : zr ^ ftsWeight k = zr := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm]; exact pow_one _
  have bp := (show Bounds 8 543 836 (zr ^ ftsWeight 2) _ _ _ by rw [wp 2 (by decide)]; exact p).weighted
    zr_one ta ta la la rfl rfl bo ba ba
  have bq := (show Bounds 8 836 2228 (zr ^ ftsWeight 3) _ _ _ by rw [wp 3 (by decide)]; exact q).weighted
    zr_one p.1 p.1 p.2.1 p.2.1 rfl rfl b8 bp bp
  have br := (show Bounds 9 2228 8758 (zr ^ ftsWeight 4) _ _ _ by rw [wp 4 (by decide)]; exact r).weighted
    zr_one q.1 q.1 q.2.1 q.2.1 rfl rfl b9 bq bq
  exact f_paid (by decide : 0 < 3) shapeF4 rfl (by decide) r.1.1 r.1.1 br br
    (sparse_pay (params_ok 4 (by decide)).1 zr_one zr_lo hu majorF majorF
      (by decide) (by decide) r.1.1 r.1.1 r.2.1 r.2.1 rootF4)

end
end Next60.Cost.Fraction

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.BudU
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

/-! F with 32 owners. -/

def halfF5 := (double 9 8758 (double 8 2228 (double 4 836 (double 8 147 (shp (ownerShape 5))))))
theorem shapeF5 : tr 5 = .join 6 mF halfF5 halfF5 := by rfl

/-! F with 64 owners. -/

def halfF6 := (double 9 8758 (double 8 2228 (double 4 836 (double 4 147 (double 8 80 (shp (ownerShape 6)))))))
theorem shapeF6 : tr 6 = .join 6 mF halfF6 halfF6 := by rfl

theorem priceF5 : FPrice 1 := by
  have major : Major 8758 outF54 faceF5 := by
    refine major_row (by decide) ?_
    intro x hi he
    by_cases a : x < 3001
    · exact segment_ok monoF5a x hi a
    by_cases b : x < 6001
    · exact segment_ok monoF5b x (by omega) b
    · exact segment_ok monoF5c x (by omega) he
  have bal : BalAt merkleNodeOf rsd (tr 5) :=
    (okb_sound (ok_fts 5 (by decide) (by decide)).1).2.2.1.bal
  rw [shapeF5] at bal
  have hu : zr * S ≤ rate := by rw [zr_zR']; exact zS_rate.1
  have wp (k : ℕ) (h : 2 ≤ k) : zr ^ ftsWeight k = zr := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm]; exact pow_one _
  have bal4 := bal.2.1
  have bal3 := bal4.2.1
  have bal2 := bal3.2.1
  have bal1 := bal2.2.1
  obtain ⟨ta,la,ba⟩ := owner_bd zr_one hu 5 bal1.2.1
  have row1 : Bounds 8 275 147 zr (ownerRow 5) (ownerRow 5) outF51 :=
    curve_ok zr_one hu ta ta (by decide) la la hullF51_ok
      (fun x a b => segment_ok cdfF51 x a (by omega))
  have bd1 := (show Bounds 8 275 147 (zr ^ ftsWeight 2) _ _ _ by rw [wp 2 (by decide)]; exact row1).weighted
    zr_one ta ta la la rfl rfl bal1 ba ba
  have row2 : Bounds 4 147 836 zr outF51 outF51 outF52 := by
    refine curve_ok zr_one hu row1.1 row1.1 (by decide) row1.2.1 row1.2.1 hullF52_ok ?_
    intro x hx he
    by_cases small : x < 41
    · exact segment_ok cdfF52a x hx small
    · exact segment_ok cdfF52b x (by omega) (by omega)
  have bd2 := (show Bounds 4 147 836 (zr ^ ftsWeight 3) _ _ _ by rw [wp 3 (by decide)]; exact row2).weighted
    zr_one row1.1 row1.1 row1.2.1 row1.2.1 rfl rfl bal2 bd1 bd1
  have row3 : Bounds 8 836 2228 zr outF52 outF52 outF53 :=
    curve_ok zr_one hu row2.1 row2.1 (by decide) row2.2.1 row2.2.1 hullF53_ok
      (fun x a b => segment_ok cdfF53 x a (by omega))
  have bd3 := (show Bounds 8 836 2228 (zr ^ ftsWeight 4) _ _ _ by rw [wp 4 (by decide)]; exact row3).weighted
    zr_one row2.1 row2.1 row2.2.1 row2.2.1 rfl rfl bal3 bd2 bd2
  have row4 : Bounds 9 2228 8758 zr outF53 outF53 outF54 :=
    curve_ok zr_one hu row3.1 row3.1 (by decide) row3.2.1 row3.2.1 hullF54_ok
      (fun x a b => segment_ok cdfF54 x a (by omega))
  have bd4 := (show Bounds 9 2228 8758 (zr ^ ftsWeight 5) _ _ _ by rw [wp 5 (by decide)]; exact row4).weighted
    zr_one row3.1 row3.1 row3.2.1 row3.2.1 rfl rfl bal4 bd3 bd3
  exact f_paid (by decide : 1 < 3) shapeF5 rfl (by decide) row4.1.1 row4.1.1 bd4 bd4
    (sparse_pay (params_ok 5 (by decide)).1 zr_one zr_lo hu major major
      (by decide) (by decide) row4.1.1 row4.1.1 row4.2.1 row4.2.1 rootF5)

theorem priceF6 : FPrice 2 := by
  have major : Major 8758 outF65 faceF6 := by
    refine major_row (by decide) ?_
    intro x hi he
    by_cases a : x < 3001
    · exact segment_ok monoF6a x hi a
    by_cases b : x < 6001
    · exact segment_ok monoF6b x (by omega) b
    · exact segment_ok monoF6c x (by omega) he
  have bal : BalAt merkleNodeOf rsd (tr 6) :=
    (okb_sound (ok_fts 6 (by decide) (by decide)).1).2.2.1.bal
  rw [shapeF6] at bal
  have hu : zr * S ≤ rate := by rw [zr_zR']; exact zS_rate.1
  have wp (k : ℕ) (h : 2 ≤ k) : zr ^ ftsWeight k = zr := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm]; exact pow_one _
  have bal5 := bal.2.1
  have bal4 := bal5.2.1
  have bal3 := bal4.2.1
  have bal2 := bal3.2.1
  have bal1 := bal2.2.1
  obtain ⟨ta,la,ba⟩ := owner_bd zr_one hu 6 bal1.2.1
  have row1 : Bounds 8 225 80 zr (ownerRow 6) (ownerRow 6) outF61 :=
    curve_ok zr_one hu ta ta (by decide) la la hullF61_ok
      (fun x a b => segment_ok cdfF61 x a (by omega))
  have bd1 := (show Bounds 8 225 80 (zr ^ ftsWeight 2) _ _ _ by rw [wp 2 (by decide)]; exact row1).weighted
    zr_one ta ta la la rfl rfl bal1 ba ba
  have row2 : Bounds 4 80 147 zr outF61 outF61 outF62 := by
    refine curve_ok zr_one hu row1.1 row1.1 (by decide) row1.2.1 row1.2.1 hullF62_ok ?_
    intro x hx he
    by_cases small : x < 41
    · exact segment_ok cdfF62a x hx small
    · exact segment_ok cdfF62b x (by omega) (by omega)
  have bd2 := (show Bounds 4 80 147 (zr ^ ftsWeight 3) _ _ _ by rw [wp 3 (by decide)]; exact row2).weighted
    zr_one row1.1 row1.1 row1.2.1 row1.2.1 rfl rfl bal2 bd1 bd1
  have row3 : Bounds 4 147 836 zr outF62 outF62 outF63 := by
    refine curve_ok zr_one hu row2.1 row2.1 (by decide) row2.2.1 row2.2.1 hullF63_ok ?_
    intro x hx he
    by_cases small : x < 41
    · exact segment_ok cdfF63a x hx small
    · exact segment_ok cdfF63b x (by omega) (by omega)
  have bd3 := (show Bounds 4 147 836 (zr ^ ftsWeight 4) _ _ _ by rw [wp 4 (by decide)]; exact row3).weighted
    zr_one row2.1 row2.1 row2.2.1 row2.2.1 rfl rfl bal3 bd2 bd2
  have row4 : Bounds 8 836 2228 zr outF63 outF63 outF64 :=
    curve_ok zr_one hu row3.1 row3.1 (by decide) row3.2.1 row3.2.1 hullF64_ok
      (fun x a b => segment_ok cdfF64 x a (by omega))
  have bd4 := (show Bounds 8 836 2228 (zr ^ ftsWeight 5) _ _ _ by rw [wp 5 (by decide)]; exact row4).weighted
    zr_one row3.1 row3.1 row3.2.1 row3.2.1 rfl rfl bal4 bd3 bd3
  have row5 : Bounds 9 2228 8758 zr outF64 outF64 outF65 :=
    curve_ok zr_one hu row4.1 row4.1 (by decide) row4.2.1 row4.2.1 hullF65_ok
      (fun x a b => segment_ok cdfF65 x a (by omega))
  have bd5 := (show Bounds 9 2228 8758 (zr ^ ftsWeight 6) _ _ _ by rw [wp 6 (by decide)]; exact row5).weighted
    zr_one row4.1 row4.1 row4.2.1 row4.2.1 rfl rfl bal5 bd4 bd4
  exact f_paid (by decide : 2 < 3) shapeF6 rfl (by decide) row5.1.1 row5.1.1 bd5 bd5
    (sparse_pay (params_ok 6 (by decide)).1 zr_one zr_lo hu major major
      (by decide) (by decide) row5.1.1 row5.1.1 row5.2.1 row5.2.1 rootF6)

theorem f_prices : ∀ s, s < 3 → FPrice s := by
  intro s hs
  interval_cases s
  · exact priceF4
  · exact priceF5
  · exact priceF6

/-- All seven list prices, including the comparison for shared guards. -/
theorem sign_prices : Prices := prices_of top_sign f_prices guard_map

end
end Next60.Cost.Fraction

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
open Next60.Cost.Fraction (sign_prices)
open Next60.Cost (Prices EmptyLaws top_key emptyLaws laws_of hc60 row60 top60 key60 joint60 fts60)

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
  top := top60 hS prices.top
  ht l hl p ends cr hcr ch fr := by
    have hc : Bud.One (upOf p l ends) := Bud.one_up (one_ht _ _ _) _ _ _ _
    have wf := (okb_sound (ok_ht l (by omega)).1).2.1
    have base := joint60 hl (prices.ht l hl) p ends hcr ch fr (P _ _ _ _)
      (fun h => r.good h _ _ _ _ wf) (fun h => by
        refine (r.cap h (upOf p l ends) _ _ _ (fun _ => 1) hc
          (weigh_ht h l (htTree l p.nat) ends) (ht_caps l hl).1).trans ?_
        rw [(ht_caps l hl).2, Next60.hard_values.1 l hl, (row60.1 l hl).2.2])
    refine (r.read _ hc _ _ _ _).trans ((mul_le_mul' base le_rfl).trans (le_of_eq ?_))
    rw [mul_right_comm, ← pow_succ, (row60.1 l hl).1]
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
        rw [(fts_caps _ sh).2, show 4+p.sh+2 = 6+p.sh by omega, Next60.hard_values.2.2 _ sh, (row60.2 _ sh).2.2])
    refine (r.read _ hc _ _ _ _).trans ((mul_le_mul' base le_rfl).trans (le_of_eq ?_))
    rw [mul_right_comm, ← pow_succ, (row60.2 _ sh).1]

section
variable (prices : Prices) (laws : EmptyLaws)
include prices laws

theorem V_sign_again60 {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U)
    (sk : SecretKey) (msg : Message) : V zSign (signIdealS S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS60_le ⟨tables60_of prices hS (again_reader hU), laws_of laws, hL,
    own_again hU, again_cap hU, same_again hU⟩ sk msg

end

/-- Apply the program-search bound with all numerical and distributional
premises discharged. V_sign_again60 also remains available to UnsentAgain. -/
theorem V_sign_again60_closed {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U)
    (sk : SecretKey) (msg : Message) : V zSign (signIdealS S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_sign_again60 sign_prices emptyLaws hL hS hU sk msg

theorem V_sign60 (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := by
  rw [← signIdealS_self]
  exact V_signIdealS60_le ⟨tables60_of sign_prices like_searchM ideal_reader, laws_of emptyLaws, link_searchM,
    own_ask, ask_cap, same_ask⟩ sk msg

theorem V_keygenS60 {S : SearchFn} (hS : Like S) (sk : SecretKey) :
    V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 :=
  V_keygenIdealS60_le (key60 hS top_key) sk

theorem V_keygen60 (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := by
  rw [← keygenIdealS_searchM]
  exact V_keygenS60 like_searchM sk

theorem V_signS60 {S : SearchFn} {U : WordFn}
    (hL : LinkS S) (hS : Like S) (hU : ProgU U) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 := by
  have r : Reader U U :=
    ⟨hU.good,hU.cap,hU.only,fun _ _ _ _ _ _ => le_mul_of_one_le_right' one_le_zSign⟩
  have capU : WordCap U := fun h c A t k w ho hw ht =>
    (hU.cap h c A t k w ho hw ht).trans (Nat.le_succ _)
  have failure : SameFailure U := by
    intro h c A t k ht
    rw [hU.same h c A t k ht]
    exact same_ask h c A t k ht
  exact V_signIdealS60_le ⟨tables60_of sign_prices hS r, laws_of emptyLaws, hL, hU.only, capU, failure⟩ sk msg

end ShrincsGolfCandidate.S2769.BudU60
