-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.Match.Unsent60Cost

-- Elaborate one cost calculation at a time to limit memory use.
set_option Elab.async false

/-! # Transfer the stopped moments to both signer implementations.
The owner coupling and the two empty-cache laws close the signing tables.
-/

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

def gF1 := grid Nat.mul rate 543 (ownerRow 4) (ownerRow 4)
def startF1 (_ : ℕ) := 18460703601730371224
def hullF1l : Hull :=
  (.fork 34 (.fork 7 (.ray 18462612055655043216 4403056351043 418554656744872)
    (.fork 17 (.ray 18467064055457821902 1858082479554 191017368064705)
    (.ray 18468766844362838998 1456744554733 183908496236323)))
    (.fork 80 (.ray 18474612277461989799 784107725537 97534137383589)
    (.fork 98 (.ray 18476300707532137645 694280456577 86715909844029)
    (.ray 18481857779646201144 471416898530 81955110659025))))
def hullF1r : Hull :=
  (.fork 366 (.fork 172 (.ray 18484249733543721122 399346166915 66134315894736)
    (.fork 291 (.ray 18485693640238891320 365527329070 56944677937912)
    (.ray 18493819100370620966 256567229256 42250470567154)))
    (.fork 455 (.ray 18496541576791797385 227174924145 48168547867907)
    (.fork 712 (.ray 18498212695825799613 212587703914 51036572015869)
    (.ray 18509469898618407894 150877048890 32556959905003))))
def hullF1 := Hull.fork 129 hullF1l hullF1r
def outF1 := row (curve 8 1 startF1 hullF1) 836

def gF2 := grid Nat.mul rate 836 outF1 outF1
def startF2 (_ : ℕ) := 18503526735120925513
def hullF2ll : Hull :=
  (.fork 11 (.fork 4 (.ray 18507357808743691457 13624900280678 770873921299787)
    (.ray 18514650395847698627 6076627559874 842359413505555))
    (.fork 23 (.ray 18521370484706613559 3776618860442 273181810019823)
    (.ray 18529289421534081674 2426357674759 174815117806209)))
def hullF2lr : Hull :=
  (.fork 125 (.fork 72 (.ray 18539144957920885570 1442714931648 215212056265830)
    (.ray 18547749674387396233 979604412162 100052892852816))
    (.fork 216 (.ray 18556020654015641009 718698762812 101070552980659)
    (.fork 292 (.ray 18563223030957679819 582473856693 87827131343274)
    (.ray 18569448788950801941 498912654919 91259359240136))))
def hullF2l := Hull.fork 40 hullF2ll hullF2lr
def hullF2rl : Hull :=
  (.fork 538 (.fork 438 (.ray 18579183318167482403 386846994158 55226766576005)
    (.ray 18584529135403559191 338762029366 65349113272422))
    (.fork 694 (.ray 18591666546796305347 286971719396 42776247287034)
    (.ray 18597474923477004677 254096280241 36734069753099)))
def hullF2rr : Hull :=
  (.fork 1330 (.fork 1071 (.ray 18604274740331754057 222512189183 54571112450767)
    (.ray 18610654489831056057 199212562786 32874129620785))
    (.fork 1618 (.ray 18617012643646753483 180336379720 39185247794519)
    (.fork 2019 (.ray 18624064741035498738 163248790114 31977624281558)
    (.ray 18645722537224675370 121101589765 32339944140588))))
def hullF2r := Hull.fork 844 hullF2rl hullF2rr
def hullF2 := Hull.fork 340 hullF2l hullF2r
def outF2 := row (curve 8 1 startF2 hullF2) 2228

def gF3 := grid Nat.mul rate 2228 outF2 outF2
def startF3 (_ : ℕ) := 18638290629533612796
def hullF3llll : Hull :=
  (.ray 18648427230779705891 15233614379766 1248171818849395)
def hullF3lllr : Hull :=
  (.fork 8 (.ray 18658908268157518085 7844774308472 1318990837628923)
    (.ray 18673105888852892303 4316981622362 957244117852767))
def hullF3lll := Hull.fork 3 hullF3llll hullF3lllr
def hullF3llrl : Hull :=
  (.ray 18685254256786329095 2804371676143 399480390483875)
def hullF3llrr : Hull :=
  (.fork 55 (.ray 18702161821448046972 1667482471010 220190829256422)
    (.ray 18714415165296875298 1223368917134 308138026671647))
def hullF3llr := Hull.fork 29 hullF3llrl hullF3llrr
def hullF3ll := Hull.fork 15 hullF3lll hullF3llr
def hullF3lrll : Hull :=
  (.ray 18733472267286613429 812494128108 203743017029703)
def hullF3lrlr : Hull :=
  (.fork 236 (.ray 18753346259631636128 570297623890 104803782843272)
    (.ray 18774894520841494449 391539404924 132589055130927))
def hullF3lrl := Hull.fork 160 hullF3lrll hullF3lrlr
def hullF3lrrl : Hull :=
  (.ray 18795299064460015450 287257675055 67110986573323)
def hullF3lrrr : Hull :=
  (.fork 854 (.ray 18817396396912507280 213094143589 73116079805315)
    (.ray 18832505414704139337 178530400741 63285246825906))
def hullF3lrr := Hull.fork 583 hullF3lrrl hullF3lrrr
def hullF3lr := Hull.fork 381 hullF3lrl hullF3lrr
def hullF3l := Hull.fork 91 hullF3ll hullF3lr
def hullF3rlll : Hull :=
  (.ray 18843343303593354963 158077983551 43107232741717)
def hullF3rllr : Hull :=
  (.fork 1509 (.ray 18856442797183117530 138428937834 56944575643455)
    (.ray 18868697403192272172 122570538503 52100243011797))
def hullF3rll := Hull.fork 1304 hullF3rlll hullF3rllr
def hullF3rlrl : Hull :=
  (.ray 18879833211361854399 110956492225 34649302815431)
def hullF3rlrr : Hull :=
  (.fork 2741 (.ray 18896901590862216753 96095822709 38063179453050)
    (.ray 18909682996329160135 86990361106 33170268225951))
def hullF3rlr := Hull.fork 2244 hullF3rlrl hullF3rlrr
def hullF3rl := Hull.fork 1870 hullF3rll hullF3rlr
def hullF3rrll : Hull :=
  (.ray 18928138827344445136 76177485436 32632910583431)
def hullF3rrlr : Hull :=
  (.fork 4713 (.ray 18941171797202826854 69726355462 35483041602170)
    (.ray 18955428122006998939 63821542785 27385104072551))
def hullF3rrl := Hull.fork 3947 hullF3rrll hullF3rrlr
def hullF3rrrl : Hull :=
  (.ray 18971830244461966382 57774197636 27047274672479)
def hullF3rrrr : Hull :=
  (.fork 7767 (.ray 18985637332167637303 53469726654 22492399369130)
    (.ray 19031561161240339579 41920492768 21997126673152))
def hullF3rrr := Hull.fork 6263 hullF3rrrl hullF3rrrr
def hullF3rr := Hull.fork 5298 hullF3rrl hullF3rrr
def hullF3r := Hull.fork 3334 hullF3rl hullF3rr
def hullF3 := Hull.fork 1034 hullF3l hullF3r
def outF3 := row (curve 9 1 startF3 hullF3) 8758

def faceF := curve 9 1 startF3 hullF3
def stepF (s : ℕ) := 4 + s/400
def halfF4 := double 9 8758 (double 8 2228 (double 8 836 (shp (ownerShape 4))))
theorem shapeF4 : tr 4 = .join 6 mF halfF4 halfF4 := by rfl
theorem hullF1l_ok : hullF1l.valid 8 gF1 = true := by decide +kernel
theorem hullF1r_ok : hullF1r.valid 8 gF1 = true := by decide +kernel
theorem hullF1_ok : hullF1.valid 8 gF1 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF1l_ok, hullF1r_ok⟩
theorem cdfF1 : segment (cdf 8 gF1) startF1 1 1 = true := by decide +kernel

theorem hullF2ll_ok : hullF2ll.valid 8 gF2 = true := by decide +kernel
theorem hullF2lr_ok : hullF2lr.valid 8 gF2 = true := by decide +kernel
theorem hullF2l_ok : hullF2l.valid 8 gF2 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF2ll_ok, hullF2lr_ok⟩
theorem hullF2rl_ok : hullF2rl.valid 8 gF2 = true := by decide +kernel
theorem hullF2rr_ok : hullF2rr.valid 8 gF2 = true := by decide +kernel
theorem hullF2r_ok : hullF2r.valid 8 gF2 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF2rl_ok, hullF2rr_ok⟩
theorem hullF2_ok : hullF2.valid 8 gF2 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF2l_ok, hullF2r_ok⟩
theorem cdfF2 : segment (cdf 8 gF2) startF2 1 1 = true := by decide +kernel

theorem hullF3llll_ok : hullF3llll.valid 9 gF3 = true := by decide +kernel
theorem hullF3lllr_ok : hullF3lllr.valid 9 gF3 = true := by decide +kernel
theorem hullF3lll_ok : hullF3lll.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3llll_ok, hullF3lllr_ok⟩
theorem hullF3llrl_ok : hullF3llrl.valid 9 gF3 = true := by decide +kernel
theorem hullF3llrr_ok : hullF3llrr.valid 9 gF3 = true := by decide +kernel
theorem hullF3llr_ok : hullF3llr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3llrl_ok, hullF3llrr_ok⟩
theorem hullF3ll_ok : hullF3ll.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3lll_ok, hullF3llr_ok⟩
theorem hullF3lrll_ok : hullF3lrll.valid 9 gF3 = true := by decide +kernel
theorem hullF3lrlr_ok : hullF3lrlr.valid 9 gF3 = true := by decide +kernel
theorem hullF3lrl_ok : hullF3lrl.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3lrll_ok, hullF3lrlr_ok⟩
theorem hullF3lrrl_ok : hullF3lrrl.valid 9 gF3 = true := by decide +kernel
theorem hullF3lrrr_ok : hullF3lrrr.valid 9 gF3 = true := by decide +kernel
theorem hullF3lrr_ok : hullF3lrr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3lrrl_ok, hullF3lrrr_ok⟩
theorem hullF3lr_ok : hullF3lr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3lrl_ok, hullF3lrr_ok⟩
theorem hullF3l_ok : hullF3l.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3ll_ok, hullF3lr_ok⟩
theorem hullF3rlll_ok : hullF3rlll.valid 9 gF3 = true := by decide +kernel
theorem hullF3rllr_ok : hullF3rllr.valid 9 gF3 = true := by decide +kernel
theorem hullF3rll_ok : hullF3rll.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rlll_ok, hullF3rllr_ok⟩
theorem hullF3rlrl_ok : hullF3rlrl.valid 9 gF3 = true := by decide +kernel
theorem hullF3rlrr_ok : hullF3rlrr.valid 9 gF3 = true := by decide +kernel
theorem hullF3rlr_ok : hullF3rlr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rlrl_ok, hullF3rlrr_ok⟩
theorem hullF3rl_ok : hullF3rl.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rll_ok, hullF3rlr_ok⟩
theorem hullF3rrll_ok : hullF3rrll.valid 9 gF3 = true := by decide +kernel
theorem hullF3rrlr_ok : hullF3rrlr.valid 9 gF3 = true := by decide +kernel
theorem hullF3rrl_ok : hullF3rrl.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rrll_ok, hullF3rrlr_ok⟩
theorem hullF3rrrl_ok : hullF3rrrl.valid 9 gF3 = true := by decide +kernel
theorem hullF3rrrr_ok : hullF3rrrr.valid 9 gF3 = true := by decide +kernel
theorem hullF3rrr_ok : hullF3rrr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rrrl_ok, hullF3rrrr_ok⟩
theorem hullF3rr_ok : hullF3rr.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rrl_ok, hullF3rrr_ok⟩
theorem hullF3r_ok : hullF3r.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3rl_ok, hullF3rr_ok⟩
theorem hullF3_ok : hullF3.valid 9 gF3 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF3l_ok, hullF3r_ok⟩
theorem cdfF3 : segment (cdf 9 gF3) startF3 1 1 = true := by decide +kernel


theorem monoFa : segment faceF (later faceF) 3000 1 = true := by decide +kernel
theorem monoFb : segment faceF (later faceF) 3000 3001 = true := by decide +kernel
theorem monoFc : segment faceF (later faceF) 2757 6001 = true := by decide +kernel
theorem rootF4 : sparseTest rate (2*8758) faceF faceF stepF
    (tilt (params 4)) 925 (params 4).R0 = true := by decide +kernel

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

def gF51 := grid Nat.mul rate 275 (ownerRow 5) (ownerRow 5)
def startF51 (_ : ℕ) := 18460703185858951894
def hullF51l : Hull :=
  (.fork 15 (.fork 6 (.ray 18462448268230583523 4616820880585 357806541349847)
    (.fork 9 (.ray 18465384366708362322 2626357832458 269384892066101)
    (.ray 18467391252793877509 1744281947413 189909120901155)))
    (.fork 23 (.ray 18467948546749125716 1596566523497 177898107616391)
    (.fork 31 (.ray 18468611827014356577 1477614213429 191054633745230)
    (.ray 18471888257912554441 1072144979634 106119266327981))))
def hullF51r : Hull :=
  (.fork 86 (.fork 43 (.ray 18473577644180589610 878591030129 118432377576335)
    (.fork 60 (.ray 18474678496070085237 777939767300 106351645643090)
    (.ray 18475192375169805571 744271071449 87726682699762)))
    (.fork 96 (.ray 18476058085702252786 704226878632 90736717335017)
    (.fork 119 (.ray 18481098865837261512 499801593605 69892862913536)
    (.ray 18483546158338029476 418734073562 61634734480270))))
def hullF51 := Hull.fork 35 hullF51l hullF51r
def outF51 := row (curve 8 1 startF51 hullF51) 147

def gF52 := grid Nat.mul rate 147 outF51 outF51
def startF52 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 39563034203064392413979171 + x*(0 + x*(145189325759222427143919478 + x*(32331505012024292952284657 + x*(27649267239586974358513638 + x*(2127571240556764545218781 + x*(213554365301683625923221 + x*(3038577414373054207566 + x*(53717743543817669254 + x*(127996793559947130)))))))))
  let v := 0 + x*(58390598245004575344387999 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(976630319267199))))))))))
  S + 22098613576985 + (a - v) / d
def hullF52l : Hull :=
  (.fork 136 (.fork 106 (.ray 18511614038020395130 7253996451486 85582434079687)
    (.ray 18513814606934959345 5944435067952 82974303798193))
    (.fork 183 (.ray 18515797663290265649 5035643326032 67545745525118)
    (.fork 231 (.ray 18517746853783459073 4361207520009 74702730777894)
    (.ray 18519893938907963402 3777100521448 73048197386304))))
def hullF52r : Hull :=
  (.fork 561 (.fork 381 (.ray 18521968278213009673 3344396425596 54725861588869)
    (.fork 467 (.ray 18524295852172955898 2961262849116 49140281336430)
    (.ray 18527026752389768395 2593178769390 48506075235009)))
    (.fork 621 (.ray 18531852434806265853 2055675599307 40971688490189)
    (.fork 777 (.ray 18534964649768944938 1741401662867 32244092309177)
    (.ray 18537429959903368400 1541906937279 32233924597939))))
def hullF52 := Hull.fork 300 hullF52l hullF52r
def outF52 := row (curve 4 80 startF52 hullF52) 836

def gF53 := grid Nat.mul rate 836 outF52 outF52
def startF53 (_ : ℕ) := 18561670643295578812
def hullF53ll : Hull :=
  (.fork 8 (.fork 4 (.ray 18566605956508805951 13188822609746 835851429223146)
    (.ray 18571594763561884975 8017503328307 916626241755087))
    (.fork 14 (.ray 18577610381352989220 5038292719775 940307755070088)
    (.ray 18585081721389021245 3131294640399 282275574170823)))
def hullF53lr : Hull :=
  (.fork 79 (.fork 46 (.ray 18594252797881350421 1761696525091 150530022416643)
    (.ray 18601090074466585750 1170021619888 202062286888714))
    (.fork 134 (.ray 18608207351948424364 821249688629 81583539747001)
    (.fork 217 (.ray 18616101780873113614 589337349856 89406307485832)
    (.ray 18623484988758260297 451933946570 66672336155841))))
def hullF53l := Hull.fork 26 hullF53ll hullF53lr
def hullF53rl : Hull :=
  (.fork 469 (.fork 361 (.ray 18627695372421694396 395758693208 47452931195111)
    (.ray 18633271573780889053 335254670863 54218211685521))
    (.fork 575 (.ray 18637835812099725390 296847943689 73440684915654)
    (.fork 720 (.ray 18644107315977299116 254262391335 37192927068972)
    (.ray 18648976245721594729 227638147753 38351512055577))))
def hullF53rr : Hull :=
  (.fork 1251 (.fork 1059 (.ray 18655652706478505006 197150023849 48736862341794)
    (.ray 18661266643343599895 176506112534 29583814953168))
    (.fork 1501 (.ray 18669868527470044407 149521664788 28307254631964)
    (.fork 1983 (.ray 18678101660285919271 128071414520 28486391787304)
    (.ray 18688649048725999593 107298307558 23544060421683))))
def hullF53r := Hull.fork 863 hullF53rl hullF53rr
def hullF53 := Hull.fork 294 hullF53l hullF53r
def outF53 := row (curve 8 1 startF53 hullF53) 2228

def gF54 := grid Nat.mul rate 2228 outF53 outF53
def startF54 (_ : ℕ) := 18759021949100223475
def hullF54llll : Hull :=
  (.ray 18770339735308319002 11830308800956 958134296006978)
def hullF54lllr : Hull :=
  (.fork 9 (.ray 18780864313668377958 6025177815776 1202018443453171)
    (.ray 18791866509345855035 3703451816472 807829748048818))
def hullF54lll := Hull.fork 4 hullF54llll hullF54lllr
def hullF54llrl : Hull :=
  (.ray 18802815959036079069 2405814128157 347468231214909)
def hullF54llrr : Hull :=
  (.fork 52 (.ray 18817631228184328724 1478764108785 172629910801416)
    (.ray 18827957712888456840 1084913381647 263205962311563))
def hullF54llr := Hull.fork 31 hullF54llrl hullF54llrr
def hullF54ll := Hull.fork 16 hullF54lll hullF54llr
def hullF54lrll : Hull :=
  (.ray 18845993013709861788 689355145224 181628260651045)
def hullF54lrlr : Hull :=
  (.fork 247 (.ray 18861182330622484402 500190544609 92518334975107)
    (.ray 18878968152307792571 358941956466 121875766801542))
def hullF54lrl := Hull.fork 156 hullF54lrll hullF54lrlr
def hullF54lrrl : Hull :=
  (.ray 18895606460604338025 275255004650 66739004830805)
def hullF54lrrr : Hull :=
  (.fork 761 (.ray 18912038947879249333 218201306954 75726824562020)
    (.ray 18928163660653937394 176842598559 62062951642010))
def hullF54lrr := Hull.fork 563 hullF54lrrl hullF54lrrr
def hullF54lr := Hull.fork 388 hullF54lrl hullF54lrr
def hullF54l := Hull.fork 89 hullF54ll hullF54lr
def hullF54rlll : Hull :=
  (.ray 18941386158254345884 151472910477 41626212029917)
def hullF54rllr : Hull :=
  (.fork 1464 (.ray 18950614682694681747 137120249441 44722813220673)
    (.ray 18964361881621595218 118755405077 57062796596252))
def hullF54rll := Hull.fork 1257 hullF54rlll hullF54rllr
def hullF54rlrl : Hull :=
  (.ray 18974642641196085779 107502857874 34043466157687)
def hullF54rlrr : Hull :=
  (.fork 2540 (.ray 18989387011483284261 94140285037 32689925340516)
    (.ray 18999743438979092077 86167966037 42963589650596))
def hullF54rlr := Hull.fork 2155 hullF54rlrl hullF54rlrr
def hullF54rl := Hull.fork 1781 hullF54rll hullF54rlr
def hullF54rrll : Hull :=
  (.ray 19018883552365623864 73806383257 25764952460887)
def hullF54rrlr : Hull :=
  (.fork 4284 (.ray 19030395636641449693 67556051304 29563101543033)
    (.ray 19047368037129544145 59816839723 31075121792458))
def hullF54rrl := Hull.fork 3599 hullF54rrll hullF54rrlr
def hullF54rrrl : Hull :=
  (.fork 5643 (.ray 19058385454814146209 55360181537 21265278471803)
    (.ray 19070294766182104562 51235567008 28152143154066))
def hullF54rrrr : Hull :=
  (.fork 8321 (.ray 19094908030526261595 44373464453 24033741702419)
    (.ray 19118411764810724584 38857856194 17620140686788))
def hullF54rrr := Hull.fork 7005 hullF54rrrl hullF54rrrr
def hullF54rr := Hull.fork 4825 hullF54rrl hullF54rrr
def hullF54r := Hull.fork 3022 hullF54rl hullF54rr
def hullF54 := Hull.fork 1017 hullF54l hullF54r
def outF54 := row (curve 9 1 startF54 hullF54) 8758

def faceF5 := curve 9 1 startF54 hullF54
def halfF5 := (double 9 8758 (double 8 2228 (double 4 836 (double 8 147 (shp (ownerShape 5))))))
theorem shapeF5 : tr 5 = .join 6 mF halfF5 halfF5 := by rfl

/-! F with 64 owners. -/

def gF61 := grid Nat.mul rate 225 (ownerRow 6) (ownerRow 6)
def startF61 (_ : ℕ) := 18460702675182734783
def hullF61ll : Hull :=
  (.fork 7 (.fork 5 (.ray 18462375484154435248 4668170758933 381917803785324)
    (.ray 18463666277878743438 3659865699434 308037002542092))
    (.fork 9 (.ray 18465957268696758395 2351347476819 194184928963345)
    (.ray 18466824714873715891 1948290756584 196859093618601)))
def hullF61lr : Hull :=
  (.fork 19 (.fork 14 (.ray 18467391217591758110 1744281947413 189943090497769)
    (.ray 18467770685691006789 1632279159221 198239885209047))
    (.fork 23 (.ray 18468107944393370093 1561635244529 190107618825373)
    (.ray 18468411972307761054 1510666076517 171484893672810)))
def hullF61l := Hull.fork 11 hullF61ll hullF61lr
def hullF61rl : Hull :=
  (.fork 33 (.fork 31 (.ray 18468988918148889141 1429387351640 163982084347242)
    (.ray 18470815875411266462 1197541576714 159273749249170))
    (.fork 36 (.ray 18472832005202995597 959878871603 111951846298532)
    (.ray 18473468623493034548 888363023387 132785364203800)))
def hullF61rr : Hull :=
  (.fork 55 (.fork 45 (.ray 18474067399311351329 831319988748 111265711049364)
    (.ray 18474678496070085237 777939767300 106351645642990))
    (.fork 78 (.ray 18475046433414657526 752549111677 91569079806301)
    (.ray 18475673838713811622 719979305865 107673579402385)))
def hullF61r := Hull.fork 40 hullF61rl hullF61rr
def hullF61 := Hull.fork 28 hullF61l hullF61r
def outF61 := row (curve 8 1 startF61 hullF61) 80

def gF62 := grid Nat.mul rate 80 outF61 outF61
def startF62 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 62034966009851690628055531 + x*(0 + x*(185357852305273532768677076 + x*(16988580112599568816685467 + x*(30680047361363884273631959 + x*(1751959053565994197248151 + x*(241309246412849013256409 + x*(1879564498112597298077 + x*(79425733313895732142 + x*(0 + x*(202880828605410))))))))))
  let v := 0 + x*(108595106733998651355022583 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(152954865365945414)))))))))
  S + 17941510896140 + (a - v) / d
def hullF62 : Hull :=
  (.fork 106 (.fork 93 (.ray 18511049342881866369 7634969772849 100146374618064)
    (.ray 18512103242332455502 6925217119108 82533283291653))
    (.fork 121 (.ray 18513164994537711170 6281443617149 89938248050703)
    (.fork 139 (.ray 18514272808218648258 5697515794350 97811595776470)
    (.ray 18515471077310096181 5167870350415 68509745527383))))
def outF62 := row (curve 4 80 startF62 hullF62) 147

def gF63 := grid Nat.mul rate 147 outF62 outF62
def startF63 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 54395947691188846128335803 + x*(0 + x*(268106224528655901668870563 + x*(116723950481956703135210972 + x*(49077741799225406464082646 + x*(5606464323105256438775215 + x*(366749996937206152873836 + x*(6997740972130087600527 + x*(77366001984644136690 + x*(52828070879034921 + x*(477420044593519))))))))))
  let v := 0 + x*(39095866180513333472086621)
  S + 12866088480563 + (a - v) / d
def hullF63l : Hull :=
  (.fork 154 (.fork 101 (.ray 18568670041573910855 8956331948418 113953432729906)
    (.fork 126 (.ray 18570870113885067953 7587078113601 101952053150470)
    (.ray 18573181600878568817 6427157304285 106506220341371)))
    (.fork 188 (.ray 18575620006248350304 5444566458328 77083832977722)
    (.fork 228 (.ray 18578265168971148093 4561461029824 82315255667895)
    (.ray 18580973841337866945 3821594774506 62588422271030))))
def hullF63r : Hull :=
  (.fork 519 (.fork 392 (.ray 18583680581233074713 3201734384015 59992815706256)
    (.fork 419 (.ray 18586350590951625418 2772918407556 78056879820163)
    (.ray 18591182318479209063 2057012656629 38041364662247)))
    (.fork 642 (.ray 18593787287979559703 1742534309402 31284513145591)
    (.fork 775 (.ray 18596353434080360597 1492551826320 31194754089684)
    (.ray 18598463466849394089 1321565302437 26637163635051))))
def hullF63 := Hull.fork 273 hullF63l hullF63r
def outF63 := row (curve 4 80 startF63 hullF63) 836

def gF64 := grid Nat.mul rate 836 outF63 outF63
def startF64 (_ : ℕ) := 18679305349009544077
def hullF64ll : Hull :=
  (.fork 8 (.fork 4 (.ray 18685597801621088218 13357230408040 805846058524107)
    (.ray 18691048625988134457 7683002903972 858400882384097))
    (.fork 15 (.ray 18696733453604466541 4881788419447 857570624507132)
    (.fork 28 (.ray 18703176334421673412 3278275517191 332526609742652)
    (.ray 18712741399443930619 1949266214091 166994962694595))))
def hullF64lr : Hull :=
  (.fork 116 (.fork 74 (.ray 18719533577414413734 1368209137478 170459502131836)
    (.ray 18727229508798555156 960359457495 168200893809070))
    (.fork 175 (.ray 18735104309120974526 696829092222 86035934909475)
    (.fork 236 (.ray 18743123433846415329 516923346285 72775701998574)
    (.ray 18747586613028878010 442765964722 73066130244906))))
def hullF64l := Hull.fork 46 hullF64ll hullF64lr
def hullF64rl : Hull :=
  (.fork 495 (.fork 381 (.ray 18753342243143959638 366869144141 46525960557925)
    (.ray 18757770193200569219 321267420086 57013418712019))
    (.fork 608 (.ray 18762408614594939393 284463070361 52149870464245)
    (.fork 703 (.ray 18769139912886927227 240974044698 53441789876675)
    (.ray 18776973894962365775 197471086641 33705166438615))))
def hullF64rr : Hull :=
  (.fork 1342 (.fork 1070 (.ray 18781648752408296369 176793556301 42425933712090)
    (.ray 18788608499829627216 151430903779 25077576489701))
    (.fork 1634 (.ray 18794043906004975570 135574318591 31388046505402)
    (.fork 2161 (.ray 18801641411288884952 117416524460 22239760826145)
    (.ray 18812705950402981134 97289546326 23909428656059))))
def hullF64r := Hull.fork 894 hullF64rl hullF64rr
def hullF64 := Hull.fork 297 hullF64l hullF64r
def outF64 := row (curve 8 1 startF64 hullF64) 2228

def gF65 := grid Nat.mul rate 2228 outF64 outF64
def startF65 (_ : ℕ) := 19000543304531583439
def hullF65llll : Hull :=
  (.ray 19012574176913669493 13194233207402 1091706157048576)
def hullF65lllr : Hull :=
  (.fork 9 (.ray 19023980239713667908 6946548441258 1318500560344033)
    (.ray 19037324195366697536 3995615125022 1100039214595851))
def hullF65lll := Hull.fork 4 hullF65llll hullF65lllr
def hullF65llrl : Hull :=
  (.ray 19049371703960599599 2624476746298 666786314961126)
def hullF65llrr : Hull :=
  (.fork 53 (.ray 19063712653856460602 1649251835968 217236174216414)
    (.ray 19079319267395828150 1071377073198 172400889676254))
def hullF65llr := Hull.fork 28 hullF65llrl hullF65llrr
def hullF65ll := Hull.fork 17 hullF65lll hullF65llr
def hullF65lrll : Hull :=
  (.ray 19091394109165363034 786028898455 200479590497969)
def hullF65lrlr : Hull :=
  (.fork 190 (.ray 19104672685672376777 583093749961 178711213753765)
    (.ray 19119799318970957804 427793864031 101083795387580))
def hullF65lrl := Hull.fork 128 hullF65lrll hullF65lrlr
def hullF65lrrl : Hull :=
  (.ray 19136027602932189870 320876663077 115954143138007)
def hullF65lrrr : Hull :=
  (.fork 692 (.ray 19154420848315278879 243357885119 58294695571353)
    (.ray 19175214205293679037 184566430235 81906664142272))
def hullF65lrr := Hull.fork 462 hullF65lrrl hullF65lrrr
def hullF65lr := Hull.fork 297 hullF65lrl hullF65lrr
def hullF65l := Hull.fork 83 hullF65ll hullF65lr
def hullF65rlll : Hull :=
  (.ray 19188590692749649606 156349712294 51682841243643)
def hullF65rllr : Hull :=
  (.fork 1334 (.ray 19198439776659107669 138438311601 38714001608981)
    (.ray 19207389980825811798 125320730679 47290400443141))
def hullF65rll := Hull.fork 1073 hullF65rlll hullF65rllr
def hullF65rlrl : Hull :=
  (.ray 19219935222492424739 109743401623 43292588089177)
def hullF65rlrr : Hull :=
  (.fork 2267 (.ray 19230189268176764902 99344777608 31005035594643)
    (.ray 19245626615830184372 86039292922 34491296390454))
def hullF65rlr := Hull.fork 1924 hullF65rlrl hullF65rlrr
def hullF65rl := Hull.fork 1573 hullF65rll hullF65rlr
def hullF65rrll : Hull :=
  (.ray 19255783807461197205 78753010652 31308637542278)
def hullF65rrlr : Hull :=
  (.fork 3659 (.ray 19266862885529856004 72083770985 32648050998681)
    (.ray 19279660471324882532 65253546836 29425033534058))
def hullF65rrl := Hull.fork 3245 hullF65rrll hullF65rrlr
def hullF65rrrl : Hull :=
  (.fork 5062 (.ray 19290397203206074511 60391826374 24583548762017)
    (.ray 19306786875971912070 54068096438 24026673086094))
def hullF65rrrr : Hull :=
  (.fork 7024 (.ray 19318490827108786864 50039748807 28001458801945)
    (.ray 19340865276297137249 43819823110 21409017561731))
def hullF65rrr := Hull.fork 5677 hullF65rrrl hullF65rrrr
def hullF65rr := Hull.fork 4312 hullF65rrl hullF65rrr
def hullF65r := Hull.fork 2722 hullF65rl hullF65rr
def hullF65 := Hull.fork 924 hullF65l hullF65r
def outF65 := row (curve 9 1 startF65 hullF65) 8758

def faceF6 := curve 9 1 startF65 hullF65
def halfF6 := (double 9 8758 (double 8 2228 (double 4 836 (double 4 147 (double 8 80 (shp (ownerShape 6)))))))
theorem shapeF6 : tr 6 = .join 6 mF halfF6 halfF6 := by rfl
theorem hullF51l_ok : hullF51l.valid 8 gF51 = true := by decide +kernel
theorem hullF51r_ok : hullF51r.valid 8 gF51 = true := by decide +kernel
theorem hullF51_ok : hullF51.valid 8 gF51 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF51l_ok, hullF51r_ok⟩
theorem cdfF51 : segment (cdf 8 gF51) startF51 1 1 = true := by decide +kernel
theorem hullF52l_ok : hullF52l.valid 4 gF52 = true := by decide +kernel
theorem hullF52r_ok : hullF52r.valid 4 gF52 = true := by decide +kernel
theorem hullF52_ok : hullF52.valid 4 gF52 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF52l_ok, hullF52r_ok⟩
theorem cdfF52a : segment (cdf 4 gF52) startF52 40 1 = true := by decide +kernel
theorem cdfF52b : segment (cdf 4 gF52) startF52 40 41 = true := by decide +kernel
theorem hullF53ll_ok : hullF53ll.valid 8 gF53 = true := by decide +kernel
theorem hullF53lr_ok : hullF53lr.valid 8 gF53 = true := by decide +kernel
theorem hullF53l_ok : hullF53l.valid 8 gF53 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF53ll_ok, hullF53lr_ok⟩
theorem hullF53rl_ok : hullF53rl.valid 8 gF53 = true := by decide +kernel
theorem hullF53rr_ok : hullF53rr.valid 8 gF53 = true := by decide +kernel
theorem hullF53r_ok : hullF53r.valid 8 gF53 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF53rl_ok, hullF53rr_ok⟩
theorem hullF53_ok : hullF53.valid 8 gF53 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF53l_ok, hullF53r_ok⟩
theorem cdfF53 : segment (cdf 8 gF53) startF53 1 1 = true := by decide +kernel
theorem hullF54llll_ok : hullF54llll.valid 9 gF54 = true := by decide +kernel
theorem hullF54lllr_ok : hullF54lllr.valid 9 gF54 = true := by decide +kernel
theorem hullF54lll_ok : hullF54lll.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54llll_ok, hullF54lllr_ok⟩
theorem hullF54llrl_ok : hullF54llrl.valid 9 gF54 = true := by decide +kernel
theorem hullF54llrr_ok : hullF54llrr.valid 9 gF54 = true := by decide +kernel
theorem hullF54llr_ok : hullF54llr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54llrl_ok, hullF54llrr_ok⟩
theorem hullF54ll_ok : hullF54ll.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54lll_ok, hullF54llr_ok⟩
theorem hullF54lrll_ok : hullF54lrll.valid 9 gF54 = true := by decide +kernel
theorem hullF54lrlr_ok : hullF54lrlr.valid 9 gF54 = true := by decide +kernel
theorem hullF54lrl_ok : hullF54lrl.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54lrll_ok, hullF54lrlr_ok⟩
theorem hullF54lrrl_ok : hullF54lrrl.valid 9 gF54 = true := by decide +kernel
theorem hullF54lrrr_ok : hullF54lrrr.valid 9 gF54 = true := by decide +kernel
theorem hullF54lrr_ok : hullF54lrr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54lrrl_ok, hullF54lrrr_ok⟩
theorem hullF54lr_ok : hullF54lr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54lrl_ok, hullF54lrr_ok⟩
theorem hullF54l_ok : hullF54l.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54ll_ok, hullF54lr_ok⟩
theorem hullF54rlll_ok : hullF54rlll.valid 9 gF54 = true := by decide +kernel
theorem hullF54rllr_ok : hullF54rllr.valid 9 gF54 = true := by decide +kernel
theorem hullF54rll_ok : hullF54rll.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rlll_ok, hullF54rllr_ok⟩
theorem hullF54rlrl_ok : hullF54rlrl.valid 9 gF54 = true := by decide +kernel
theorem hullF54rlrr_ok : hullF54rlrr.valid 9 gF54 = true := by decide +kernel
theorem hullF54rlr_ok : hullF54rlr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rlrl_ok, hullF54rlrr_ok⟩
theorem hullF54rl_ok : hullF54rl.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rll_ok, hullF54rlr_ok⟩
theorem hullF54rrll_ok : hullF54rrll.valid 9 gF54 = true := by decide +kernel
theorem hullF54rrlr_ok : hullF54rrlr.valid 9 gF54 = true := by decide +kernel
theorem hullF54rrl_ok : hullF54rrl.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rrll_ok, hullF54rrlr_ok⟩
theorem hullF54rrrl_ok : hullF54rrrl.valid 9 gF54 = true := by decide +kernel
theorem hullF54rrrr_ok : hullF54rrrr.valid 9 gF54 = true := by decide +kernel
theorem hullF54rrr_ok : hullF54rrr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rrrl_ok, hullF54rrrr_ok⟩
theorem hullF54rr_ok : hullF54rr.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rrl_ok, hullF54rrr_ok⟩
theorem hullF54r_ok : hullF54r.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54rl_ok, hullF54rr_ok⟩
theorem hullF54_ok : hullF54.valid 9 gF54 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF54l_ok, hullF54r_ok⟩
theorem cdfF54 : segment (cdf 9 gF54) startF54 1 1 = true := by decide +kernel

theorem monoF5a : segment faceF5 (later faceF5) 3000 1 = true := by decide +kernel
theorem monoF5b : segment faceF5 (later faceF5) 3000 3001 = true := by decide +kernel
theorem monoF5c : segment faceF5 (later faceF5) 2757 6001 = true := by decide +kernel
theorem rootF5 : sparseTest rate (2*8758) faceF5 faceF5 rootStep (tilt (params 5)) 1146 (params 5).R0 = true := by decide +kernel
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
theorem hullF62_ok : hullF62.valid 4 gF62 = true := by decide +kernel
theorem cdfF62a : segment (cdf 4 gF62) startF62 40 1 = true := by decide +kernel
theorem cdfF62b : segment (cdf 4 gF62) startF62 40 41 = true := by decide +kernel
theorem hullF63l_ok : hullF63l.valid 4 gF63 = true := by decide +kernel
theorem hullF63r_ok : hullF63r.valid 4 gF63 = true := by decide +kernel
theorem hullF63_ok : hullF63.valid 4 gF63 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF63l_ok, hullF63r_ok⟩
theorem cdfF63a : segment (cdf 4 gF63) startF63 40 1 = true := by decide +kernel
theorem cdfF63b : segment (cdf 4 gF63) startF63 40 41 = true := by decide +kernel
theorem hullF64ll_ok : hullF64ll.valid 8 gF64 = true := by decide +kernel
theorem hullF64lr_ok : hullF64lr.valid 8 gF64 = true := by decide +kernel
theorem hullF64l_ok : hullF64l.valid 8 gF64 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF64ll_ok, hullF64lr_ok⟩
theorem hullF64rl_ok : hullF64rl.valid 8 gF64 = true := by decide +kernel
theorem hullF64rr_ok : hullF64rr.valid 8 gF64 = true := by decide +kernel
theorem hullF64r_ok : hullF64r.valid 8 gF64 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF64rl_ok, hullF64rr_ok⟩
theorem hullF64_ok : hullF64.valid 8 gF64 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF64l_ok, hullF64r_ok⟩
theorem cdfF64 : segment (cdf 8 gF64) startF64 1 1 = true := by decide +kernel
theorem hullF65llll_ok : hullF65llll.valid 9 gF65 = true := by decide +kernel
theorem hullF65lllr_ok : hullF65lllr.valid 9 gF65 = true := by decide +kernel
theorem hullF65lll_ok : hullF65lll.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65llll_ok, hullF65lllr_ok⟩
theorem hullF65llrl_ok : hullF65llrl.valid 9 gF65 = true := by decide +kernel
theorem hullF65llrr_ok : hullF65llrr.valid 9 gF65 = true := by decide +kernel
theorem hullF65llr_ok : hullF65llr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65llrl_ok, hullF65llrr_ok⟩
theorem hullF65ll_ok : hullF65ll.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65lll_ok, hullF65llr_ok⟩
theorem hullF65lrll_ok : hullF65lrll.valid 9 gF65 = true := by decide +kernel
theorem hullF65lrlr_ok : hullF65lrlr.valid 9 gF65 = true := by decide +kernel
theorem hullF65lrl_ok : hullF65lrl.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65lrll_ok, hullF65lrlr_ok⟩
theorem hullF65lrrl_ok : hullF65lrrl.valid 9 gF65 = true := by decide +kernel
theorem hullF65lrrr_ok : hullF65lrrr.valid 9 gF65 = true := by decide +kernel
theorem hullF65lrr_ok : hullF65lrr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65lrrl_ok, hullF65lrrr_ok⟩
theorem hullF65lr_ok : hullF65lr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65lrl_ok, hullF65lrr_ok⟩
theorem hullF65l_ok : hullF65l.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65ll_ok, hullF65lr_ok⟩
theorem hullF65rlll_ok : hullF65rlll.valid 9 gF65 = true := by decide +kernel
theorem hullF65rllr_ok : hullF65rllr.valid 9 gF65 = true := by decide +kernel
theorem hullF65rll_ok : hullF65rll.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rlll_ok, hullF65rllr_ok⟩
theorem hullF65rlrl_ok : hullF65rlrl.valid 9 gF65 = true := by decide +kernel
theorem hullF65rlrr_ok : hullF65rlrr.valid 9 gF65 = true := by decide +kernel
theorem hullF65rlr_ok : hullF65rlr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rlrl_ok, hullF65rlrr_ok⟩
theorem hullF65rl_ok : hullF65rl.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rll_ok, hullF65rlr_ok⟩
theorem hullF65rrll_ok : hullF65rrll.valid 9 gF65 = true := by decide +kernel
theorem hullF65rrlr_ok : hullF65rrlr.valid 9 gF65 = true := by decide +kernel
theorem hullF65rrl_ok : hullF65rrl.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rrll_ok, hullF65rrlr_ok⟩
theorem hullF65rrrl_ok : hullF65rrrl.valid 9 gF65 = true := by decide +kernel
theorem hullF65rrrr_ok : hullF65rrrr.valid 9 gF65 = true := by decide +kernel
theorem hullF65rrr_ok : hullF65rrr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rrrl_ok, hullF65rrrr_ok⟩
theorem hullF65rr_ok : hullF65rr.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rrl_ok, hullF65rrr_ok⟩
theorem hullF65r_ok : hullF65r.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65rl_ok, hullF65rr_ok⟩
theorem hullF65_ok : hullF65.valid 9 gF65 = true :=
  Bool.and_eq_true_iff.mpr ⟨hullF65l_ok, hullF65r_ok⟩
theorem cdfF65 : segment (cdf 9 gF65) startF65 1 1 = true := by decide +kernel

theorem monoF6a : segment faceF6 (later faceF6) 3000 1 = true := by decide +kernel
theorem monoF6b : segment faceF6 (later faceF6) 3000 3001 = true := by decide +kernel
theorem monoF6c : segment faceF6 (later faceF6) 2757 6001 = true := by decide +kernel
theorem rootF6 : sparseTest rate (2*8758) faceF6 faceF6 rootStep (tilt (params 6)) 1146 (params 6).R0 = true := by decide +kernel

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
