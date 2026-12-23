-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkJProj
import ShrincsGolfCandidate.Match.RedPkFMenu
import ShrincsGolfCandidate.Match.J7Sec
import ShrincsGolfCandidate.S2795.CenThin
import ShrincsGolfCandidate.S2795.HalfHit
set_option debug.skipKernelTC true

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
  exact PkJ.det_law w pm raw Q adv H (b.hk w)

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

theorem inj (j : OwnerSlot) (d i : ℕ) (hd : d < 3) (hi : i < 4) :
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

theorem appended (s : DetSt) (m : Message) (r : MRVal) (g : S2769.PairedVerify.Item) :
    g ∈ (s.addSig (m,r,g)).sd := by
  exact List.mem_map.mpr ⟨(m,r,g),(J8.Shared.addSig_mem _ _ _).mpr (.inl rfl),rfl⟩

theorem add_same {s t : DetSt} (h : s.sigs = t.sigs) (o : Signed) :
    (s.addSig o).sigs = (t.addSig o).sigs := by
  unfold DetSt.addSig
  rw [h]; split <;> simp [h]

theorem Signing.last (h : Signing x y a c) {s t : DetSt} (he : s.sigs = t.sigs)
    (m : Message) (o : Option (MRVal × S2769.PairedVerify.Item))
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

def HiddenRoot (j : OwnerSlot) (u : Direction × Direction) (ch : Check) :=
  Branch j ch.1 0 u.1 ∧ Branch j ch.1 1 u.2

def HiddenHalf (j : OwnerSlot) (k : Fin 2 × Direction) (ch : Check) :=
  Private j ch.1 (2*k.1.val) k.2.1 ∧ Private j ch.1 (2*k.1.val+1) k.2.2

def HiddenQuarter (j : OwnerSlot) (k : Fin 4) (ch : Check) :=
  Private j ch.1 k.val false ∧ Private j ch.1 k.val true

variable {A : Type}

/-- Obligations on the change of variables, independent of the coins and
control flow of the adversary. -/
structure Physical (φ : Pool A → Inputs) : Prop where
  load : ∀ w p o, ∃ h, PkF.Menu.Reproduces (φ w).w p h ∧
    Stock h (φ w).w.vals p o.val (w.2 (slot p o))
  root : ∀ j u, Consistent (atSlot j (asRoot u)) (half u.1) (half u.2)
    (address j 0 0) (HiddenRoot j u) φ
  lower : ∀ j k, Consistent (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2)
    (address j 1 k.1.val) (HiddenHalf j k) φ
  bottom : ∀ j k, Consistent (atSlot j (asQuarterSite k)) eighth eighth
    (address j 2 k.val) (HiddenQuarter j k) φ

theorem matches_trace (adv : Adversary Sizes69) (Q : ℕ)
    {φ : Pool A → Inputs} (hp : Physical φ) : Matches (trace adv Q φ) Q where
  paid := paid adv Q φ
  loads := hp.load
  upper j u := determines _ _ _ _ _ _ adv Q (inj j 0 0 (by decide) (by decide)) (hp.root j u)
  lower j k := determines _ _ _ _ _ _ adv Q (inj j 1 k.1.val (by decide)
    (k.1.isLt.trans (by decide))) (hp.lower j k)
  bottom j k := determines _ _ _ _ _ _ adv Q (inj j 2 k.val (by decide) k.isLt) (hp.bottom j k)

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

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal

/-! Each disclosed Newton point requires a signature at its position.
Count distinct points before passing to the signed digest tape. The
125th factorial moment bounds the load of that tape at any position. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97
open S2795.Budgets (extend tableDraw)
open S2769 S2769.Scheme
open S2795.Security (ofQ ofQ_nat ofQ_mul ofQ_mono)
open S2795.Cen (at1 Law mC)
open CodeW.Paired (Selection)
open PkJ (DigestLaw digestEquiv)
open J8.Extra (first disclosure)
open scoped ENNReal

set_option maxRecDepth 4096
namespace Disclosure

def crowded (sd : List S2769.PairedVerify.Item) := ∃ p, 125 ≤ (PkE.guardPoints sd p).card

theorem mono (a b : List S2769.PairedVerify.Item) (h : ∀ g ∈ a, g ∈ b) : crowded a → crowded b := by
  rintro ⟨p,hp⟩
  refine ⟨p,hp.trans (Finset.card_le_card ?_)⟩
  intro i hi
  simp only [PkE.guardPoints,PkE.reveals,List.mem_toFinset,List.mem_map,List.mem_filter] at hi ⊢
  obtain ⟨g,⟨hg,hr⟩,e⟩ := hi
  exact ⟨g,⟨h g hg,hr⟩,e⟩

abbrev chs (p : HTPos) (t : List S2769.PairedVerify.Item) := at1 S2769.PairedVerify.Item.pos S2769.PairedVerify.Item.c p t

noncomputable def tape (P : J4.Params) := sampleList P.dist Match2769.LD


theorem load (sd : List S2769.PairedVerify.Item) (p : PosN) (q : HTPos) (hp : q.nat = p.val) :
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

theorem position_of_crowded (sd : List S2769.PairedVerify.Item) (h : crowded sd) :
    ∃ q : HTPos, 125 ≤ (chs q sd).length := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨g,_,hg,_⟩ := PkE.point_signed (Finset.card_pos.mp (by omega : 0 < (PkE.guardPoints sd p).card))
  exact ⟨g.pos,(le_trans hp (le_trans (PkE.points_le sd p) (load sd p g.pos hg)))⟩

def rate : ℚ := 36 / (Match2769.Zw : ℚ)
def perPosition : ℚ := ((Match2769.LD : ℚ)^125 / (Nat.factorial 125 : ℚ)) * rate^125

/-- Probability of position `p`. -/
noncomputable def rr (S : Finset HTPos) (p : HTPos) : ℝ≥0∞ := if p ∈ S then ENNReal.ofReal ((p.slot : ℝ) / (wgt S : Nat)) else 0

theorem rr_sum {S : Finset HTPos} (h : 0 < wgt S) : ∑ p, rr S p = 1 := by
  have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
  unfold rr
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity, ← Finset.sum_div, ← Nat.cast_sum]
  change ENNReal.ofReal ((wgt S : ℝ) / (wgt S : ℝ)) = 1
  rw [div_self hW.ne', ENNReal.ofReal_one]

/-- **A key in the form of `CenThin`.** -/
theorem law {S : Finset HTPos} {P : J4.Params} (hP : DigestLaw S P) (h : 0 < wgt S) :
    Law S2769.PairedVerify.Item.pos S2769.PairedVerify.Item.c (rr S) P.dist (sampleList P.dist) where
  one := rr_sum h
  zero g := by simp only [sampleList, expectedValue_pure]
  succ n g := by simp only [sampleList, expectedValue_bind, expectedValue_pure]
  draw F := by
    rw [expectedValue_def, ← digestEquiv.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold mC
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP.dist h]
    change (if p ∈ S then (p.slot : ℝ≥0∞) / ((wgt S * Fintype.card Selection : Nat) : ℝ≥0∞) else 0) * F p c = _
    unfold rr
    split_ifs
    · have hW : (0 : ℝ) < (wgt S : Nat) := by exact_mod_cast h
      rw [ENNReal.ofReal_div_of_pos hW, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    · rw [zero_mul, zero_mul]

theorem single {S : Finset HTPos} {P : J4.Params} (hP : DigestLaw S P)
    (hS : Match2769.Zw ≤ wgt S) (p : HTPos) :
    Pr[fun t => 125 ≤ (chs p t).length | tape P] ≤ ofQ perPosition := by
  have hpos : 0 < Match2769.Zw := by decide
  have hr : rr S p ≤ ofQ rate := by
    unfold rr
    split
    · have hslot : p.slot ≤ 36 := by unfold HTPos.slot lw; split_ifs <;> decide
      unfold ofQ rate
      rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
      apply ENNReal.ofReal_le_ofReal
      exact div_le_div₀ (by norm_num) (by exact_mod_cast hslot)
        (by exact_mod_cast hpos) (by exact_mod_cast hS)
    · exact bot_le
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
  refine (probEvent_mono ?_).trans (S2795.Half.un σ Finset.univ E k b
    (by rw [Finset.card_univ]; exact hk) fun i _ => h i)
  rintro t _ ⟨i,hi⟩
  exact ⟨i,Finset.mem_univ i,hi⟩

/-- Count distinct starts globally on the actual 91-bit digest distribution. -/
theorem on_tape {S : Finset HTPos} {P : J4.Params} (hP : DigestLaw S P)
    (hS : Match2769.Zw ≤ wgt S) : Pr[crowded | tape P] ≤ ofQ disclosure := by
  have hc : Fintype.card HTPos ≤ 107139301376 := by
    rw [Fintype.card_congr htPosEquiv]
    simp only [Fintype.card_prod,Fintype.card_fin]
    decide
  have e : disclosure = (↑(107139301376 : Nat) : ℚ) * perPosition := by decide +kernel
  rw [e,ofQ_mul (by positivity),ofQ_nat]
  exact (probEvent_mono fun t _ => position_of_crowded t).trans
    (union_all _ _ _ _ hc fun p => single hP hS p)

theorem planted_on_tape (w : Plant) (raw : CtrTab)
    (hs : Match2769.Zw ≤ wgt (PkJ.rowAlive (PkJ.failsOf (wordsOf w.vals w.sr raw)))) :
    Pr[crowded | tape (PkJ.decPrm (PkJ.dK w raw))] ≤ ofQ disclosure :=
  on_tape (PkJ.planted_key w raw) hs

end Disclosure
end ShrincsGolfCandidate.S2769.Red
