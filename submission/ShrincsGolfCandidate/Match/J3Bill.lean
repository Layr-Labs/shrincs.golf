import ShrincsGolfCandidate.Match.J3Obstruction
import ShrincsGolfCandidate.Match.J3Hazard

/-! The projected player is valid for any disclosure rule. Its calls
are fresh even off the support of the signing experiment. -/
namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Eager S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open S2795.Security.Proj (Tape coinOf)
open J8.Shared (Opening checkMemo checkMemo_none checkMemo_some signDone_checks gameWith)
open scoped ENNReal

variable (ans : Opening)

section
variable (w : Plant) (raw : CtrTab)

noncomputable def callT (H : Hash) (st : DetSt) (q : Query) : BitVec 256 × DetSt :=
  match ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
  | some a => (a, st)
  | none => (H q, st.record (wordsOf w.vals w.sr raw) q (H q))

/-- **The forger in the digest game.** -/
noncomputable def player (g : Hash) (fib : FibTab) (tp : Tape) {α : Type} : OracleComp FSpec α → ℕ → DetSt → Adv Salt Message GoodDigest :=
  OracleComp.construct (fun _ _ _ => .done) fun q _ next i st =>
    match q, next with
    | .inl (.inl n), next => next (coinOf tp i n) (i + 1) st
    | .inl (.inr q), next => match hMsgFrameM q with
      | some (r, m) => .hq (ofR r) m fun o => next (fib ((r, m), o)) i (st.record (wordsOf w.vals w.sr raw) q (fib ((r, m), o)))
      | none => .other (next (callT ans w raw g st q).1 i (callT ans w raw g st q).2)
    | .inr m, next => .sign m fun o => next (signDone w raw st m (o.map fun y => (toR y.1, y.2))).1 i (signDone w raw st m (o.map fun y => (toR y.1, y.2))).2

end

theorem record_hMsg (W : CWords) (st : DetSt) {q : Query} {r : MRVal} {m : Message} (h : hMsgFrameM q = some (r, m)) (y : BitVec 256) :
    st.record W q y = { st with msgs := (r, m, y) :: st.msgs } := by unfold DetSt.record; rw [h]

section
variable (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

def Agrees (g : Hash) (st : DetSt) : Prop := ∀ ch ∈ st.checks, g ch.2.2.1 = ch.2.2.2

theorem agrees_record (g : Hash) (st : DetSt) (h : Agrees g st) (W : CWords) (q : Query) :
    Agrees g (st.record W q (g q)) := by
  classical
  unfold DetSt.record
  split
  · exact h
  · split
    · exact h
    · intro ch hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rfl
      · exact h _ hc

theorem player_eq (g : Hash) {α : Type} (p : OracleComp FSpec α) :
    ∀ i st, Agrees g st → player ans w raw g fib tp p i st =
      toAdv g (playerY ans w raw fib tp flag price p i st) := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind q k ih =>
    intro i st agree
    rcases q with (n | q) | m
    · exact ih _ (i+1) st agree
    · change (match hMsgFrameM q with
          | some (r,m) => .hq (ofR r) m fun o => player ans w raw g fib tp (k (fib ((r,m),o))) i
              (st.record (wordsOf w.vals w.sr raw) q (fib ((r,m),o)))
          | none => .other (player ans w raw g fib tp (k (callT ans w raw g st q).1) i (callT ans w raw g st q).2)) =
        toAdv g (hashY ans w raw fib flag price st q (fun y => playerY ans w raw fib tp flag price (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a =>
        obtain ⟨r,m⟩ := a
        simp only [toAdv]; congr 1; funext o
        apply ih
        rw [record_hMsg _ st hd]; exact agree
      | none =>
        dsimp only
        unfold callT
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => exact congrArg _ (ih a i st agree)
        | none =>
          cases hm : checkMemo st q with
          | none => exact congrArg _ (ih (g q) i _ (agrees_record g st agree _ q))
          | some y =>
            obtain ⟨ch,hc,hq,hy⟩ := checkMemo_some hm
            have eq : g q = y := hq ▸ hy ▸ agree ch hc
            have old : st.record (wordsOf w.vals w.sr raw) q (g q) = st := by
              unfold DetSt.record; rw [hd]; exact if_pos ⟨ch,hc,hq⟩
            dsimp only; rw [old,eq]; exact congrArg _ (ih y i st agree)
    · apply congrArg (Bgs4.Ext2899.R97.Adv.sign m)
      funext o
      apply ih
      intro ch hc
      apply agree
      rwa [signDone_checks w raw st m _] at hc

theorem player_eq_empty (g : Hash) {α : Type} (p : OracleComp FSpec α) :
    player ans w raw g fib tp p 0 ⟨[], [], []⟩ =
      toAdv g (playerY ans w raw fib tp flag price p 0 ⟨[], [], []⟩) :=
  player_eq ans w raw fib tp flag price g p 0 _ (fun _ hc => nomatch hc)

end

/-- All direct hash queries in the forger and verifier, including all answer branches. -/
noncomputable def points {α : Type} : OracleComp FSpec α → Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) fun q _ tails =>
    match q, tails with
    | .inl (.inr q), tails => insert q (Finset.univ.biUnion tails)
    | .inl (.inl _), tails => Finset.univ.biUnion tails
    | .inr _, tails => Finset.univ.biUnion tails

def Recorded (S : Finset Query) (st : DetSt) : Prop :=
  ∀ x ∈ S, ∃ ch ∈ st.checks, ch.2.2.1 = x

variable (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape)
variable (flag : DetSt → Query → BitVec 256 → Bool) (price : DetSt → Query → ℝ≥0∞)

set_option maxRecDepth 8192 in
theorem playerY_valid {α : Type} (p : OracleComp FSpec α) :
    ∀ i st S domain, Recorded S st → points p ⊆ domain →
      Fresh S (playerY ans w raw fib tp flag price p i st) ∧
        Inside domain (playerY ans w raw fib tp flag price p i st) := by
  classical
  induction p using OracleComp.inductionOn with
  | pure a => intros; exact ⟨trivial,trivial⟩
  | query_bind q k ih =>
    intro i st S domain hS hD
    rcases q with (n | q) | m
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      exact ih _ (i+1) st S domain hS ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
    · change insert q (Finset.univ.biUnion (fun x => points (k x))) ⊆ domain at hD
      obtain ⟨hq, hrest⟩ := Finset.insert_subset_iff.mp hD
      have sub (x) : points (k x) ⊆ domain :=
        (Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ x)).trans hrest
      change Fresh S (hashY ans w raw fib flag price st q (fun y => playerY ans w raw fib tp flag price (k y) i)) ∧ Inside domain (hashY ans w raw fib flag price st q (fun y => playerY ans w raw fib tp flag price (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a =>
        obtain ⟨r,m⟩ := a
        have good (o : Option GoodDigest) := ih (fib ((r,m),o)) i
          (st.record (wordsOf w.vals w.sr raw) q (fib ((r,m),o))) S domain (by rw [record_hMsg _ st hd]; exact hS) (sub _)
        exact ⟨fun o => (good o).1,fun o => (good o).2⟩
      | none =>
        cases ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => exact ih a i st S domain hS (sub _)
        | none =>
          cases hm : checkMemo st q with
          | some y => exact ih y i st S domain hS (sub _)
          | none =>
            have hn := checkMemo_none hm
            have recorded (y) : Recorded (insert q S) (st.record (wordsOf w.vals w.sr raw) q y) := by
              intro x hx
              unfold DetSt.record
              rw [hd]; simp only [if_neg hn]
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact ⟨_,List.mem_cons_self ..,rfl⟩
              · obtain ⟨ch,hc,e⟩ := hS x hx
                exact ⟨ch,List.mem_cons_of_mem _ hc,e⟩
            have good (y) := ih y i _ _ domain (recorded y) (sub _)
            exact ⟨⟨fun h => hn (hS q h),fun y => (good y).1⟩,
              hq,fun y => (good y).2⟩
    · change Finset.univ.biUnion (fun x => points (k x)) ⊆ domain at hD
      let result := fun (o : Option (Salt × GoodDigest)) => signDone w raw st m (o.map fun y => (toR y.1,y.2))
      have good (o) := ih (result o).1 i (result o).2 S domain (by
        intro x hx; obtain ⟨ch,hc,e⟩ := hS x hx
        exact ⟨ch,by simpa only [result, signDone_checks] using hc,e⟩)
        ((Finset.subset_biUnion_of_mem (fun x => points (k x)) (Finset.mem_univ _)).trans hD)
      exact ⟨fun o => (good o).1, fun o => (good o).2⟩


private theorem exists_union {X : Type} [Finite X] (f : X → Finset Query) : ∃ D : Finset Query, ∀ x, f x ⊆ D := by
  classical
  let _ : Fintype X := Fintype.ofFinite _
  exact ⟨Finset.univ.biUnion f, fun x => Finset.subset_biUnion_of_mem f (Finset.mem_univ x)⟩

theorem exists_domain (Q : ℕ) (adv : Adversary Sizes69) :
    ∃ D : Finset Query, ∀ w pm raw, S2795.Transfer.footprint (gameWith ans w pm raw Q adv) ⊆ D := by
  have := finite_ctrTab
  have := S2795.Red.finite_bitVec256
  have : Finite Message := S2795.Red.finite_bitVec256
  obtain ⟨D, h⟩ := exists_union fun x : Plant × MsgTab × CtrTab =>
    S2795.Transfer.footprint (gameWith ans x.1 x.2.1 x.2.2 Q adv)
  exact ⟨D, fun w pm raw => h (w, pm, raw)⟩

/-- A common admissible domain for det_law and eager_lazy. Every branch of the projected
player stays in it, including branches outside the support of the blind experiment. -/
theorem exists_player_domain (adv : Adversary Sizes69) (Q : ℕ) :
    ∃ domain : Finset Query, (∀ w pm raw, S2795.Transfer.footprint (gameWith ans w pm raw Q adv) ⊆ domain) ∧
      ∀ w raw fib tp flag price,
        Fresh ∅ (playerY ans w raw fib tp flag price (withVerify adv w.pk) 0 ⟨[],[],[]⟩) ∧
        Inside domain (playerY ans w raw fib tp flag price (withVerify adv w.pk) 0 ⟨[],[],[]⟩) := by
  classical
  obtain ⟨d,hd⟩ := exists_domain ans Q adv
  have : Finite PublicKey := inferInstanceAs (Finite (BitVec 128))
  obtain ⟨u,hu⟩ := exists_union fun pk : PublicKey => points (withVerify adv pk)
  exact ⟨d ∪ u, fun w pm raw => (hd w pm raw).trans Finset.subset_union_left,
    fun w raw fib tp flag price => playerY_valid ans w raw fib tp flag price _ 0 _ ∅ _ (by simp [Recorded])
      ((hu _).trans Finset.subset_union_right)⟩


/-- Pre-limit the original budget and keep one observable other step per flagged table call.
The existing joint law for the core and the other count then transports the flags. -/
def marked {G M D K : Type} (t : K → BitVec 256) : AdvY G M D K → ℕ → Adv G M D
  | _, 0 => .done
  | .done, _ + 1 => .done
  | .hq r m k, n + 1 => .hq r m fun a => marked t (k a) n
  | .sign m k, n + 1 => .sign m fun a => marked t (k a) n
  | .other k, n + 1 => marked t k n
  | .call q hit _ k, n + 1 =>
    let tail := marked t (k (t q)) n
    if hit (t q) then .other tail else tail

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]
variable (P : Prm G D) (r0 : M → G) (T : G × M → Option D)

theorem marked_core (t : K → BitVec 256) (A : AdvY G M D K) :
    ∀ n fuel l c, n ≤ fuel →
      (erun P r0 T (marked t A n) fuel l c).1 = (erun P r0 T (toAdv t A) n l c).1 := by
  induction A with
  | done => intro n fuel l c _; cases n <;> rfl
  | other k ih =>
    intro n fuel l c h; cases n with
    | zero => rfl
    | succ n => exact ih n fuel l c (by omega)
  | call q hit g k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked]; split
        · exact ih _ n fuel l c (by omega)
        · exact ih _ n (fuel+1) l c (by omega)
  | hq r m k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => exact ih _ n fuel l _ (by omega)
  | sign m k ih =>
    intro n fuel l c h
    cases n with
    | zero => rfl
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => cases l with
        | zero => rfl
        | succ l => exact ih _ n fuel l _ (by omega)


end ShrincsGolfCandidate.J3

section E1J3Observe

namespace ShrincsGolfCandidate.J3

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open SpikeJ (play ev_play_node ev_play_stop)
open scoped ENNReal

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]

def EarlyException (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  e.length < c.early.length ∨ ∃ k < c.early.length, Xk cov b e k

def HasTag (cov : List D → D → Prop) (C : List D) (c : Core G M D) : Prop :=
  ∃ x ∈ c.tag3, cov C x.2.2

def Observed (cov : List D → D → Prop) (b e : List D) (c : Core G M D) : Prop :=
  HasTag cov (b ++ e) c ∨ EarlyException cov b e c

open Classical in
noncomputable def fullFlag (cov : List D → D → Prop) (b e : List D) (s s' : St G M D) :=
  tagFlag cov (b ++ e) s s' || decide (¬ EarlyException cov b e s.core ∧ EarlyException cov b e s'.core)

theorem hidden_observed (cov : List D → D → Prop)
    (mono : ∀ a b g, (∀ y ∈ a, y ∈ b) → cov a g → cov b g)
    {b e : List D} {l : ℕ} {s : St G M D} (hi : Inv b e l s)
    (bad : detBadH cov s.core) : Observed cov b e s.core := by
  by_cases h : s.core.early.length ≤ e.length
  · exact (detBadH_imp cov mono hi h bad).imp_right Or.inr
  · exact .inr (.inl (by omega))

theorem hq_detects_tag (P : Prm G D) (cov : List D → D → Prop) (C : List D)
    (r : G) (m : M) (s : St G M D) (p) (hp : p ∈ support (hqStep P r m s))
    (old : ¬ HasTag cov C s.core) (new : HasTag cov C p.2.core) : tagFlag cov C s p.2 = true := by
  classical
  obtain ⟨x,hx,hc⟩ := new
  obtain ⟨_,eq | ⟨g,eq⟩⟩ := hq_tags P r m s p hp
  · exact (old ⟨x,eq ▸ hx,hc⟩).elim
  · rw [eq] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact decide_eq_true ⟨_,eq,hc⟩
    · exact (old ⟨x,hx,hc⟩).elim

theorem hq_detects_full (P : Prm G D) (cov : List D → D → Prop) (b e : List D)
    (r : G) (m : M) (s : St G M D) (p) (hp : p ∈ support (hqStep P r m s))
    (old : ¬ Observed cov b e s.core) (new : Observed cov b e p.2.core) : fullFlag cov b e s p.2 = true := by
  classical
  rcases new with h | h
  · simp [fullFlag,hq_detects_tag P cov (b ++ e) r m s p hp (fun x => old (.inl x)) h]
  · simp [fullFlag,show ¬ EarlyException cov b e s.core from fun x => old (.inr x),h]

theorem sign_logs (P : Prm G D) (m : M) (s : St G M D) (p) (hp : p ∈ support (signStep P m s)) :
    p.2.core.tag3 = s.core.tag3 ∧ p.2.core.early = s.core.early := by
  unfold signStep sgPre at hp
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  obtain ⟨pre,⟨c,hc,rfl⟩,hp⟩ := hp
  obtain ⟨_,_,ht,he,_⟩ := touch_support P m s.core c hc
  unfold signLookup at hp
  cases h : c.mst m <;> rw [h] at hp <;> dsimp only at hp <;>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hp
  all_goals first | (subst p; exact ⟨ht,he⟩) | (obtain ⟨v,_,rfl⟩ := hp; exact ⟨ht,he⟩)

noncomputable def won (r : Bool × ℝ≥0∞) := ind (r.1 = true)

noncomputable def markedWin (seen : Core G M D → Prop) (p : St G M D × ℕ) :=
  ind (0 < p.2 ∨ seen p.1.core)

variable (P : Prm G D) (flag : St G M D → St G M D → Bool) (seen : Core G M D → Prop)
variable (skip : ∀ s : St G M D, otherStep P s = pure s)
variable (hashDetect : ∀ r m s p, p ∈ support (hqStep P r m s) → ¬ seen s.core → seen p.2.core → flag s p.2 = true)
variable (signSame : ∀ m s p, p ∈ support (signStep P m s) → seen p.2.core → seen s.core)

include skip hashDetect signSame in
theorem marked_le_play (t : K → BitVec 256) (A : AdvY G M D K) :
    ∀ n fuel l s, n ≤ fuel → ¬ seen s.core →
      expectedValue (runO P (marked t A n) fuel l s) (markedWin seen) ≤
        expectedValue (play (eagerTree P flag t A l s) n) won := by
  classical
  have stop (s : St G M D) (hs : ¬ seen s.core) : markedWin seen (s,0) = 0 := ind_of_not (by simp [hs])
  have miss (price : ℝ≥0∞) (r : Bool × ℝ≥0∞) : won (false || r.1, price + r.2) = won r := rfl
  have hit (price : ℝ≥0∞) (r : Bool × ℝ≥0∞) : won (true || r.1, price + r.2) = 1 := ind_of rfl
  have topBound (s : St G M D) (h : ℕ) (l : ℕ) (A' : Adv G M D) :
      expectedValue (runO P A' h l s) (markedWin seen) ≤ 1 := SpikeJ.ev_le_const _ fun _ => ind_le_one _
  induction A with
  | done =>
    intro n fuel l s _ hs; cases n <;> simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
  | hq r m k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked,runO,eagerTree,tree,ev_play_node,expectedValue_bind]
        apply expectedValue_mono_of_support; intro p hp
        cases hh : flag s p.2 with
        | true => simpa only [hit,ev_const] using topBound p.2 fuel l (marked t (k p.1) n)
        | false =>
          simp only [miss]
          exact ih _ n fuel l p.2 (by omega) (fun h => by have := hashDetect r m s p hp hs h; simp_all)
  | sign m k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel => cases l with
        | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
        | succ l =>
          simp only [marked,runO,eagerTree,tree,ev_play_node,expectedValue_bind,miss]
          exact expectedValue_mono_of_support fun p hp => ih _ n fuel l p.2 (by omega) (fun h => hs (signSame m s p hp h))
  | other k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n =>
      simp only [marked,eagerTree,tree,ev_play_node,skip,expectedValue_pure,miss]
      exact ih n fuel l s (by omega) hs
  | call q event price k ih =>
    intro n fuel l s hf hs; cases n with
    | zero => simp only [marked,runO,expectedValue_pure,stop s hs,zero_le]
    | succ n => cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [marked,eagerTree,tree,ev_play_node,callStep,skip,pure_bind,expectedValue_pure]
        cases hh : event (t q) with
        | false => simpa only [Bool.false_eq_true,↓reduceIte,miss] using ih (t q) n (fuel+1) l s (by omega) hs
        | true =>
          simp only [↓reduceIte,hit,ev_const]
          exact topBound s (fuel+1) l _

end ShrincsGolfCandidate.J3

end E1J3Observe

section E1J3Rates

namespace ShrincsGolfCandidate.J3

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 S2795.Cost
open S2769.SaltCore S2769 S2769.Scheme S2769.Red
open J8.Shared (Opening checkMemo)
open S2795.Security.Proj (Tape coinOf)
open SpikeJ (Good play)
open scoped ENNReal

variable {G M D K : Type} [DecidableEq G] [DecidableEq M]

/-- Every actual table node has price zero and a bounded fresh-answer hit probability. -/
def CallRate (h : ℝ≥0∞) : AdvY G M D K → Prop
  | .done => True
  | .hq _ _ k => ∀ a, CallRate h (k a)
  | .sign _ k => ∀ a, CallRate h (k a)
  | .other k => CallRate h k
  | .call _ f g k => g = 0 ∧ Pr[fun y => f y = true | ($ᵗ BitVec 256)] ≤ h ∧ ∀ y, CallRate h (k y)

theorem lazy_good (P : Prm G D) (flag : St G M D → St G M D → Bool) (h : ℝ≥0∞)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ h)
    (A : AdvY G M D K) : CallRate h A → ∀ l s, Good 0 h (lazyTree P flag A l s) := by
  induction A with
  | done => intros; trivial
  | hq r m k ih =>
    intro rate l s
    exact ⟨le_rfl, ⟨h,hq r m s,le_rfl⟩,fun p => ih _ (rate _) l p.2⟩
  | sign m k ih =>
    intro rate l s
    cases l with
    | zero => trivial
    | succ l => exact ⟨le_rfl,⟨0,by simp,by simp⟩,fun p => ih _ (rate _) l p.2⟩
  | other k ih =>
    intro rate l s; exact ⟨le_rfl,⟨0,by simp,by simp⟩,fun s' => ih rate l s'⟩
  | call q event price k ih =>
    rintro ⟨rfl,hr,hk⟩ l s
    refine ⟨le_rfl,⟨h,?_,le_rfl⟩,fun p => ih _ (hk _) l p.2⟩
    rw [SpikeJ.pr_eq_ev] at hr ⊢
    simp only [callStep,expectedValue_bind,expectedValue_pure]
    have const (y : BitVec 256) := ev_const (otherStep P s) (if event y then 1 else 0)
    simpa only [const] using hr


abbrev noPrice : DetSt → Query → ℝ≥0∞ := fun _ _ => 0
variable (ans : Opening)

theorem playerY_rate (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) (B : List Check → Prop)
    (h : ℝ≥0∞) (rate : TableRate ans w raw B h) {α : Type} (p : OracleComp FSpec α) :
    ∀ i st, CallRate h (playerY ans w raw fib tp (checkFlag w raw B) noPrice p i st) := by
  induction p using OracleComp.inductionOn with
  | pure a => intros; trivial
  | query_bind q k ih =>
    intro i st; rcases q with (a | q) | m
    · exact ih _ (i+1) st
    · change CallRate h (hashY ans w raw fib (checkFlag w raw B) noPrice st q (fun y => playerY ans w raw fib tp _ _ (k y) i))
      unfold hashY
      cases hd : hMsgFrameM q with
      | some a => obtain ⟨r,m⟩ := a; exact fun _ => ih _ i _
      | none =>
        cases ho : ans w raw st.sd (st.sw (wordsOf w.vals w.sr raw)) q with
        | some a => exact ih a i st
        | none =>
          cases hm : checkMemo st q with
          | some y => exact ih y i st
          | none => exact ⟨rfl,rate st q hd ho hm,fun y => ih y i _⟩
    · exact fun o => ih _ i _

theorem lazy_won_le (P : Prm G D) (flag : St G M D → St G M D → Bool) (h : ℝ≥0∞)
    (hq : ∀ r m s, Pr[fun p => flag s p.2 = true | hqStep P r m s] ≤ h)
    (A : AdvY G M D K) (hr : CallRate h A) (l n : ℕ) (s : St G M D) :
    expectedValue (play (lazyTree P flag A l s) n) won ≤ 1 - (1-h)^n := by
  classical
  by_cases hh : h = ⊤
  · subst h
    cases n with
    | zero => rw [SpikeJ.ev_play_stop _ _ (.inr rfl)]; simp [won,ind]
    | succ n => simp only [ENNReal.sub_top,pow_succ,mul_zero,tsub_zero]; exact SpikeJ.ev_le_const _ fun r => ind_le_one _
  have bound := lazy_survival P flag A l n s 0 h (by simp) hh (lazy_good P flag h hq A hr l s)
  rw [zero_mul,zero_add] at bound
  have hw : ∀ r, won r ≤ SpikeJ.J r := fun r => by
    change ind (r.1 = true) ≤ (if r.1 then 1 else 0) + r.2
    cases r.1 <;> simp [ind]
  have sum := (add_le_add (expectedValue_mono _ hw) le_rfl).trans bound
  exact ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ (by simp) tsub_le_self)) sum

end ShrincsGolfCandidate.J3

end E1J3Rates
