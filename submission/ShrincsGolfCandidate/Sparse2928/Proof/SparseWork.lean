import ShrincsGolfCandidate.Sparse2928.Proof.SparseMoment

namespace Sparse2928
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Requests Spec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def treePosition (answer : BitVec 256) : Position :=
  ⟨answer.toNat % 2^36, Nat.mod_lt _ (by decide)⟩
def ftsTree (s : Search none) (h : Hash) : Position :=
  match s.ctr h with
  | none => ⟨0, by decide⟩
  | some ctr => treePosition (h (s.query ctr))

theorem ftsTree_congr (s : Search none) {h g : Hash}
    (he : ∀ q, hmsgDomain q → h q = g q) : ftsTree s h = ftsTree s g := by
  have hc : s.ctr h = s.ctr g := congrArg (fun p => findCtrAux p (trialCount none) 0) (s.pred_congr he)
  unfold ftsTree
  rw [hc]
  split
  · rfl
  · rw [he _ (s.domain _)]

/-- Conservative signing work includes the four deterministic trees even if a counter exhausts. -/
def signWork (roots : Roots) (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let s := ftsFor h sk msg
  3372028 + (s.steps h + ∑ l : Fin 4, (wotsFor roots h sk l (layerIndex l (ftsTree s h))).steps h)

/-- The five absolute counters that the complete honest search returns, if any. -/
def counters (roots : Roots) (h : Hash) (sk : SecretKey) (msg : Message) : Option (Nat × List Nat) := do
  let s := ftsFor h sk msg
  let ctr ← s.ctr h
  let cur := treePosition (h (s.query ctr))
  let upper := fun (l : Fin 4) => (wotsFor roots h sk l (layerIndex l cur)).ctr h
  let c0 ← upper 0
  let c1 ← upper 1
  let c2 ← upper 2
  let c3 ← upper 3
  pure (ctr,[c0,c1,c2,c3])

theorem counters_succeed (roots : Roots) (h : Hash) (sk : SecretKey) (good : ¬signingFailure roots h sk)
    (msg : Message) : (counters roots h sk msg).isSome = true := by
  have dh : (ftsFor h sk msg).ctr h ≠ none := fun miss => good (Or.inl ⟨msg,miss⟩)
  obtain ⟨ctr,hc⟩ := Option.ne_none_iff_exists'.mp dh
  let p := treePosition (h ((ftsFor h sk msg).query ctr))
  have upper (l : Fin 4) : (wotsFor roots h sk l (layerIndex l p)).ctr h ≠ none :=
    fun miss => good (Or.inr ⟨l,layerIndex l p,miss⟩)
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (upper 0)
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (upper 1)
  obtain ⟨c,hhc⟩ := Option.ne_none_iff_exists'.mp (upper 2)
  obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (upper 3)
  dsimp only [p] at ha hb hhc hd
  simp only [counters,hc,ha,hb,hhc,hd,Bind.bind,Option.bind]
  rfl

theorem all_messages (roots : Roots) (sk : SecretKey) :
    Pr[fun f => ∃ m, counters roots (extend ∅ f) sk m = none | drawTable] ≤ FAILURE := by
  refine (probEvent_mono (q := fun f => signingFailure roots (extend ∅ f) sk) ?_).trans (any_signing_failure roots sk)
  intro f _
  rintro ⟨m,miss⟩
  by_contra good
  have ok := counters_succeed roots (extend ∅ f) sk good m
  rw [miss] at ok
  exact Bool.noConfusion (show false = true from ok)

theorem answer_fts_view (f a b : FinHash) {q : Query} (hq : hmsgDomain q) :
    extend ∅ (merge other f (merge hmsgDomain a b)) q = extend ∅ a q := by
  simp [answer_merge, hq, grind_other (k := none) hq]

theorem answer_wots_view (f a b : FinHash) (l : Fin 4) {q : Query} (hq : wotsDomain l q) :
    extend ∅ (merge other f (merge hmsgDomain a b)) q = extend ∅ b q := by
  simp [answer_merge, wots_not_hmsg hq, grind_other (k := some l) hq]

theorem sign_under_tables (roots : Roots) (f a b : FinHash) (sk : SecretKey) (msg : Message) :
    let s := ftsFor (extend ∅ f) sk msg
    let t := ftsTree s (extend ∅ a)
    signWork roots (extend ∅ (merge other f (merge hmsgDomain a b))) sk msg ≤
      3372028 + (s.steps (extend ∅ a) +
        ∑ l : Fin 4, (wotsFor roots (extend ∅ f) sk l (layerIndex l t)).steps (extend ∅ b)) := by
  dsimp only
  let full := extend ∅ (merge other f (merge hmsgDomain a b))
  have he (q : Query) : hmsgDomain q → full q = extend ∅ a q := answer_fts_view f a b
  have hf (s : Search none) : s.steps full = s.steps (extend ∅ a) :=
    congrArg (fun p => findCtrSteps p (trialCount none) 0) (s.pred_congr he)
  have hw (l : Fin 4) (s : Search (some l)) : s.steps full = s.steps (extend ∅ b) :=
    congrArg (fun p => findCtrSteps p (trialCount (some l)) 0)
      (s.pred_congr (fun _ => answer_wots_view f a b l))
  change signWork roots full sk msg ≤ _
  have hs : ftsFor full sk msg = ftsFor (extend ∅ f) sk msg := ftsFor_merge f _ sk msg
  have ht (l : Fin 4) (t : Fin (layerPositions l)) :
      wotsFor roots full sk l t = wotsFor roots (extend ∅ f) sk l t := wotsFor_merge roots f _ sk l t
  unfold signWork
  dsimp only
  rw [hs]
  simp_rw [ftsTree_congr _ he]
  simp only [ht, hf, hw]
  exact le_rfl

theorem wots_product_moment (roots : Roots) (h : Hash) (sk : SecretKey) (t : Position) :
    expectedValue drawTable (fun b =>
      ∏ l : Fin 4, stepBase ^ (wotsFor roots h sk l (layerIndex l t)).steps (extend ∅ b)) ≤
      ∏ l : Fin 4, momentCap (some l) := by
  classical
  let v (l : Fin 4) (f : FinHash) := stepBase ^ (wotsFor roots h sk l (layerIndex l t)).steps (extend ∅ f)
  have own (l : Fin 4) (f g : FinHash) : v l (merge (wotsDomain l) f g) = v l f := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ f) (by
      intro q hq
      change wotsDomain l q at hq
      simp [answer_merge, hq])]
  have other {l m : Fin 4} (ne : m ≠ l) (f g : FinHash) :
      v m (merge (wotsDomain l) f g) = v m g := by
    unfold v Search.steps
    rw [Search.pred_congr _ (g := extend ∅ g) (by
      intro q hq
      simp [answer_merge, wots_disjoint ne hq])]
  suffices ∀ I : Finset (Fin 4), expectedValue drawTable (fun f => ∏ l ∈ I, v l f) ≤
      ∏ l ∈ I, momentCap (some l) from this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using expectedValue_le_of_le drawTable (fun _ => le_rfl)
  | @insert l I hl ih =>
    rw [expectation_merge (wotsDomain l)]
    have he (f g : FinHash) : (∏ m ∈ I, v m (merge (wotsDomain l) f g)) = ∏ m ∈ I, v m g :=
      Finset.prod_congr rfl fun m hm => by
        have hn : m ≠ l := fun hml => hl (hml ▸ hm)
        exact other hn f g
    simp only [Finset.prod_insert hl, own, he]
    calc
      _ = expectedValue drawTable (v l) *
          expectedValue drawTable (fun g => ∏ m ∈ I, v m g) := by
        simp_rw [mul_comm (v l _), expectedValue_mul_const]
        simp_rw [mul_comm (expectedValue drawTable (fun g => ∏ m ∈ I, v m g)), expectedValue_mul_const]
      _ ≤ _ := mul_le_mul' (search_moment (wotsFor roots h sk l (layerIndex l t))) ih

theorem totalMoment_bound :
    (momentCap none * (∏ l : Fin 4, momentCap (some l))) * detMoment ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  refine (mul_le_mul_right detMoment_bound _).trans ?_
  have hreal :
      ((1 + 584 / 1000 : ℝ) * ((1 + 156 / 1000) * (1 + 156 / 1000) *
        (1 + 192 / 1000) * (1 + 144 / 1000))) * (2 ^ (14 : Nat) * (133 / 100)) ≤ 2 ^ (16 : Nat) := by
    norm_num
  have hr := ENNReal.ofReal_le_ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_one,
    ENNReal.ofReal_pow, ENNReal.ofReal_ofNat] at hr
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (14 : Nat)),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  rw [Fin.prod_univ_four]
  exact hr

theorem signing_moment (roots : Roots) (sk : SecretKey) (msg : Message) :
    expectedValue drawTable (fun f => (2 : ENNReal) ^ signExponent (signWork roots (extend ∅ f) sk msg)) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [expectation_merge other]
  refine (expectedValue_le_of_le drawTable (c := (momentCap none *
    (∏ l : Fin 4, momentCap (some l))) * detMoment) ?_).trans totalMoment_bound
  intro f
  rw [expectation_merge hmsgDomain]
  let s := ftsFor (extend ∅ f) sk msg
  let u (a : FinHash) : ENNReal := stepBase ^ s.steps (extend ∅ a)
  let v (a b : FinHash) : ENNReal :=
    ∏ l : Fin 4, stepBase ^ (wotsFor roots (extend ∅ f) sk l
      (layerIndex l (ftsTree s (extend ∅ a)))).steps (extend ∅ b)
  calc
    _ ≤ expectedValue drawTable (fun a =>
        expectedValue drawTable (fun b => v a b * (u a * detMoment))) := by
      apply expectedValue_mono
      intro a
      apply expectedValue_mono
      intro b
      have h := sign_under_tables roots f a b sk msg
      refine (sign_moment_pointwise _ _ _ h).trans_eq ?_
      change detMoment * stepBase ^ (_ + _) = v a b * (u a * detMoment)
      rw [pow_add]
      change detMoment * (u a * stepBase ^ _) = v a b * (u a * detMoment)
      rw [show v a b = stepBase ^ ∑ l : Fin 4,
          (wotsFor roots (extend ∅ f) sk l (layerIndex l (ftsTree s (extend ∅ a)))).steps (extend ∅ b) from
        Finset.prod_pow_eq_pow_sum _ _ _]
      simp only [mul_assoc, mul_comm]
      rfl
    _ ≤ _ := by
      simp_rw [expectedValue_mul_const]
      calc
        _ ≤ expectedValue drawTable (fun a =>
            (∏ l : Fin 4, momentCap (some l)) * (u a * detMoment)) := by
          apply expectedValue_mono
          intro a
          exact mul_le_mul_left (wots_product_moment roots _ _ _) _
        _ = (expectedValue drawTable u * (∏ l : Fin 4, momentCap (some l))) * detMoment := by
          simp_rw [← mul_assoc, mul_comm (∏ l : Fin 4, momentCap (some l)), expectedValue_mul_const]
        _ ≤ _ := mul_le_mul_left (mul_le_mul_left (search_moment s) _) _


end Sparse2928
