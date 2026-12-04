import ShrincsGolfCandidate.V3.Budgets
import ShrincsGolfCandidate.V3.CompactPrefix

namespace ShrincsGolfCandidate.V3.CompactLifetime

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BgsCode Digits Requests Spec Budgets CompactPrefix
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def width (l : Fin 4) : Nat := ![409600, 434176, 475136, 311296] l

def Fits (s : Sig) : Prop := (∑ l, (s.ht l).ctr.toNat / width l) ≤ 15

private theorem chunk_bound (l : Fin 4) :
    (Pr[fun a => accepts (some l) a ≠ true | ($ᵗ BitVec 256)]) ^ width l ≤
      1 / (2 : ENNReal) ^ (11 : Nat) := by
  let b := badRate (some l)
  have bn : 0 ≤ b := badRate_nonneg _
  have n : (11 : ℝ) * 0.6931471808 ≤ (width l : ℝ) * (1 - b) := by
    fin_cases l <;> norm_num [width, b, badRate, minAccept]
  have e : b ^ width l ≤ 1 / (2 : ℝ) ^ (11 : Nat) := by
    calc
      _ ≤ Real.exp (b - 1) ^ width l := by
        apply pow_le_pow_left₀ bn _ _
        linarith [Real.add_one_le_exp (b-1)]
      _ = Real.exp ((width l : ℝ) * (b - 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(11 : ℝ) * Real.log 2) := by
        apply Real.exp_le_exp.mpr
        linarith [NumericBounds.log_two_upper.le]
      _ = _ := by
        rw [neg_mul, Real.exp_neg]
        norm_num [show (11 : ℝ) * Real.log 2 = ((11 : Nat) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  refine (pow_le_pow_left' (badProbability_le (some l)) _).trans ?_
  simpa only [b, ENNReal.ofReal_pow bn, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2^11),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal e

private theorem found {p : Nat → Bool} {fuel start ctr : Nat}
    (h : findCtrAux p fuel start = some ctr) :
    start ≤ ctr ∧ ctr < start + fuel ∧ ∀ j, start ≤ j → j < ctr → p j = false := by
  induction fuel generalizing start with
  | zero => simp [findCtrAux] at h
  | succ fuel ih =>
    unfold findCtrAux at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨le_rfl, by omega, by omega⟩
    · rename_i hn
      obtain ⟨a,b,c⟩ := ih h
      refine ⟨by omega, by omega, fun j hj hj' => ?_⟩
      by_cases eq : j = start
      · simpa only [eq, Bool.not_eq_true] using hn
      · exact c j (by omega) hj'

private def sites (h : Hash) (sk : SecretKey) (t : Fin HT_TOTAL_TREES) (l : Fin 4) :
    Search (some l) := wotsFor h sk l (layerIndex l t)

private def late (S : (l : Fin 4) → Search (some l)) (h : Hash) (x : Composition) : Prop :=
  ∀ l, ∃ c, (S l).ctr h = some c ∧ chunks x l * width l ≤ c

private theorem late_bound (S : (l : Fin 4) → Search (some l)) (x : Composition) :
    Pr[fun f => late S (extend ∅ f) x | drawTable] ≤ 1 / (2 : ENNReal) ^ (176 : Nat) := by
  classical
  let n := fun l => chunks x l * width l
  by_cases cut : ∀ l, n l ≤ trialCount (some l)
  · let I := (l : Fin 4) × Fin (n l)
    let coord : I → BoundedQuery := fun u => (S u.1).coord ⟨u.2.val, u.2.isLt.trans_le (cut u.1)⟩
    have inj : Function.Injective coord := by
      rintro ⟨l,i⟩ ⟨m,j⟩ he
      have q : (S l).query i.val = (S m).query j.val := congrArg asQuery he
      have hlm : l = m := by
        by_contra ne
        exact wots_disjoint ne ((S l).domain i.val) (q ▸ (S m).domain j.val)
      subst m
      have ij : i.val = j.val := congrArg (fun z : Fin (trialCount (some l)) => z.val) ((S l).coord_injective he)
      exact congrArg (Sigma.mk l) (Fin.ext ij)
    have law : 𝒮[(fun f => f ∘ coord) <$> drawTable] = 𝒮[$ᵗ (I → BitVec 256)] := by
      rw [map_eq_bind_pure_comp]
      unfold drawTable
      exact @evalSPMF_uniformSample_map_comp_injective I BoundedQuery (BitVec 256)
        _ _ _ _ _ _ tableSampler coord inj
    let reject := fun (u : I) (a : BitVec 256) => accepts (some u.1) a ≠ true
    have mono : ∀ f ∈ support drawTable, late S (extend ∅ f) x →
        (fun g : I → BitVec 256 => ∀ u, reject u (g u)) (f ∘ coord) := by
      intro f _ h u
      obtain ⟨c, hc, hge⟩ := h u.1
      have hf := (found hc).2.2 u.2.val (Nat.zero_le _) (u.2.isLt.trans_le hge)
      change accepts (some u.1) (extend ∅ f ((S u.1).query u.2.val)) = false at hf
      rw [(S u.1).answer_eq f ⟨u.2.val, u.2.isLt.trans_le (cut u.1)⟩] at hf
      change accepts (some u.1) (f ((S u.1).coord ⟨u.2.val, u.2.isLt.trans_le (cut u.1)⟩)) ≠ true
      rw [hf]; decide
    refine (probEvent_mono mono).trans ?_
    change Pr[(fun g : I → BitVec 256 => ∀ u, reject u (g u)) ∘ (fun f => f ∘ coord) |
      drawTable] ≤ _
    rw [← probEvent_map, event_eq_of_law law, CompactPrefix.uniform_all reject]
    change (∏ u : ((l : Fin 4) × Fin (n l)), Pr[fun a => accepts (some u.1) a ≠ true |
      ($ᵗ BitVec 256)]) ≤ _
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, n, mul_comm (chunks x _) _,
      pow_mul]
    calc
      _ ≤ ∏ l : Fin 4, (1 / (2 : ENNReal)^ (11 : Nat)) ^ chunks x l :=
        Finset.prod_le_prod' fun l _ => pow_le_pow_left' (chunk_bound l) _
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, sum_chunks]; simp only [one_div, ← ENNReal.inv_pow, ← pow_mul]
  · have empty : ∀ f, ¬late S (extend ∅ f) x := by
      intro f h
      apply cut
      intro l
      obtain ⟨c,hc,ge⟩ := h l
      exact ge.trans (by simpa using (found hc).2.1.le)
    exact (probEvent_mono (q := fun _ => False) (fun f _ h => empty f h)).trans (by simp)

private def overflow (h : Hash) (sk : SecretKey) : Prop :=
  ∃ (t : Fin HT_TOTAL_TREES) (x : Composition), late (sites h sk t) h x

private theorem conditional_overflow (f : FinHash) (sk : SecretKey) :
    Pr[fun g => overflow (extend ∅ (merge nonGrind f g)) sk | drawTable] ≤
      1 / (2 : ENNReal) ^ (129 : Nat) := by
  let fixed := fun (t : Fin HT_TOTAL_TREES) (x : Composition) (g : FinHash) =>
    late (sites (extend ∅ f) sk t) (extend ∅ g) x
  have he : (fun g => overflow (extend ∅ (merge nonGrind f g)) sk) =
      fun g => ∃ t x, fixed t x g := by
    funext g
    simp only [overflow, fixed, sites, late, wotsFor_merge, Search.ctr, Search.pred_merge_nonGrind]
  rw [he]
  have one (t : Fin HT_TOTAL_TREES) :
      Pr[fun g => ∃ x, fixed t x g | drawTable] ≤ 1 / (2 : ENNReal)^ (166 : Nat) := by
    refine (finite_union (fixed t) _ (fun _ => Iff.rfl) _ (fun x => late_bound _ x)).trans ?_
    rw [CompactPrefix.composition_card]
    exact (mul_le_mul' (by norm_num : (969 : ENNReal) ≤ 2^10) le_rfl).trans
      (dyadic_union 10 176 166 (by decide))
  refine (finite_union (fun t g => ∃ x, fixed t x g) _ (fun _ => Iff.rfl) _ one).trans ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul' (by norm_num [HT_TOTAL_TREES] : (↑HT_TOTAL_TREES : ENNReal) ≤ 2^37) le_rfl).trans
    (dyadic_union 37 166 129 (by decide))

private theorem layer_info {h : Hash} {sk : SecretKey} {t : Fin HT_TOTAL_TREES}
    {l : Fin 4} {sig : HtLayerSig l} {root : Node}
    (hs : v3SignHtLayerF h (skSeedOf sk) t.val l (childRoot h (skSeedOf sk) l (layerIndex l t).val)
      = some (sig, root)) :
    root = xmssRootF h (skSeedOf sk) l (htTreeAddr t.val l) ∧
    ∃ c, (sites h sk t l).ctr h = some c ∧ sig.ctr.toNat ≤ c := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  rw [findWotsCtr_eq] at hs
  cases hc : (sites h sk t l).ctr h with
  | none => rw [show (wotsFor h sk l (layerIndex l t)).ctr h = none from hc] at hs; simp at hs
  | some c =>
    rw [show (wotsFor h sk l (layerIndex l t)).ctr h = some c from hc] at hs
    dsimp only at hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact ⟨rfl,c,rfl,Nat.mod_le c _⟩

private theorem counters {h : Hash} {sk : SecretKey} {msg : Message} {sig : Sig}
    (hs : v3SignStructF h sk msg = some sig) :
    findFtsCtrF h sig.rand msg = some sig.ctrFts.toNat ∧
    ∃ t : Fin HT_TOTAL_TREES, ∀ l, ∃ c, (sites h sk t l).ctr h = some c ∧
      (sig.ht l).ctr.toNat ≤ c := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := loNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig

            have hr0 : rBgs = childRoot h (skSeedOf sk) 0 (layerIndex 0 dec.treeIdx).val := by
              simp only [childRoot, layerIndex, layerShift, pow_zero, Nat.div_one, skSeed, rBgs, tIdx]
            rw [hr0] at h0
            obtain ⟨rfl, c0⟩ := layer_info (t := dec.treeIdx) (l := 0) h0
            obtain ⟨rfl, c1⟩ := layer_info (t := dec.treeIdx) (l := 1) h1
            obtain ⟨rfl, c2⟩ := layer_info (t := dec.treeIdx) (l := 2) h2
            obtain ⟨_, c3⟩ := layer_info (t := dec.treeIdx) (l := 3) h3
            have hf : ctrFts < 2^25 := (found hfc).2.1
            refine ⟨?_, dec.treeIdx, fun l => ?_⟩
            · change findFtsCtrF h r msg = some (BitVec.ofNat 25 ctrFts).toNat
              simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf] using hfc
            fin_cases l
            · exact c0
            · exact c1
            · exact c2
            · exact c3

theorem signed_fts {h : Hash} {sk : SecretKey} {msg : Message} {sig : Sig}
    (hs : v3SignStructF h sk msg = some sig) :
    findFtsCtrF h sig.rand msg = some sig.ctrFts.toNat := (counters hs).1

private theorem layer_info_exact {h : Hash} {sk : SecretKey} {t : Fin HT_TOTAL_TREES}
    {l : Fin 4} {sig : HtLayerSig l} {root : Node} {cur : Node}
    (hs : v3SignHtLayerF h (skSeedOf sk) t.val l cur = some (sig, root)) :
    findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l) cur = some sig.ctr.toNat := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hc : findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l) cur with
  | none => rw [hc] at hs; simp at hs
  | some c =>
    rw [hc] at hs; dsimp only at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have hlt : c < 2 ^ htCtrBits l := by
      have h1 := (found hc).2.1
      have h2 : 0 + (htGm l + 1) ≤ 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    change some c = some (BitVec.ofNat (htCtrBits l) c).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem signed_wots {h : Hash} {sk : SecretKey} {msg : Message} {sig : Sig}
    (hs : v3SignStructF h sk msg = some sig) :
    let dec := decodeHMsg (h (reqHMsg sig.ctrFts.toNat sig.rand msg))
    let rBgs := bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 dec.treeIdx.val)
    let r0 := xmssRootF h (skSeedOf sk) 0 (htTreeAddr dec.treeIdx.val 0)
    let r1 := xmssRootF h (skSeedOf sk) 1 (htTreeAddr dec.treeIdx.val 1)
    let r2 := xmssRootF h (skSeedOf sk) 2 (htTreeAddr dec.treeIdx.val 2)
    findWotsCtrF h 0 (htLeafIdx dec.treeIdx.val 0) (htTreeAddr dec.treeIdx.val 0) rBgs = some (sig.ht 0).ctr.toNat ∧
    findWotsCtrF h 1 (htLeafIdx dec.treeIdx.val 1) (htTreeAddr dec.treeIdx.val 1) r0 = some (sig.ht 1).ctr.toNat ∧
    findWotsCtrF h 2 (htLeafIdx dec.treeIdx.val 2) (htTreeAddr dec.treeIdx.val 2) r1 = some (sig.ht 2).ctr.toNat ∧
    findWotsCtrF h 3 (htLeafIdx dec.treeIdx.val 3) (htTreeAddr dec.treeIdx.val 3) r2 = some (sig.ht 3).ctr.toNat := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set skPrf := skPrfOf sk
  set r := loNode (h (reqPrfMsg skPrf msg))
  cases hfc : findFtsCtrF h r msg with
  | none => rw [hfc] at hs; simp at hs
  | some ctrFts =>
    rw [hfc] at hs; dsimp only at hs
    set dec := decodeHMsg (h (reqHMsg ctrFts r msg))
    set tIdx := BitVec.ofNat 64 dec.treeIdx.val
    set rBgs := bgsRootF h skSeed tIdx
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            have hf : ctrFts < 2^25 := (found hfc).2.1
            have hctr : (BitVec.ofNat 25 ctrFts).toNat = ctrFts := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
            have hr0 : rBgs = childRoot h (skSeedOf sk) 0 (layerIndex 0 dec.treeIdx).val := by
              simp only [childRoot, layerIndex, layerShift, pow_zero, Nat.div_one, skSeed, rBgs, tIdx]
            have e0 := layer_info_exact (t := dec.treeIdx) (l := 0) h0
            rw [hr0] at h0
            obtain ⟨rfl, _⟩ := layer_info (t := dec.treeIdx) (l := 0) h0
            have e1 := layer_info_exact (t := dec.treeIdx) (l := 1) h1
            obtain ⟨rfl, _⟩ := layer_info (t := dec.treeIdx) (l := 1) h1
            have e2 := layer_info_exact (t := dec.treeIdx) (l := 2) h2
            obtain ⟨rfl, _⟩ := layer_info (t := dec.treeIdx) (l := 2) h2
            have e3 := layer_info_exact (t := dec.treeIdx) (l := 3) h3
            dsimp only
            rw [hctr]
            exact ⟨e0, e1, e2, e3⟩

private theorem fits_of_no_overflow {h : Hash} {sk : SecretKey} {msg : Message} {s : Sig}
    (hs : v3SignStructF h sk msg = some s) (ho : ¬overflow h sk) : Fits s := by
  by_contra no
  obtain ⟨w, hw⟩ := CompactPrefix.witness (fun l => (s.ht l).ctr.toNat / width l)
    (by change ¬ _ ≤ 15 at no; omega)
  obtain ⟨t, ht⟩ := (counters hs).2
  apply ho
  refine ⟨t, w, fun l => ?_⟩
  obtain ⟨c, hc, cb⟩ := ht l
  exact ⟨c, hc, ((Nat.le_div_iff_mul_le (by fin_cases l <;> decide : 0 < width l)).mp (hw l)).trans cb⟩

/-- A single fixed table supports every message and all four compressed counters. -/
theorem all_messages (sk : SecretKey) :
    Pr[fun f => ¬∀ m, ∃ s, v3SignStructF (extend ∅ f) sk m = some s ∧ Fits s | drawTable] ≤ FAILURE := by
  have fail :
      Pr[fun f => signingFailure (extend ∅ f) sk ∨ overflow (extend ∅ f) sk | drawTable] ≤ FAILURE := by
    apply event_merge nonGrind
    intro f
    refine (probEvent_or_le drawTable _ _).trans
      ((add_le_add (conditional_failure sk f) (conditional_overflow f sk)).trans ?_)
    calc
      _ ≤ 1 / (2 : ENNReal)^ (129 : Nat) + 1 / (2 : ENNReal)^ (129 : Nat) :=
        add_le_add (by simpa only [pow_zero, one_mul] using dyadic_union 0 132 129 (by decide)) le_rfl
      _ = 2 * (1 / (2 : ENNReal)^ (129 : Nat)) := (two_mul _).symm
      _ ≤ FAILURE := by simpa only [pow_one, FAILURE] using dyadic_union 1 129 128 (by decide)
  apply (probEvent_mono ?_).trans fail
  intro f _ hh
  by_contra good
  push Not at good
  apply hh
  intro m
  obtain ⟨s,hs⟩ := sign_succeeds (extend ∅ f) sk m good.1
  exact ⟨s, hs, fits_of_no_overflow hs good.2⟩

private theorem honest_bounded (submission : Submission) (hbnd : ∀ p (i : Input submission.sizes p), AllQueriesBounded (submission.run p i)) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.honest sk msg) := by
  unfold Submission.honest
  apply allQueriesBounded_bind (hbnd .keygen sk)
  intro kg
  split
  · apply allQueriesBounded_bind (hbnd .sign (sk, msg))
    intro sg
    split
    · apply allQueriesBounded_bind (hbnd .verify _)
      intro vr
      exact allQueriesBounded_pure _
    · exact allQueriesBounded_pure _
  · exact allQueriesBounded_pure _

private theorem every_message_bounded (submission : Submission) (hbnd : ∀ p (i : Input submission.sizes p), AllQueriesBounded (submission.run p i)) (sk : SecretKey) :
    AllQueriesBounded (submission.everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      AllQueriesBounded (forIn messages ok fun msg yes => do
        let result ← submission.honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact allQueriesBounded_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact allQueriesBounded_bind (honest_bounded submission hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

private theorem all_messages_success (submission : Submission) (sk : SecretKey) (h : Hash)
    (honest : ∀ msg, (evalWithAnswerFn h (submission.honest sk msg)).success = true) :
    evalWithAnswerFn h (submission.everyMessageSucceeds sk) = true := by
  have loop (messages : List Message) :
      evalWithAnswerFn h (forIn messages true fun msg ok => do
        let result ← submission.honest sk msg
        pure (ForInStep.yield (ok && result.success))) = true := by
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- Physical realization may use any verifier with the same successful honest outputs. -/
theorem completeness (submission : Submission)
    (bounded : ∀ p (i : Input submission.sizes p), AllQueriesBounded (submission.run p i))
    (success : ∀ h sk msg s, v3SignStructF h sk msg = some s → Fits s →
       (evalWithAnswerFn h (submission.honest sk msg)).success = true) : submission.Completeness := by
  intro sk
  let run := submission.everyMessageSucceeds sk
  let check : FinHash → Bool := fun f => evalWithAnswerFn (extend ∅ f) run
  have hlaw : 𝒮[withRandomOracle run] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle, map_eq_bind_pure_comp]
    exact eager run (every_message_bounded submission bounded sk) ∅
  change 1 - FAILURE ≤ Pr[= true | withRandomOracle run]
  rw [← probEvent_eq_eq_probOutput, event_eq_of_law hlaw, probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  refine (probEvent_mono ?_).trans (all_messages sk)
  intro f _ failed good
  apply failed
  apply all_messages_success submission sk
  intro m
  obtain ⟨s, hs, fit⟩ := good m
  exact success _ sk m s hs fit

end ShrincsGolfCandidate.V3.CompactLifetime
