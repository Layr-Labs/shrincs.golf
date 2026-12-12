import ShrincsGolfCandidate.Match.RedBillDet6
import ShrincsGolfCandidate.Match.RedPkJRun
import ShrincsGolfCandidate.Match.BudDig
import ShrincsGolfCandidate.S2795.RedProjMain

/-!
# Projection: the digest game of a key (`PkJKey.lean`)

`S2795/RedProjGen.lean` (second half) and `RedProjKey.lean` at 2,769.
-/

set_option exponentiation.threshold 1000

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolfCandidate.S2769.Security (Salt cE covL IsKey keyCost halfCost FailLaw alive ofQ ofQ_add ofQ_mul ofQ_mono HalfBad RootBad histAt histAt_mono covL_mono tape)
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Eager
open ShrincsGolfCandidate.S2795.Security.Proj (evalSPMF_bind_congr_support sampleFnD sampleFnD_absorb tab tab_absorb mem_support_tab swap2 HashAbsorbs absorbs_unique absorbs_tableDraw unifFiber
  mem_support_unifFiber unif_fiber_split_bind probEvent_unifFiber finMsg cnt cnt_eq cnt_congr
  prob_unifFiber sum_fst Tape coinOf tapeList coinLaw TS TS_absorb coinOf_update fixed_hash exists_union ind_mono)
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec finite_bitVec256)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)
open scoped BigOperators ENNReal

instance : NeZero (2 ^ 96 : ℕ) := ⟨by norm_num⟩

def toR (z : Salt) : RVal := BitVec.ofNat R_BITS z.val
def ofR (r : RVal) : Salt := (r.toNat : Salt)

theorem toR_toNat (z : Salt) : (toR z).toNat = z.val := by
  unfold toR; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ZMod.val_lt z)
theorem ofR_val (r : RVal) : (ofR r).val = r.toNat := by
  unfold ofR; rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt r.isLt
theorem toR_ofR (r : RVal) : toR (ofR r) = r := BitVec.eq_of_toNat_eq (by rw [toR_toNat, ofR_val])
theorem ofR_toR (z : Salt) : ofR (toR z) = z := ZMod.val_injective _ (by rw [ofR_val, toR_toNat])
theorem ofR_injective : Function.Injective ofR := fun a b h => by rw [← toR_ofR a, ← toR_ofR b, h]

def lineG (r : Salt) (i : ℕ) : Salt := r + (i : Salt)

theorem ofR_rAt (r : RVal) (i : ℕ) : ofR (rAt r i) = lineG (ofR r) i := by
  apply ZMod.val_injective
  rw [ofR_val, lineG, ZMod.val_add, ZMod.val_natCast, rAt, BitVec.toNat_add, ofR_val, BitVec.toNat_ofNat]

noncomputable def r0Dist : ProbComp Salt := (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

theorem probOutput_r0Dist (z : Salt) : Pr[= z | r0Dist] = ((2 : ℝ≥0∞) ^ 96)⁻¹ := by
  unfold r0Dist
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => ofR (rOfAns a) = z) = fun a : BitVec 256 => a.toNat % 2 ^ 96 = z.val ∧ True := by
    funext a
    have hr : (rOfAns a).toNat = a.toNat % 2 ^ 96 := by unfold rOfAns; rw [S2795.Red.toNat_extract, pow_zero, Nat.div_one]
    refine propext ⟨fun h => ⟨by rw [← hr, ← ofR_val, h], trivial⟩, fun h => ZMod.val_injective _ (by rw [ofR_val, hr, h.1])⟩
  have hc := S2795.Red.card_range_mul_filter (2 ^ 96) (fun x => x = z.val) (fun _ => True) (2 ^ 160)
  rw [← pow_add, S2795.Red.card_true, Finset.filter_eq', if_pos (Finset.mem_range.2 (ZMod.val_lt z)), Finset.card_singleton, one_mul] at hc
  rw [hpred, S2795.Red.probEvent_uniform_toNat 256 (fun n => n % 2 ^ 96 = z.val ∧ True), hc]
  unfold ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel.fr
  rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 96 * ((2 ^ 160 : ℕ) : ℝ≥0∞) by norm_num,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]

instance finR : Finite RVal := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h

theorem wireHMsg96_of_hMsgFrame96 {q : Query} {r : RVal} {m : Message} (h : hMsgFrame96 q = some (r, m)) : q = wireHMsg96 r m :=
  (decodeBy_spec h).2.symm

instance : Finite GoodDigest := Finite.of_equiv _ (S2769.Half.gdE).symm
section
variable (dec : BitVec 256 → Option GoodDigest)

def accB (a : BitVec 256) : Bool := (dec a).isSome
/-- Digest of a uniform accepted answer. -/
noncomputable def decDist : ProbComp GoodDigest := unifFiber (accB dec) true >>= fun a => pure ((dec a).getD default)
/-- The digest game: salts, `M_FTS` attempts, accepted answers and their digests. -/
noncomputable def decPrm : Prm Salt GoodDigest := ⟨lineG, M_FTS, r0Dist, accB dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)), decDist dec, pure false⟩

/-- **Law of one fresh answer.** -/
theorem accDist_decPrm : 𝒮[accDist (decPrm dec)] = 𝒮[dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [map_eq_bind_pure_comp, unif_fiber_split_bind (accB dec)]
  unfold accDist decPrm
  dsimp only
  apply evalSPMF_bind_congr_support; intro b hb
  rw [support_map] at hb
  obtain ⟨a0, _, rfl⟩ := hb
  cases hb0 : accB dec a0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalSPMF_bind_congr_support (unifFiber (accB dec) false) (pure ∘ dec) (fun _ => (pure none : ProbComp (Option GoodDigest))) (fun a ha => ?_)]
    · exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
    · have hf : accB dec a = false := mem_support_unifFiber (accB dec) ⟨a0, hb0⟩ ha
      unfold accB at hf
      simp only [Function.comp, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf ⊢
      rw [hf]
  · simp only [↓reduceIte, decDist, bind_assoc]
    apply evalSPMF_bind_congr_support; intro a ha
    have hf : accB dec a = true := mem_support_unifFiber (accB dec) ⟨a0, hb0⟩ ha
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
    simp only [hg, pure_bind, Function.comp, Option.getD_some]

/-- What `dec` returns at every salt and message. -/
abbrev DigTab : Type := Salt × Message → Option GoodDigest
/-- An answer for every salt, message and result. -/
abbrev FibTab : Type := (RVal × Message) × Option GoodDigest → BitVec 256

noncomputable def ST : ProbComp DigTab := tab fun _ => accDist (decPrm dec)
noncomputable def SF : ProbComp FibTab := tab fun k => unifFiber dec k.2

/-- The hash with the digest answers given by `fib` and `T`. -/
noncomputable def mergeH (g : Hash) (fib : FibTab) (T : DigTab) : Hash := fun q =>
  match hMsgFrame96 q with
  | some (r, m) => fib ((r, m), T (ofR r, m))
  | none => g q

theorem mergeH_hMsg (g : Hash) (fib : FibTab) (T : DigTab) (r : RVal) (m : Message) : mergeH g fib T (wireHMsg96 r m) = fib ((r, m), T (ofR r, m)) := by
  unfold mergeH; rw [hMsgFrame96_wireHMsg96]
theorem mergeH_other (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (h : hMsgFrame96 q = none) : mergeH g fib T q = g q := by
  unfold mergeH; rw [h]

theorem mergeH_update_N (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (hq : hMsgFrame96 q = none) (u : BitVec 256) :
    Function.update (mergeH g fib T) q u = mergeH (Function.update g q u) fib T := by
  funext x
  by_cases e : x = q
  · subst e; rw [Function.update_self, mergeH_other _ _ _ hq, Function.update_self]
  · rw [Function.update_of_ne e]; unfold mergeH
    cases hMsgFrame96 x with
    | none => dsimp only; rw [Function.update_of_ne e]
    | some a => rfl

theorem mergeH_update_H (g : Hash) (fib : FibTab) (T : DigTab) (r : RVal) (m : Message) (o : Option GoodDigest) (v : BitVec 256) :
    Function.update (mergeH g fib T) (wireHMsg96 r m) v = mergeH g (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o) := by
  funext x
  by_cases e : x = wireHMsg96 r m
  · subst e; rw [Function.update_self, mergeH_hMsg, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e]
    cases hx : hMsgFrame96 x with
    | none => rw [mergeH_other _ _ _ hx, mergeH_other _ _ _ hx]
    | some a =>
      obtain ⟨r', m'⟩ := a
      obtain rfl := wireHMsg96_of_hMsgFrame96 hx
      have hne : (r', m') ≠ (r, m) := fun h => e (by cases h; rfl)
      have hne2 : (ofR r', m') ≠ (ofR r, m) := fun h => hne (by obtain ⟨a, b⟩ := Prod.mk.inj h; rw [ofR_injective a, b])
      rw [mergeH_hMsg, mergeH_hMsg, Function.update_of_ne hne2, Function.update_of_ne fun h => hne (congrArg Prod.fst h)]

/-- The fresh answers, digest table first. -/
noncomputable def SH (D : Finset Query) : ProbComp Hash := tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => pure (mergeH (extend D ∅ g) fib T)

theorem absorbs_SH (D : Finset Query) : HashAbsorbs D (SH dec D) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : hMsgFrame96 q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    have h := absorbs_tableDraw D q hqD γ fun h => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH h fib T)
    simpa only [bind_assoc, pure_bind] using h
  | some rm =>
    obtain ⟨r, m⟩ := rm
    obtain rfl := wireHMsg96_of_hMsgFrame96 hmq
    rw [unif_fiber_split_bind dec, R97ProbBase.evalSPMF_bind_left (accDist_decPrm dec).symm]
    trans 𝒮[accDist (decPrm dec) >>= fun o => tableDraw D >>= fun g => unifFiber dec o >>= fun v => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      rw [swap2]
      apply evalSPMF_bind_congr'; intro g
      apply evalSPMF_bind_congr'; intro v
      apply evalSPMF_bind_congr'; intro fib
      apply evalSPMF_bind_congr'; intro T
      rw [mergeH_update_H _ _ _ _ _ o]
    trans 𝒮[accDist (decPrm dec) >>= fun o => tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T =>
      k (mergeH (extend D ∅ g) fib (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      apply evalSPMF_bind_congr'; intro g
      exact tab_absorb (fun k : (RVal × Message) × Option GoodDigest => unifFiber dec k.2) ((r, m), o)
        fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib (Function.update T (ofR r, m) o))
    rw [swap2]
    apply evalSPMF_bind_congr'; intro g
    rw [swap2]
    apply evalSPMF_bind_congr'; intro fib
    exact tab_absorb (fun _ : Salt × Message => accDist (decPrm dec)) (ofR r, m) fun T => k (mergeH (extend D ∅ g) fib T)

/-- **The fresh answers, drawn through the digest table.** `k` may read the hash only on `D`. -/
theorem hash_split (D : Finset Query) {γ : Type} (k : Hash → ProbComp γ) (hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) :
    𝒮[tableDraw D >>= fun g => k (extend D ∅ g)] =
      𝒮[tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH (extend D ∅ g) fib T)] := by
  have h := absorbs_unique (absorbs_tableDraw D) (absorbs_SH dec D) k hk
  unfold SH at h
  simpa only [bind_assoc, pure_bind] using h

/-- On the support the answers decode to the digest table. -/
theorem dec_fib {fib : FibTab} {T : DigTab} (hf : fib ∈ support (SF dec)) (hT : T ∈ support (ST dec)) (r : RVal) (m : Message) :
    dec (fib ((r, m), T (ofR r, m))) = T (ofR r, m) := by
  refine mem_support_unifFiber dec ?_ (mem_support_tab hf ((r, m), T (ofR r, m)))
  have h := mem_support_tab hT (ofR r, m)
  have h' : T (ofR r, m) ∈ support (dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) := by
    rw [mem_support_iff, ← probOutput_evalSPMF, ← accDist_decPrm, probOutput_evalSPMF, ← mem_support_iff]; exact h
  rw [support_map] at h'
  obtain ⟨a, _, e⟩ := h'
  exact ⟨a, e⟩

/-! ### The tables of the digest game -/

/-- First salts from the answers of the salt hash. -/
def r0Of (pm : MsgTab) : Message → Salt := fun m => ofR (rOfAns (pm m))

noncomputable def SR : ProbComp (Tabs Salt Message GoodDigest) :=
  ($ᵗ MsgTab) >>= fun pm => ST dec >>= fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => pure ⟨r0Of pm, T, Gd⟩

theorem absorbs_SR : Absorbs (decPrm dec) (SR dec) where
  r0 := by
    intro m γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    change 𝒮[r0Dist >>= _] = _
    unfold r0Dist
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp, pure_bind]
    have hupd : ∀ (pm : MsgTab) (u : BitVec 256), Function.update (r0Of pm) m (ofR (rOfAns u)) = r0Of (Function.update pm m u) := by
      intro pm u; funext m'
      by_cases e : m' = m
      · subst e; simp [r0Of]
      · simp [r0Of, Function.update_of_ne e]
    simp only [hupd]
    let _ : Fintype Message := Fintype.ofFinite _
    exact S2795.Budgets.absorb m fun pm => ST dec >>= fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => k ⟨r0Of pm, T, Gd⟩
  T := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    exact tab_absorb (fun _ => accDist (decPrm dec)) p fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => k ⟨r0Of pm, T, Gd⟩
  Gd := by
    intro p γ k
    unfold SR; simp only [bind_assoc, pure_bind]; rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    rw [swap2]
    apply evalSPMF_bind_congr'; intro T
    exact tab_absorb (fun _ => decDist dec) p fun Gd => k ⟨r0Of pm, T, Gd⟩

end

open Classical in
/-- What an answer of the message hash is worth to the signer of a key. -/
noncomputable def decKey (car : Nat → Nat) (W : CWords) (a : BitVec 256) : Option GoodDigest :=
  (decodeHMsgTarget car a).filter fun g => decide (AliveAt W g.pos)

theorem decodeHMsgTarget_iff {car : Nat → Nat} {a : BitVec 256} {g : GoodDigest} :
    decodeHMsgTarget car a = some g ↔ decodeHMsg a = some (g, car g.pos.lf3.val) := by
  unfold decodeHMsgTarget
  rcases decodeHMsg a with _ | ⟨gd, c⟩
  · simp
  · dsimp only
    split_ifs with h
    · simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun e => ⟨e, by rw [← e]; exact h⟩, fun e => e.1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
      rintro ⟨rfl, e⟩; exact h e

theorem decKey_iff {car : Nat → Nat} {W : CWords} {a : BitVec 256} {g : GoodDigest} :
    decKey car W a = some g ↔ decodeHMsgTarget car a = some g ∧ AliveAt W g.pos := by
  classical unfold decKey; rw [Option.filter_eq_some_iff, decide_eq_true_iff]

/-! ### Counting answers -/

section
variable {A : Type} [Fintype A] {f : A → Option GoodDigest} {S : Finset HTPos} {M : Nat}

/-- All accepted answers, if a digest at a usable position has its weight times `M` answers. -/
theorem card_isSome (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) : (cnt fun a => (f a).isSome = true) = wgt S * Fintype.card Choice * M := by
  let _ : Fintype GoodDigest := Fintype.ofEquiv _ S2769.Half.gdE.symm
  have _ : DecidableEq A := Classical.decEq A
  have e : (Finset.univ.filter fun a => (f a).isSome = true) =
      (Finset.univ.filter fun g : GoodDigest => g.pos ∈ S).biUnion fun g => Finset.univ.filter fun a => f a = some g := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Option.isSome_iff_exists]
    exact ⟨fun ⟨g, h⟩ => ⟨g, h2 a g h, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩
  have hd : ∀ g ∈ Finset.univ.filter fun g : GoodDigest => g.pos ∈ S, ∀ g' ∈ Finset.univ.filter fun g : GoodDigest => g.pos ∈ S, g ≠ g' →
      Disjoint (Finset.univ.filter fun a => f a = some g) (Finset.univ.filter fun a => f a = some g') := fun g _ g' _ hne =>
    Finset.disjoint_left.2 fun a h h' => hne (Option.some.inj ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2))
  have e1 : (cnt fun a => (f a).isSome = true) = ∑ g : GoodDigest, if g.pos ∈ S then g.pos.slot * M else 0 := by
    rw [cnt_eq, e, Finset.card_biUnion hd, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g.pos ∈ S
    · rw [if_pos hg, if_pos hg, ← h1 g hg, cnt_eq]
    · rw [if_neg hg, if_neg hg]
  have e2 : (∑ g : GoodDigest, if g.pos ∈ S then g.pos.slot * M else 0) = ∑ x : HTPos × Choice, if x.1 ∈ S then x.1.slot * M else 0 :=
    (S2769.Half.gdE.symm.sum_comp fun g : GoodDigest => if g.pos ∈ S then g.pos.slot * M else 0).symm
  rw [e1, e2, sum_fst (fun p => p ∈ S) fun p => p.slot * M, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul]
  unfold wgt; ring

/-- Digest of a uniform accepted answer. -/
theorem dist_of_cards [SampleableType A] (hM : 0 < M) (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) (hw : 0 < wgt S) (g : GoodDigest) :
    Pr[= g | unifFiber (fun a => (f a).isSome) true >>= fun a => pure ((f a).getD default)] =
      if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0 := by
  have hC : 0 < Fintype.card Choice := Fintype.card_pos
  have hpos : 0 < cnt fun a => (f a).isSome = true := by rw [card_isSome h1 h2]; positivity
  obtain ⟨⟨a0, ha0⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  have e : (unifFiber (fun a => (f a).isSome) true >>= fun a => pure ((f a).getD default)) =
      (fun a => (f a).getD default) <$> unifFiber (fun a => (f a).isSome) true := by rw [map_eq_bind_pure_comp]; rfl
  rw [e, probOutput_map, prob_unifFiber _ ⟨a0, ha0⟩, card_isSome h1 h2, cnt_congr (q := fun a => f a = some g) fun a => ?_]
  · by_cases hg : g.pos ∈ S
    · rw [if_pos hg, h1 g hg, Nat.cast_mul, Nat.cast_mul (wgt S * _)]
      exact ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hM.ne') (ENNReal.natCast_ne_top _)
    · have : IsEmpty {a // f a = some g} := ⟨fun a => hg (h2 a.1 g a.2)⟩
      rw [if_neg hg, cnt, Nat.card_of_isEmpty, Nat.cast_zero, ENNReal.zero_div]
  · rw [Option.isSome_iff_exists]
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ => by rw [hx, Option.getD_some] at h; rw [hx, h], fun h => ⟨⟨g, h⟩, by rw [h]; rfl⟩⟩

theorem acc_of_cards [SampleableType A] (h1 : ∀ g : GoodDigest, g.pos ∈ S → (cnt fun a => f a = some g) = g.pos.slot * M)
    (h2 : ∀ a g, f a = some g → g.pos ∈ S) :
    Pr[= true | (fun a => (f a).isSome) <$> ($ᵗ A : ProbComp A)] = ((wgt S * Fintype.card Choice * M : Nat) : ℝ≥0∞) / (Nat.card A : ℝ≥0∞) := by
  rw [probOutput_map, S2795.Red.Gen.prob_uniform]
  exact congrArg (fun n : Nat => (n : ℝ≥0∞) / (Nat.card A : ℝ≥0∞)) (card_isSome h1 h2)

end

section
variable {car : Nat → Nat} {W : CWords} {S : Finset HTPos} (hc : ∀ lf, car lf < HMSG_T) (hS : ∀ p, p ∈ S ↔ AliveAt W p)
include hc

/-- Answers for one digest: the weight of its position times `HMSG_MULT`. -/
theorem card_decKey {g : GoodDigest} (hg : AliveAt W g.pos) : (cnt fun a => decKey car W a = some g) = g.pos.slot * HMSG_MULT :=
  (cnt_congr fun a => by rw [decKey_iff, decodeHMsgTarget_iff]; exact and_iff_left hg).trans ((cnt_eq _).trans (Bud.card_decodeHMsg g (hc g.pos.lf3.val)))

include hS

/-- **The digest game of the real signer is the abstract one.** `S` is the set of usable positions, `car` the carry of the key. -/
theorem isKey_decKey : IsKey S (decPrm (decKey car W)) :=
  have h1 := fun (g : GoodDigest) (hg : g.pos ∈ S) => card_decKey hc ((hS _).1 hg)
  have h2 := fun (a : BitVec 256) (g : GoodDigest) (h : decKey car W a = some g) => (hS _).2 (decKey_iff.1 h).2
  { line := fun _ _ => rfl
    r0 := probOutput_r0Dist
    acc := (acc_of_cards h1 h2).trans (by rw [show Nat.card (BitVec 256) = 2 ^ 256 by simp, Nat.cast_pow]; rfl)
    dist := dist_of_cards (by decide +kernel) h1 h2 }

end

/-! ### The line of attempts -/

/-- First trial from `i` on, of `n`, that has a digest. -/
def firstV (D : Nat → Option GoodDigest) : Nat → Nat → Option (Nat × GoodDigest)
  | 0, _ => none
  | n + 1, i => match D i with
    | some g => some (i, g)
    | none => firstV D n (i + 1)

/-- **The signer and the abstract line stop at the same trial**, if the table holds the decoded answers. -/
theorem walk_first {P : Prm Salt GoodDigest} (m : Message) (r0 : Salt) (V : DigTab) : ∀ (n i : Nat) (κ : Salt × Message → Option (Option GoodDigest)),
    (∀ p, κ p ≠ none → V p = none) →
      ((ewalk P m r0 V n i κ).1.bind fun x => (V (x, m)).map fun g => (x, g)) = (firstV (fun i => V (P.line r0 i, m)) n i).map fun y => (P.line r0 y.1, y.2)
  | 0, _, _, _ => rfl
  | n + 1, i, κ, hκ => by
    simp only [ewalk, firstV]
    cases hv : V (P.line r0 i, m) with
    | some g =>
      have hc : κ (P.line r0 i, m) = none := by by_contra h; rw [hκ _ h] at hv; cases hv
      simp only [hc, hv, Option.bind_some, Option.map_some]
    | none =>
      cases hc : κ (P.line r0 i, m) with
      | some a => exact walk_first m r0 V n (i + 1) κ hκ
      | none =>
        refine walk_first m r0 V n (i + 1) _ fun p hp => ?_
        by_cases e : p = (P.line r0 i, m)
        · subst e; exact hv
        · rw [Function.update_of_ne e] at hp; exact hκ p hp


end ShrincsGolfCandidate.S2769.Red.PkJ
