import ShrincsGolfCandidate.S2795.RedProjEagerInv
import ShrincsGolfCandidate.S2795.RedOverLaw
import ShrincsGolfCandidate.S2795.Security

/-!
# Projection: tables of the digest hash (`RedProjGen.lean`)

Any decoder `dec` of one answer of the digest hash gives a digest game `decPrm dec`: an answer is accepted if `dec` returns a digest.
`hash_split` draws the table of fresh answers in another order: first what `dec` returns at every salt and message, then the answers in
those classes. `absorbs_SR`: the first part is the table of the digest game. Salts are 97 bits: `Salt = ZMod (2 ^ 97)` against
`RVal = BitVec 97`.
-/

namespace ShrincsGolfCandidate.S2795.Security

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler extend_update)
open scoped ENNReal

set_option exponentiation.threshold 1000

namespace Proj

/-! ### Tables with independent entries -/

theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, 𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_bind_eq_tsum]
  apply tsum_congr; intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF, h x hx, probOutput_evalSPMF]
  · have hz : Pr[= x | mx] = 0 := probOutput_eq_zero mx x hx
    rw [hz, zero_mul, zero_mul]

def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) : ProbComp (α → β) :=
  match L with
  | [] => pure (fun _ => dflt)
  | a :: rest => do
      let v ← m a
      let f ← sampleFnD rest dflt m
      return Function.update f a v

theorem sampleFnD_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFnD L dflt m] =
      𝒮[m a >>= fun v => sampleFnD (L.erase a) dflt m >>= fun f => pure (Function.update f a v)] := by
  induction L with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨_, hndRest⟩
    by_cases hax : a = x
    · subst hax; simp [sampleFnD, List.erase_cons_head]
    · have haRest : a ∈ rest := by
        rcases List.mem_cons.mp ha with rfl | hr
        · exact absurd rfl hax
        · exact hr
      have herase : (x :: rest).erase a = x :: rest.erase a := List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFnD, bind_assoc, pure_bind]
      trans 𝒮[m x >>= fun vx => m a >>= fun va => sampleFnD (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc, pure_bind] using
          R97ProbBase.evalSPMF_bind_left (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]

theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => sampleFnD L dflt m >>= fun f => k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) k]
  simp only [bind_assoc, pure_bind]
  trans 𝒮[m a >>= fun v => m a >>= fun v0 => sampleFnD (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc, pure_bind] using
      R97ProbBase.evalSPMF_bind_left (sampleFnD_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β), Function.update (Function.update f a v0) a v = Function.update f a v :=
      fun v0 f => Function.update_idem (f := f) (a := a) v0 v
    simp_rw [hupd]
    exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (m a) (by simp) _

/-! ### 2. `shared_eager` for any absorbing hash sampler -/

theorem mem_support_sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) {f : α → β}
    (hf : f ∈ support (sampleFnD L dflt m)) : ∀ x ∈ L, f x ∈ support (m x) := by
  induction L generalizing f with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [sampleFnD, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hf
    obtain ⟨v, hv, g, hg, rfl⟩ := hf
    intro x hx
    by_cases e : x = a
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact ih hg x ((List.mem_cons.1 hx).resolve_left e)

/-- Every element of a finite type. -/
noncomputable def allOf (α : Type) [Finite α] : List α := (Fintype.ofFinite α).elems.toList
theorem allOf_nodup (α : Type) [Finite α] : (allOf α).Nodup := Finset.nodup_toList _
theorem mem_allOf {α : Type} [Finite α] (x : α) : x ∈ allOf α := Finset.mem_toList.2 ((Fintype.ofFinite α).complete x)

/-- A table with independent entries; entry `a` has the law `m a`. -/
noncomputable def tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) : ProbComp (α → β) := sampleFnD (allOf α) default m

theorem tab_absorb {α β γ : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) (a : α) (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => tab m >>= fun f => k (Function.update f a v)] = 𝒮[tab m >>= k] :=
  sampleFnD_absorb _ (allOf_nodup α) _ m a (mem_allOf a) k

theorem mem_support_tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] {m : α → ProbComp β} {f : α → β} (h : f ∈ support (tab m)) (x : α) :
    f x ∈ support (m x) := mem_support_sampleFnD _ _ m h x (mem_allOf x)

/-! ### Laws on hash functions that absorb fresh answers -/

theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] := evalSPMF_bind_bind_swap A B f

def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]

/-- **Two absorbing laws agree** for whoever reads the hash only on `D`. -/
theorem absorbs_unique {D : Finset Query} {S S' : ProbComp Hash} (hS : HashAbsorbs D S) (hS' : HashAbsorbs D S') {γ : Type} (k : Hash → ProbComp γ)
    (hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) : 𝒮[S >>= k] = 𝒮[S' >>= k] := by
  classical
  suffices H : ∀ E : Finset Query, E ⊆ D → ∀ k : Hash → ProbComp γ, (∀ h h' : Hash, (∀ q ∈ E, h q = h' q) → 𝒮[k h] = 𝒮[k h']) → 𝒮[S >>= k] = 𝒮[S' >>= k] from
    H D subset_rfl k hk
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ k hk
    have e : ∀ T : ProbComp Hash, 𝒮[T >>= k] = 𝒮[k fun _ => 0] := fun T =>
      (evalSPMF_bind_congr' T fun h => hk h (fun _ => 0) fun q hq => absurd hq (Finset.notMem_empty q)).trans
        (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero T (by simp) _)
    rw [e, e]
  | insert q E _ ih =>
    intro hE k hk
    have hq := hE (Finset.mem_insert_self q E)
    rw [← hS q hq γ k, ← hS' q hq γ k]
    refine evalSPMF_bind_congr' _ fun u => ih (fun x hx => hE (Finset.mem_insert_of_mem hx)) _ fun h h' hh => hk _ _ fun x hx => ?_
    by_cases e : x = q
    · subst e; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hh x ((Finset.mem_insert.1 hx).resolve_left e)

theorem extend_empty_update (D : Finset Query) (g : D → BitVec 256) (q : Query) (hq : q ∈ D) (v : BitVec 256) :
    Function.update (extend D ∅ g) q v = extend D ∅ (Function.update g ⟨q, hq⟩ v) := by
  funext r
  by_cases e : r = q
  · subst e; simp [extend, hq]
  · have : ∀ hr : r ∈ D, (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun hr h => e (congrArg Subtype.val h)
    rw [Function.update_of_ne e]
    by_cases hr : r ∈ D
    · simp [extend, hr, Function.update_of_ne (this hr)]
    · simp [extend, hr]

/-- A random table on `D` absorbs fresh answers. -/
theorem absorbs_tableDraw (D : Finset Query) : HashAbsorbs D (tableDraw D >>= fun g => pure (extend D ∅ g)) := fun q hq γ k => by
  classical
  simp only [bind_assoc, pure_bind, extend_empty_update D _ q hq]
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  exact Budgets.absorb (⟨q, hq⟩ : D) fun g => k (extend D ∅ g)

/-! ### Uniform answers with a given result -/

noncomputable def unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) (b : β) :
    ProbComp α := by
  classical
  exact if h : ∃ a, f a = b then
    haveI : Nonempty {a // f a = b} := ⟨⟨h.choose, h.choose_spec⟩⟩
    Subtype.val <$> @uniformSample {a // f a = b} (SampleableType.ofFintype {a // f a = b})
  else ($ᵗ α : ProbComp α)

theorem probOutput_unifFiber_self {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (a : α) : Pr[= a | unifFiber f (f a)] = ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞)⁻¹ := by
  classical
  unfold unifFiber
  have h : ∃ a', f a' = f a := ⟨a, rfl⟩
  rw [dif_pos h]
  have : Nonempty {a' // f a' = f a} := ⟨⟨a, rfl⟩⟩
  have hinj := probOutput_map_injective
    (@uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a}))
    (Subtype.val_injective) (⟨a, rfl⟩ : {a' // f a' = f a})
  refine hinj.trans ?_
  rw [@probOutput_uniformSample {a' // f a' = f a} (SampleableType.ofFintype {a' // f a' = f a})]
  congr 2; rw [Fintype.card_subtype]

theorem probOutput_unifFiber_ne {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {a : α} {b : β} (hb : ∃ a', f a' = b) (hne : f a ≠ b) : Pr[= a | unifFiber f b] = 0 := by
  classical
  unfold unifFiber
  rw [dif_pos hb, probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]; rintro rfl; exact hne x.2

theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := by
  classical
  unfold unifFiber at ha
  rw [dif_pos hb, support_map] at ha
  obtain ⟨x, _, rfl⟩ := ha; exact x.2

theorem unif_fiber_split {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) :
    𝒮[($ᵗ α : ProbComp α)] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= unifFiber f] := by
  classical
  apply evalSPMF_ext; intro a
  rw [probOutput_bind_eq_tsum, tsum_eq_single (f a)]
  · rw [probOutput_unifFiber_self, probOutput_map, probEvent_uniformSample, probOutput_uniformSample]
    have hF : ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞) ≠ 0 := by
      have : 0 < (Finset.univ.filter fun a' => f a' = f a).card := Finset.card_pos.mpr ⟨a, by simp⟩
      exact_mod_cast this.ne'
    rw [div_eq_mul_inv, mul_comm ((Finset.univ.filter fun a' => f a' = f a).card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hF (ENNReal.natCast_ne_top _), mul_one]
  · intro b hb
    by_cases hex : ∃ a', f a' = b
    · rw [probOutput_unifFiber_ne f hex (Ne.symm hb), mul_zero]
    · rw [probOutput_map_eq_tsum_ite]
      have : ∀ x : α, (if b = f x then Pr[= x | ($ᵗ α : ProbComp α)] else 0) = 0 := by
        intro x; rw [if_neg]; rintro rfl; exact hex ⟨x, rfl⟩
      simp only [this, tsum_zero, zero_mul]

theorem unif_fiber_split_bind {α β γ : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    (k : α → ProbComp γ) :
    𝒮[($ᵗ α : ProbComp α) >>= k] = 𝒮[(f <$> ($ᵗ α : ProbComp α)) >>= fun b => unifFiber f b >>= k] := by
  rw [R97ProbBase.evalSPMF_bind_left (unif_fiber_split f) k, bind_assoc]

open Classical in
theorem probEvent_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β) {b : β} (hb : ∃ a, f a = b) (E : α → Prop) :
    Pr[E | unifFiber f b] = ((Finset.univ.filter fun a => f a = b ∧ E a).card : ℝ≥0∞) / (Finset.univ.filter fun a => f a = b).card := by
  rw [probEvent_eq_tsum_ite, tsum_fintype, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter E) fun a => f a = b]
  rw [Finset.sum_congr rfl (g := fun _ => ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞)⁻¹) fun a ha => ?_,
    Finset.sum_eq_zero (s := (Finset.univ.filter E).filter fun a => ¬ f a = b) fun a ha => probOutput_unifFiber_ne f hb (Finset.mem_filter.1 ha).2,
    add_zero, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, Finset.filter_filter]
  · congr 3; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  · obtain rfl := (Finset.mem_filter.1 ha).2; exact probOutput_unifFiber_self f a

attribute [irreducible] unifFiber

/-! ### Salts -/

instance : NeZero (2 ^ 97 : ℕ) := ⟨by norm_num⟩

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

/-- **The line of attempts**: the signer's salt `i` is the point `i` of the abstract line. -/
theorem ofR_rAt (r : RVal) (i : ℕ) : ofR (rAt r i) = lineG (ofR r) i := by
  apply ZMod.val_injective
  rw [ofR_val, lineG, ZMod.val_add, ZMod.val_natCast, rAt, BitVec.toNat_add, ofR_val, BitVec.toNat_ofNat]

/-- The first salt of a message, from its answer of the salt hash. -/
noncomputable def r0Dist : ProbComp Salt := (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

/-- **First salts are uniform on 97 bits.** -/
theorem probOutput_r0Dist (z : Salt) : Pr[= z | r0Dist] = ((2 : ℝ≥0∞) ^ 97)⁻¹ := by
  unfold r0Dist
  rw [probOutput_map]
  have hpred : (fun a : BitVec 256 => ofR (rOfAns a) = z) = fun a : BitVec 256 => a.toNat % 2 ^ 97 = z.val ∧ True := by
    funext a
    have hr : (rOfAns a).toNat = a.toNat % 2 ^ 97 := by unfold rOfAns; rw [toNat_extract, pow_zero, Nat.div_one]
    refine propext ⟨fun h => ⟨by rw [← hr, ← ofR_val, h], trivial⟩, fun h => ZMod.val_injective _ (by rw [ofR_val, hr, h.1])⟩
  have hc := card_range_mul_filter (2 ^ 97) (fun x => x = z.val) (fun _ => True) (2 ^ 159)
  rw [← pow_add, card_true, Finset.filter_eq', if_pos (Finset.mem_range.2 (ZMod.val_lt z)), Finset.card_singleton, one_mul] at hc
  rw [hpred, probEvent_uniform_toNat 256 (fun n => n % 2 ^ 97 = z.val ∧ True), hc]
  unfold ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel.fr
  rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 97 * ((2 ^ 159 : ℕ) : ℝ≥0∞) by norm_num,
    ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), mul_one]

/-! ### The digest game of a decoder -/

instance : Finite GoodDigest := Finite.of_equiv _ (Half.gdE).symm
instance finMsg : Finite Message := finite_bitVec256
instance finR : Finite RVal := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h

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
  match hMsgFrame q with
  | some (r, m) => fib ((r, m), T (ofR r, m))
  | none => g q

theorem mergeH_hMsg (g : Hash) (fib : FibTab) (T : DigTab) (r : RVal) (m : Message) : mergeH g fib T (wireHMsg r m) = fib ((r, m), T (ofR r, m)) := by
  unfold mergeH; rw [hMsgFrame_wireHMsg]
theorem mergeH_other (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (h : hMsgFrame q = none) : mergeH g fib T q = g q := by
  unfold mergeH; rw [h]

theorem mergeH_update_N (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (hq : hMsgFrame q = none) (u : BitVec 256) :
    Function.update (mergeH g fib T) q u = mergeH (Function.update g q u) fib T := by
  funext x
  by_cases e : x = q
  · subst e; rw [Function.update_self, mergeH_other _ _ _ hq, Function.update_self]
  · rw [Function.update_of_ne e]; unfold mergeH
    cases hMsgFrame x with
    | none => dsimp only; rw [Function.update_of_ne e]
    | some a => rfl

theorem mergeH_update_H (g : Hash) (fib : FibTab) (T : DigTab) (r : RVal) (m : Message) (o : Option GoodDigest) (v : BitVec 256) :
    Function.update (mergeH g fib T) (wireHMsg r m) v = mergeH g (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o) := by
  funext x
  by_cases e : x = wireHMsg r m
  · subst e; rw [Function.update_self, mergeH_hMsg, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e]
    cases hx : hMsgFrame x with
    | none => rw [mergeH_other _ _ _ hx, mergeH_other _ _ _ hx]
    | some a =>
      obtain ⟨r', m'⟩ := a
      obtain rfl := wireHMsg_of_hMsgFrame hx
      have hne : (r', m') ≠ (r, m) := fun h => e (by cases h; rfl)
      have hne2 : (ofR r', m') ≠ (ofR r, m) := fun h => hne (by obtain ⟨a, b⟩ := Prod.mk.inj h; rw [ofR_injective a, b])
      rw [mergeH_hMsg, mergeH_hMsg, Function.update_of_ne hne2, Function.update_of_ne fun h => hne (congrArg Prod.fst h)]

/-- The fresh answers, digest table first. -/
noncomputable def SH (D : Finset Query) : ProbComp Hash := tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => pure (mergeH (extend D ∅ g) fib T)

theorem absorbs_SH (D : Finset Query) : HashAbsorbs D (SH dec D) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : hMsgFrame q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    have h := absorbs_tableDraw D q hqD γ fun h => SF dec >>= fun fib => ST dec >>= fun T => k (mergeH h fib T)
    simpa only [bind_assoc, pure_bind] using h
  | some rm =>
    obtain ⟨r, m⟩ := rm
    obtain rfl := wireHMsg_of_hMsgFrame hmq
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
    exact Budgets.absorb m fun pm => ST dec >>= fun T => tab (fun _ : Salt × Message => decDist dec) >>= fun Gd => k ⟨r0Of pm, T, Gd⟩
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

end Proj

end ShrincsGolfCandidate.S2795.Security
