import ShrincsGolfCandidate.S2795.RedProjEagerInv
import ShrincsGolfCandidate.S2795.RedOverLaw
set_option debug.skipKernelTC true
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
noncomputable def allOf (α : Type) [Finite α] : List α := (Fintype.ofFinite α).elems.toList
theorem allOf_nodup (α : Type) [Finite α] : (allOf α).Nodup := Finset.nodup_toList _
theorem mem_allOf {α : Type} [Finite α] (x : α) : x ∈ allOf α := Finset.mem_toList.2 ((Fintype.ofFinite α).complete x)
noncomputable def tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) : ProbComp (α → β) := sampleFnD (allOf α) default m
theorem tab_absorb {α β γ : Type} [Finite α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) (a : α) (k : (α → β) → ProbComp γ) :
    𝒮[m a >>= fun v => tab m >>= fun f => k (Function.update f a v)] = 𝒮[tab m >>= k] :=
  sampleFnD_absorb _ (allOf_nodup α) _ m a (mem_allOf a) k
theorem mem_support_tab {α β : Type} [Finite α] [DecidableEq α] [Inhabited β] {m : α → ProbComp β} {f : α → β} (h : f ∈ support (tab m)) (x : α) :
    f x ∈ support (m x) := mem_support_sampleFnD _ _ m h x (mem_allOf x)
theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] := evalSPMF_bind_bind_swap A B f
def HashAbsorbs (D : Finset Query) (SH : ProbComp Hash) : Prop :=
  ∀ q ∈ D, ∀ (γ : Type) (k : Hash → ProbComp γ),
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => SH >>= fun h => k (Function.update h q u)] =
      𝒮[SH >>= k]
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
theorem absorbs_tableDraw (D : Finset Query) : HashAbsorbs D (tableDraw D >>= fun g => pure (extend D ∅ g)) := fun q hq γ k => by
  classical
  simp only [bind_assoc, pure_bind, extend_empty_update D _ q hq]
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  exact Budgets.absorb (⟨q, hq⟩ : D) fun g => k (extend D ∅ g)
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
instance : NeZero (2 ^ 97 : ℕ) := ⟨by norm_num⟩
def toR (z : Salt) : RVal := BitVec.ofNat R_BITS z.val
def ofR (r : RVal) : Salt := (r.toNat : Salt)
def lineG (r : Salt) (i : ℕ) : Salt := r + (i : Salt)
noncomputable def r0Dist : ProbComp Salt := (fun a : BitVec 256 => ofR (rOfAns a)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))
instance : Finite GoodDigest := Finite.of_equiv _ (Half.gdE).symm
instance finMsg : Finite Message := finite_bitVec256
instance finR : Finite RVal := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h
section
variable (dec : BitVec 256 → Option GoodDigest)
def accB (a : BitVec 256) : Bool := (dec a).isSome
noncomputable def decDist : ProbComp GoodDigest := unifFiber (accB dec) true >>= fun a => pure ((dec a).getD default)
noncomputable def decPrm : Prm Salt GoodDigest := ⟨lineG, M_FTS, r0Dist, accB dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)), decDist dec, pure false⟩
abbrev DigTab : Type := Salt × Message → Option GoodDigest
abbrev FibTab : Type := (RVal × Message) × Option GoodDigest → BitVec 256
noncomputable def ST : ProbComp DigTab := tab fun _ => accDist (decPrm dec)
noncomputable def SF : ProbComp FibTab := tab fun k => unifFiber dec k.2
noncomputable def mergeH (g : Hash) (fib : FibTab) (T : DigTab) : Hash := fun q =>
  match hMsgFrame q with
  | some (r, m) => fib ((r, m), T (ofR r, m))
  | none => g q
noncomputable def SH (D : Finset Query) : ProbComp Hash := tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T => pure (mergeH (extend D ∅ g) fib T)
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
