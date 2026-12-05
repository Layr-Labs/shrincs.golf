import ShrincsGolfCandidate.Bgs4.Ext2899.BlindProjHGen2899

/-!
# EXT-15C-H · `BlindProjHFam2899.lean`: the path-rejection family `Pfam ω` and the split hash sampler

* `decFam ω a`: one `H_msg` answer seen through the planted secrets `ω`: the decoded digest if `decodeHMsg` accepts
  **and** all four planted `H_wots` searches succeed at its position (EXT-15B's `prSearch` acceptance), else `none`.
* `Pfam ω := prm2899 (accF ω) (distF ω)`: R97 with exactly this acceptance; `accDist_Pfam`: its fresh answer law is
  `decFam ω <$> uniform`.
* `SH D ω`: a hash table built from a non-`H_msg` table `gN`, fibers `fib` and the R97 table `T`
  (`mergeH gN fib T`); `hashAbsorbs_SH`: it absorbs a fresh uniform answer at every point of `D`, so by
  `shared_eager_abs` it can replace the lazy oracle.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.CarryCodebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899
open ShrincsGolfCandidate.Bgs4.Ext2899.BB2899
open ShrincsGolfCandidate.Bgs4.Ext2899.ProjHGen
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager (accDist)
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 65536
set_option linter.constructorNameAsVariable false
attribute [local irreducible] footprint tableDraw extend

abbrev Sec : Type := FullSecrets M_FTS M_WOTS

/-! ### 1. Planted acceptance and the family -/

/-- All four planted `H_wots` searches succeed at the digest's position. -/
noncomputable def accOK (ω : Sec) (gd : GoodDigest) : Bool := by
  classical
  exact decide (∀ l : Fin D_LAYERS, (plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩).isSome = true)

theorem plantedSig_isSome_eq (ω : Sec) (msg : Message) (j : Nat) (gd : GoodDigest) :
    (plantedSig ω msg j gd).isSome = accOK ω gd := by
  classical
  unfold accOK
  by_cases h : ∀ l : Fin D_LAYERS, (plantedWots ω l ⟨gd.pos.toNat, gd.pos.isLt⟩).isSome = true
  · rw [decide_eq_true h]; exact (plantedSig_isSome_iff ω msg j gd).mpr h
  · rw [decide_eq_false h]
    cases hs : (plantedSig ω msg j gd).isSome
    · rfl
    · exact absurd ((plantedSig_isSome_iff ω msg j gd).mp hs) h

/-- One `H_msg` answer through the planted secrets (`2,889 B` generalized carry): accepted digest, or `none` (decode or path rejection). -/
noncomputable def decFam (ω : Sec) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsgFor (l3Auth1ModV ω.v) a with
  | none => none
  | some gd => if accOK ω gd = true then some gd else none

noncomputable def accF (ω : Sec) (a : BitVec 256) : Bool := (decFam ω a).isSome

noncomputable def distF (ω : Sec) : ProbComp GoodDigest :=
  unifFiber (accF ω) true >>= fun a =>
    match decFam ω a with
    | some g => pure g
    | none => distGD

/-- **The per-key family**: R97 with the planted path-rejection acceptance. -/
noncomputable def Pfam (ω : Sec) : Prm G97 GoodDigest :=
  prm2899 (accF ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))) (distF ω)

theorem mem_support_unifFiber {α β : Type} [Fintype α] [DecidableEq β] [SampleableType α] (f : α → β)
    {b : β} (hb : ∃ a', f a' = b) {a : α} (ha : a ∈ support (unifFiber f b)) : f a = b := by
  classical
  unfold unifFiber at ha
  rw [dif_pos hb] at ha
  rw [support_map] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

theorem accDist_Pfam (ω : Sec) :
    𝒮[accDist (Pfam ω)] = 𝒮[decFam ω <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  rw [map_eq_bind_pure_comp, unif_fiber_split_bind (accF ω)]
  unfold accDist Pfam prm2899
  dsimp only
  apply evalSPMF_bind_congr_support; intro b hb
  rw [support_map] at hb
  obtain ⟨a0, _, rfl⟩ := hb
  cases hb0 : accF ω a0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalSPMF_bind_congr_support (unifFiber (accF ω) false) (pure ∘ decFam ω)
      (fun _ => (pure none : ProbComp (Option GoodDigest))) (fun a ha => ?_)]
    · exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (by simp) _).symm
    · have hf : accF ω a = false := by
        unfold unifFiber at ha; rw [dif_pos ⟨a0, hb0⟩, support_map] at ha
        obtain ⟨x, _, rfl⟩ := ha; exact x.2
      unfold accF at hf
      simp only [Function.comp, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hf ⊢
      rw [hf]
  · simp only [↓reduceIte, distF, bind_assoc]
    apply evalSPMF_bind_congr_support; intro a ha
    have hf : accF ω a = true := by
      unfold unifFiber at ha; rw [dif_pos ⟨a0, hb0⟩, support_map] at ha
      obtain ⟨x, _, rfl⟩ := ha; exact x.2
    unfold accF at hf
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hf
    simp only [hg, pure_bind, Function.comp]

/-! ### 2. The split hash sampler -/

noncomputable def gd0 : GoodDigest := Classical.arbitrary GoodDigest

noncomputable def listN (D : Finset Query) : List Query := by
  classical exact (D.filter fun q => hMsgFrame q = none).toList

theorem exists_list_all (α : Type) [Fintype α] : ∃ L : List α, L.Nodup ∧ ∀ x, x ∈ L :=
  ⟨Finset.univ.toList, Finset.nodup_toList _, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

noncomputable def listF : List ((RVal × Message) × Option GoodDigest) :=
  (exists_list_all ((RVal × Message) × Option GoodDigest)).choose
noncomputable def listT : List (G97 × Message) := (exists_list_all (G97 × Message)).choose

theorem listN_nodup (D : Finset Query) : (listN D).Nodup := by
  classical unfold listN; exact Finset.nodup_toList _
theorem mem_listN {D : Finset Query} {q : Query} (hq : q ∈ D) (hn : hMsgFrame q = none) : q ∈ listN D := by
  classical unfold listN; exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hq, hn⟩)
theorem listF_nodup : listF.Nodup := (exists_list_all ((RVal × Message) × Option GoodDigest)).choose_spec.1
theorem mem_listF (k : (RVal × Message) × Option GoodDigest) : k ∈ listF :=
  (exists_list_all ((RVal × Message) × Option GoodDigest)).choose_spec.2 k
theorem listT_nodup : listT.Nodup := (exists_list_all (G97 × Message)).choose_spec.1
theorem mem_listT (p : G97 × Message) : p ∈ listT := (exists_list_all (G97 × Message)).choose_spec.2 p

attribute [irreducible] listN listF listT

/-- The non-`H_msg` table. -/
noncomputable def SN (D : Finset Query) : ProbComp (Query → BitVec 256) :=
  sampleFn (listN D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256))

/-- The residual fibers: `fib (k, o)` is a uniform answer whose `decFam` is `o`. -/
noncomputable def SF (ω : Sec) : ProbComp ((RVal × Message) × Option GoodDigest → BitVec 256) :=
  sampleFnD listF 0 (fun k => unifFiber (decFam ω) k.2)

/-- The R97 table of decoded answers. -/
noncomputable def ST (ω : Sec) : ProbComp (G97 × Message → Option GoodDigest) :=
  sampleFn listT none (accDist (Pfam ω))

/-- The hash table assembled from the three parts. -/
noncomputable def mergeH (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) : Hash := fun q =>
  match hMsgFrame q with
  | some (r, m) => fib ((r, m), T (ofR r, m))
  | none => gN q

noncomputable def SH (D : Finset Query) (ω : Sec) : ProbComp Hash :=
  SN D >>= fun gN => SF ω >>= fun fib => ST ω >>= fun T => pure (mergeH gN fib T)


theorem mergeH_apply (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (q : Query) :
    mergeH gN fib T q = match hMsgFrame q with
      | some (r, m) => fib ((r, m), T (ofR r, m))
      | none => gN q := rfl

theorem mergeH_update_N (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) {q : Query} (hq : hMsgFrame q = none) (u : BitVec 256) :
    Function.update (mergeH gN fib T) q u = mergeH (Function.update gN q u) fib T := by
  funext q'
  by_cases e : q' = q
  · subst e
    rw [Function.update_self, mergeH_apply, hq, Function.update_self]
  · rw [Function.update_of_ne e, mergeH_apply, mergeH_apply]
    cases hmq : hMsgFrame q' with
    | none => rw [Function.update_of_ne e]
    | some rm => rfl

theorem ofR_injective : Function.Injective ofR := fun a b h => by
  rw [← toR_ofR a, ← toR_ofR b, h]

theorem mergeH_update_H (gN : Query → BitVec 256) (fib : (RVal × Message) × Option GoodDigest → BitVec 256)
    (T : G97 × Message → Option GoodDigest) (r : RVal) (m : Message) (o : Option GoodDigest) (v : BitVec 256) :
    Function.update (mergeH gN fib T) (wireHMsg r m) v =
      mergeH gN (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o) := by
  funext q'
  by_cases e : q' = wireHMsg r m
  · subst e
    rw [Function.update_self, mergeH_apply, hMsgFrame_wireHMsg]
    dsimp only
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne e, mergeH_apply, mergeH_apply]
    cases hmq : hMsgFrame q' with
    | none => rfl
    | some rm =>
      obtain ⟨r', m'⟩ := rm
      have hq' := wireHMsg_of_hMsgFrame hmq
      have hne : (r', m') ≠ (r, m) := by
        intro h
        have h1 : r' = r := congrArg Prod.fst h
        have h2 : m' = m := congrArg Prod.snd h
        exact e (by rw [hq', h1, h2])
      have hne2 : (ofR r', m') ≠ (ofR r, m) := by
        intro h
        have h1 : ofR r' = ofR r := congrArg Prod.fst h
        have h2 : m' = m := congrArg Prod.snd h
        exact hne (by rw [ofR_injective h1, h2])
      dsimp only
      rw [Function.update_of_ne hne2, Function.update_of_ne (fun h => hne (congrArg Prod.fst h))]

theorem swap2 {α β γ : Type} (A : ProbComp α) (B : ProbComp β) (f : α → β → ProbComp γ) :
    𝒮[A >>= fun a => B >>= fun b => f a b] = 𝒮[B >>= fun b => A >>= fun a => f a b] :=
  evalSPMF_bind_bind_swap A B f

/-- **`SH` absorbs a fresh uniform answer at every point of `D` that holds every `H_msg` point.** -/
theorem hashAbsorbs_SH (D : Finset Query) (ω : Sec) : HashAbsorbs D (SH D ω) := by
  intro q hqD γ k
  unfold SH
  simp only [bind_assoc, pure_bind]
  cases hmq : hMsgFrame q with
  | none =>
    simp only [mergeH_update_N _ _ _ hmq]
    exact sampleFn_update_absorb (listN D) (listN_nodup D) 0 _ (by simp) q (mem_listN hqD hmq)
      (fun gN => SF ω >>= fun fib => ST ω >>= fun T => k (mergeH gN fib T))
  | some rm =>
    obtain ⟨r, m⟩ := rm
    have hq := wireHMsg_of_hMsgFrame hmq
    subst hq
    -- split the fresh answer into its decoded value and a fiber point
    rw [unif_fiber_split_bind (decFam ω)]
    rw [R97ProbBase.evalSPMF_bind_left (accDist_Pfam ω).symm]
    trans 𝒮[accDist (Pfam ω) >>= fun o => SN D >>= fun gN => unifFiber (decFam ω) o >>= fun v =>
        SF ω >>= fun fib => ST ω >>= fun T =>
          k (mergeH gN (Function.update fib ((r, m), o) v) (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      rw [swap2]
      apply evalSPMF_bind_congr'; intro gN
      apply evalSPMF_bind_congr'; intro v
      apply evalSPMF_bind_congr'; intro fib
      apply evalSPMF_bind_congr'; intro T
      rw [mergeH_update_H]
    trans 𝒮[accDist (Pfam ω) >>= fun o => SN D >>= fun gN => SF ω >>= fun fib => ST ω >>= fun T =>
        k (mergeH gN fib (Function.update T (ofR r, m) o))]
    · apply evalSPMF_bind_congr'; intro o
      apply evalSPMF_bind_congr'; intro gN
      exact sampleFnD_absorb listF listF_nodup 0 (fun k => unifFiber (decFam ω) k.2) ((r, m), o)
        (mem_listF _) (fun fib => ST ω >>= fun T => k (mergeH gN fib (Function.update T (ofR r, m) o)))
    rw [swap2]
    apply evalSPMF_bind_congr'; intro gN
    rw [swap2]
    apply evalSPMF_bind_congr'; intro fib
    exact sampleFn_update_absorb listT listT_nodup none (accDist (Pfam ω)) (by simp) (ofR r, m) (mem_listT _)
      (fun T => k (mergeH gN fib T))


/-! ### 3. The R97 table sampler -/

open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager (Tabs Absorbs) in
/-- The R97 tables of one mixture point: `R₀` from the `PRF_msg` secrets, the decoded `H_msg` table, honest digests. -/
noncomputable def SR (D : Finset Query) (ω : Sec) : ProbComp (Tabs G97 Message GoodDigest) :=
  sampleFn (listMsg D) 0 ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun pm =>
    ST ω >>= fun T => sampleFn listT gd0 (distF ω) >>= fun Gd =>
      pure ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩

open ShrincsGolfCandidate.Bgs4.Ext2899.R97.Eager (Tabs Absorbs) in
theorem absorbs_SR (D : Finset Query) (ω : Sec) (hD : ∀ m, m ∈ listMsg D) : Absorbs (Pfam ω) (SR D ω) where
  r0 := by
    intro m γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    have hr0 : (Pfam ω).r0Dist = r0Dist := rfl
    rw [hr0, ← R97ProbBase.evalSPMF_bind_left r0_scheme_law, map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp, pure_bind]
    have hupd : ∀ (pm : Message → BitVec 256) (u : BitVec 256),
        Function.update (fun m' => ofR (rOfAns (pm m'))) m (ofR (rOfAns u)) =
          fun m' => ofR (rOfAns (Function.update pm m u m')) := by
      intro pm u; funext m'
      by_cases e : m' = m
      · subst e; simp
      · simp [Function.update_of_ne e]
    simp only [hupd]
    exact sampleFn_update_absorb (listMsg D) (listMsg_nodup D) 0 _ (by simp) m (hD m)
      (fun pm => ST ω >>= fun T => sampleFn listT gd0 (distF ω) >>= fun Gd =>
        k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)
  T := by
    intro p γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    exact sampleFn_update_absorb listT listT_nodup none (accDist (Pfam ω)) (by simp) p (mem_listT p)
      (fun T => sampleFn listT gd0 (distF ω) >>= fun Gd => k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)
  Gd := by
    intro p γ k
    unfold SR
    simp only [bind_assoc, pure_bind]
    rw [swap2]
    apply evalSPMF_bind_congr'; intro pm
    rw [swap2]
    apply evalSPMF_bind_congr'; intro T
    exact sampleFn_update_absorb listT listT_nodup gd0 (distF ω) (by simp) p (mem_listT p)
      (fun Gd => k ⟨fun m => ofR (rOfAns (pm m)), T, Gd⟩)

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindSim2899.ProjH
