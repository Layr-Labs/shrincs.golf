/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

Gap (i) of the plan, CLOSED here: the contract's oracle domain `Query` is infinite, the retry-loop
lemmas of `BigRung/Grind` need a finite uniform table.

`table_model` (proved): a program over the contract's lazily sampled oracle has the law of the same
program evaluated against a uniform table on ANY finite set `D` of inputs that contains every input the
program can ask on any branch (zero outside `D`, where the program never looks). Because `D` may be
enlarged at will, the statements about searches ask for their own inputs to be in `D`
(`oneBlockQueries`), and no statement has to describe the program's footprint.

The proof is the induction of the reference certificate's `ShrincsSecurityFiniteTable.shared_eager`
(programs over coins and hash; its table is private to that module, so it cannot be cited), with the
coin case removed.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Spec
import VCVio.EvalDist.Expectation

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

/-- A uniform table on a finite set of oracle inputs. -/
abbrev Table (D : Finset Query) : Type := ↥D → BitVec 256

/-- The hash function a table defines: the table on `D`, zero elsewhere. -/
def tableHash (D : Finset Query) (g : Table D) : Hash :=
  fun q => if h : q ∈ D then g ⟨q, h⟩ else 0

/-- Sampling a uniform table. -/
noncomputable def sampleTable (D : Finset Query) : ProbComp (Table D) := $ᵗ (Table D)

/-- The program, run against the contract's lazy random oracle, has the law of its evaluation against a
uniform table on `D`. -/
def TableModel {α : Type} (prog : OracleComp HashSpec α) (D : Finset Query) : Prop :=
  𝒮[withRandomOracle prog] = 𝒮[(fun g => evalWithAnswerFn (tableHash D g) prog) <$> sampleTable D]

/-- Every one-block oracle input: a finite set that contains every MDIG and ODIG input, whatever the
randomizer, the counter, the key and the signed value. -/
def oneBlockQueries : Finset Query := Finset.univ.image oneBlock

theorem oneBlock_mem (b : BitVec 512) : oneBlock b ∈ oneBlockQueries :=
  Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem mdigQuery_mem (ctr : BitVec 56) (r : BitVec 128) (msg : Message) :
    mdigQuery ctr r msg ∈ oneBlockQueries := oneBlock_mem _

theorem odigQuery_mem (i : Fin LAYERS) (q : BitVec 40) (ctr : BitVec 64) (m : BitVec 128) :
    odigQuery i q ctr m ∈ oneBlockQueries := oneBlock_mem _

theorem searchInput_mem (hash : Hash) (sk : SecretKey) (s : SearchId) (ctr : ℕ) :
    searchInput hash sk s ctr ∈ oneBlockQueries := by
  cases s <;> exact oneBlock_mem _

/-- A uniform table never fails to be sampled. -/
theorem probFailure_sampleTable (D : Finset Query) : Pr[⊥ | sampleTable D] = 0 :=
  probFailure_uniformSample _

/-! ### Proof of the table model -/

section proof

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000


namespace TableModelProof

/-- Every oracle input on every branch of the program. -/
noncomputable def footprint {α : Type} (program : OracleComp HashSpec α) : Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) (fun q _ tails => insert q (Finset.univ.biUnion tails)) program

theorem tail_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) (x : BitVec 256) :
    footprint (k x) ⊆ footprint ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) := by
  classical
  change footprint (k x) ⊆ insert q (Finset.univ.biUnion (fun v => footprint (k v)))
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨x, Finset.mem_univ _, ht⟩

theorem head_mem {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprint ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) := by
  classical
  change q ∈ insert q (Finset.univ.biUnion fun v => footprint (k v))
  simp only [Finset.mem_insert, true_or]

/-- Fill the unanswered coordinates from the table. -/
noncomputable def extend (D : Finset Query) (c : QueryCache HashSpec) (g : Table D) : Hash :=
  fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)

theorem extend_empty (D : Finset Query) (g : Table D) : extend D ∅ g = tableHash D g := by
  funext r
  by_cases h : r ∈ D
  · simp [extend, tableHash, h]
  · simp [extend, tableHash, h]; rfl

theorem extend_update (D : Finset Query) (c : QueryCache HashSpec) (g : Table D)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r, hr⟩ : ↥D) ≠ ⟨q, hq⟩ := fun he => e (congrArg Subtype.val he).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr, Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]

theorem absorb {D : Finset Query} {α : Type} (q : ↥D) (f : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← sampleTable D; f (Function.update g q v)] =
      𝒮[sampleTable D >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (D := ↥D) (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [sampleTable, evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] footprint extend

theorem eager {α : Type} (program : OracleComp HashSpec α) (D : Finset Query)
    (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ HashSpec.randomOracle program).run' c] =
      𝒮[do let g ← sampleTable D; pure (evalWithAnswerFn (extend D c g) program)] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    refine evalSPMF_ext fun y => ?_
    have h1 : (simulateQ HashSpec.randomOracle (pure a : OracleComp HashSpec α)).run' c =
        (pure a : ProbComp α) := by
      simp
    rw [h1]
    simp only [evalWithAnswerFn_pure]
    rw [probOutput_bind_const, probFailure_sampleTable, tsub_zero, one_mul]
  | query_bind q k ih =>
    have htail (x : BitVec 256) := (tail_mem q k x).trans all
    have hq : q ∈ D := all (head_mem q k)
    have hval (h : Hash) :
        evalWithAnswerFn h ((liftM (OracleSpec.query q) : OracleComp HashSpec _) >>= k) =
          evalWithAnswerFn h (k (h q)) := by
      rw [evalWithAnswerFn_bind]
      rfl
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u =>
      (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    simp only [hval]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      have h (g : Table D) : extend D c g q = v := by
        unfold extend
        simp [hc]
      simp_rw [h]
      exact ih v (htail v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let f : Table D → ProbComp α := fun g =>
        pure (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← sampleTable D; f (Function.update g ⟨q, hq⟩ v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (htail v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro g
        have hvalq : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by
          unfold extend
          simp [hc, hq]
        simp only [f, hvalq, extend_update D c g q hq hc v]
      · exact absorb ⟨q, hq⟩ f

/-- The table model on every finite superset of the footprint. -/
theorem tableModel_of_footprint {α : Type} (program : OracleComp HashSpec α) (D : Finset Query)
    (all : footprint program ⊆ D) : TableModel program D := by
  unfold TableModel withRandomOracle
  rw [eager program D all ∅]
  simp only [extend_empty, map_eq_bind_pure_comp, Function.comp_def]

end TableModelProof

end proof

/-- **Lazy oracle = eager finite table (gap (i)).** For every program and every finite set `E` there is a
finite `D ⊇ E` on which the table model holds: `D = E ∪ footprint prog`, the footprint being the finite
set of inputs asked on some branch of the program (an `OracleComp` is a finitely branching well-founded
tree: each answer ranges over `BitVec 256`). -/
theorem table_model {α : Type} (prog : OracleComp HashSpec α) (E : Finset Query) :
    ∃ D : Finset Query, E ⊆ D ∧ TableModel prog D := by
  classical
  exact ⟨E ∪ TableModelProof.footprint prog, Finset.subset_union_left,
    TableModelProof.tableModel_of_footprint prog _ Finset.subset_union_right⟩

/-- Events transfer through the table model. -/
theorem TableModel.probEvent_eq {α : Type} {prog : OracleComp HashSpec α} {D : Finset Query}
    (h : TableModel prog D) (p : α → Prop) :
    Pr[p | withRandomOracle prog] =
      Pr[fun g => p (evalWithAnswerFn (tableHash D g) prog) | sampleTable D] := by
  rw [← probEvent_evalSPMF, h, probEvent_evalSPMF, probEvent_map]
  rfl

/-- Output probabilities transfer through the table model. -/
theorem TableModel.probOutput_eq {α : Type} {prog : OracleComp HashSpec α} {D : Finset Query}
    (h : TableModel prog D) (x : α) :
    Pr[= x | withRandomOracle prog] =
      Pr[fun g => evalWithAnswerFn (tableHash D g) prog = x | sampleTable D] := by
  rw [← probEvent_eq_eq_probOutput, h.probEvent_eq]

/-- Expectations transfer through the table model. -/
theorem TableModel.expectedValue_eq {α : Type} {prog : OracleComp HashSpec α} {D : Finset Query}
    (h : TableModel prog D) (f : α → ENNReal) :
    expectedValue (withRandomOracle prog) f =
      expectedValue (sampleTable D) (fun g => f (evalWithAnswerFn (tableHash D g) prog)) := by
  have h1 : expectedValue (withRandomOracle prog) f =
      expectedValue ((fun g => evalWithAnswerFn (tableHash D g) prog) <$> sampleTable D) f :=
    expectedValue_congr (fun x => by rw [← probOutput_evalSPMF, h, probOutput_evalSPMF]) f
  rw [h1, expectedValue_map]

/-- Complement rule for events of a uniform table. -/
theorem one_sub_le_probEvent_sampleTable {D : Finset Query} {p : Table D → Prop} {ε : ENNReal}
    (h : Pr[fun g => ¬ p g | sampleTable D] ≤ ε) : 1 - ε ≤ Pr[p | sampleTable D] := by
  have hc := probEvent_compl (sampleTable D) p
  rw [probFailure_sampleTable, tsub_zero] at hc
  rw [tsub_le_iff_right, ← hc]
  gcongr

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.table_model
