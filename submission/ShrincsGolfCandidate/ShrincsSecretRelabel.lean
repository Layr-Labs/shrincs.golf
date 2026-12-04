import ShrincsGolfCandidate.ShrincsFullOracle

/-! The reference computations use their secret seed only in secret-PRF
requests. Relabeling those requests changes the seed without changing any
public request, callback order, or returned signature data. -/
namespace ShrincsGolfCandidate.ShrincsSecretRelabel
open OracleComp OracleSpec ShrincsFullOracle
open SLHDSA (Params CorePrimitives Adrs ValidatedParams LayerPosition DigestParts publicHashSpec Byte)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {p : Params}

def replaceSeed (core : CorePrimitives p) (pk : core.PkSeed) (seed : core.SkSeed) :
    QueryImpl (spec core) (Program core)
  | .publicHash q => query (spec := spec core) (.publicHash q)
  | .prf _ _ adrs => prf core pk seed adrs
  | .prfmsg key randomizer message => prfmsg core key randomizer message

variable (core : CorePrimitives p) (pk : core.PkSeed) (seed : core.SkSeed)

@[simp] theorem public_simulation {α : Type} (program : OracleComp (publicHashSpec core) α) :
    simulateQ (replaceSeed core pk seed) (publicProgram core program) =
      publicProgram core program := by
  induction program using OracleComp.inductionOn with
  | pure value => simp [publicProgram]
  | query_bind q next ih =>
      simp only [publicProgram, simulateQ_bind, simulateQ_spec_query,
        replaceSeed, HasQuery.instOfMonadLift_query]
      exact bind_congr ih

@[simp] theorem prf_simulation (old : core.SkSeed) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (prf core pk old adrs) =
      prf core pk seed adrs := by
  simp [prf, replaceSeed]

@[simp] theorem f_simulation (adrs : Adrs) (x : core.Y) :
    simulateQ (replaceSeed core pk seed) (f core pk adrs x) = f core pk adrs x :=
  public_simulation core pk seed _

@[simp] theorem h_simulation (adrs : Adrs) (x y : core.Y) :
    simulateQ (replaceSeed core pk seed) (h core pk adrs x y) = h core pk adrs x y :=
  public_simulation core pk seed _

@[simp] theorem tl_simulation (adrs : Adrs) (xs : List core.Y) :
    simulateQ (replaceSeed core pk seed) (tl core pk adrs xs) = tl core pk adrs xs :=
  public_simulation core pk seed _

private theorem map_ofFnM {m n : Type → Type*} [Monad m] [LawfulMonad m]
    [Monad n] [LawfulMonad n] (F : m →ᵐ n) {α : Type} {k : Nat}
    (fm : Fin k → m α) (fn : Fin k → n α) (h : ∀ i, F (fm i) = fn i) :
    F (Vector.ofFnM fm) = Vector.ofFnM fn := by
  induction k with
  | zero => simp [F.mmap_pure]
  | succ k ih =>
      rw [Vector.ofFnM_succ, Vector.ofFnM_succ, F.mmap_bind]
      rw [ih (fun i => fm i.castSucc) (fun i => fn i.castSucc) (fun i => h i.castSucc)]
      congr 1
      funext xs
      rw [F.mmap_bind, h (Fin.last k)]
      simp [F.mmap_pure]

@[simp] theorem wotsTops_simulation (old : core.SkSeed) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (wotsTops core old pk adrs) =
      wotsTops core seed pk adrs := by
  unfold wotsTops
  apply map_ofFnM (simulateQ' (replaceSeed core pk seed))
  intro i
  simp only [simulateQ_bind, prf_simulation, public_simulation]

@[simp] theorem wotsPk_simulation (old : core.SkSeed) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (wotsPk core old pk adrs) =
      wotsPk core seed pk adrs := by
  simp only [wotsPk, simulateQ_bind, wotsTops_simulation, tl_simulation]

@[simp] theorem wotsSignature_simulation (old : core.SkSeed) (message : core.Y) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (wotsSignature core message old pk adrs) =
      wotsSignature core message seed pk adrs := by
  unfold wotsSignature
  apply map_ofFnM (simulateQ' (replaceSeed core pk seed))
  intro i
  simp only [simulateQ_bind, prf_simulation, public_simulation]

@[simp] theorem forsLeaf_simulation (old : core.SkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ (replaceSeed core pk seed) (forsLeaf core old pk adrs index) =
      forsLeaf core seed pk adrs index := by
  simp only [forsLeaf, simulateQ_bind, prf_simulation, f_simulation]

@[simp] theorem forsNode_simulation (adrs : Adrs) (height index : Nat) (x y : core.Y) :
    simulateQ (replaceSeed core pk seed) (forsNode core pk adrs height index x y) =
      forsNode core pk adrs height index x y :=
  h_simulation core pk seed _ _ _

@[simp] theorem forsSignature_simulation (old : core.SkSeed) (message : List Byte) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (forsSignature core message old pk adrs) =
      forsSignature core message seed pk adrs := by
  unfold forsSignature
  apply map_ofFnM (simulateQ' (replaceSeed core pk seed))
  intro i
  dsimp only
  have hp : simulateQ (replaceSeed core pk seed)
      (PerfectMerkleTree.intrinsicAuthPathM (forsLeaf core old pk adrs)
        (forsNode core pk adrs) (i.val*2^p.a + SLHDSA.forsIdx p message i.val) p.a) =
      PerfectMerkleTree.intrinsicAuthPathM (forsLeaf core seed pk adrs)
        (forsNode core pk adrs) (i.val*2^p.a + SLHDSA.forsIdx p message i.val) p.a :=
    PerfectMerkleTree.intrinsicAuthPathM_natural (simulateQ' (replaceSeed core pk seed))
      _ _ (forsLeaf core seed pk adrs) (forsNode core pk adrs)
      (forsLeaf_simulation core pk seed old adrs)
      (forsNode_simulation core pk seed adrs) _ _
  rw [simulateQ_bind, hp]
  simp only [simulateQ_bind, prf_simulation, simulateQ_pure]

@[simp] theorem xmssLeaf_simulation (old : core.SkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ (replaceSeed core pk seed) (xmssLeaf core old pk adrs index) =
      xmssLeaf core seed pk adrs index :=
  wotsPk_simulation core pk seed _ _

@[simp] theorem xmssNode_simulation (adrs : Adrs) (height index : Nat) (x y : core.Y) :
    simulateQ (replaceSeed core pk seed) (xmssNode core pk adrs height index x y) =
      xmssNode core pk adrs height index x y :=
  h_simulation core pk seed _ _ _

@[simp] theorem xmssRoot_simulation (old : core.SkSeed) (adrs : Adrs) :
    simulateQ (replaceSeed core pk seed) (xmssRoot core old pk adrs) =
      xmssRoot core seed pk adrs :=
  PerfectMerkleTree.merkleRootM_natural (simulateQ' (replaceSeed core pk seed))
    _ _ _ _ (xmssLeaf_simulation core pk seed old adrs)
    (xmssNode_simulation core pk seed adrs) _ _

@[simp] theorem xmssSignature_simulation (old : core.SkSeed) (message : core.Y)
    (adrs : Adrs) (index : Nat) :
    simulateQ (replaceSeed core pk seed) (xmssSignature core message old pk adrs index) =
      xmssSignature core message seed pk adrs index := by
  unfold xmssSignature
  have hp : simulateQ (replaceSeed core pk seed)
      (PerfectMerkleTree.intrinsicAuthPathM (xmssLeaf core old pk adrs)
        (xmssNode core pk adrs) index p.hp) =
      PerfectMerkleTree.intrinsicAuthPathM (xmssLeaf core seed pk adrs)
        (xmssNode core pk adrs) index p.hp :=
    PerfectMerkleTree.intrinsicAuthPathM_natural (simulateQ' (replaceSeed core pk seed))
      _ _ (xmssLeaf core seed pk adrs) (xmssNode core pk adrs)
      (xmssLeaf_simulation core pk seed old adrs)
      (xmssNode_simulation core pk seed adrs) _ _
  rw [simulateQ_bind, hp]
  simp only [simulateQ_bind, wotsSignature_simulation, simulateQ_pure]

theorem signLayers_simulation (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (pk : core.PkSeed) (seed old : core.SkSeed) (recoverFinal : Bool)
    (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val+layers = vp.params.d) (message : core.Y) :
    simulateQ (replaceSeed core pk seed)
      (signLayers vp core old pk recoverFinal pos layers remaining message) =
        signLayers vp core seed pk recoverFinal pos layers remaining message := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero => rfl
  | one =>
      cases recoverFinal <;>
        simp only [signLayers, simulateQ_bind, simulateQ_pure, xmssSignature_simulation,
          public_simulation, Bool.false_eq_true, ↓reduceIte]
  | more layers _ ih =>
      simp only [signLayers, simulateQ_bind, simulateQ_pure, xmssSignature_simulation,
        public_simulation]
      apply bind_congr
      intro sig
      apply bind_congr
      intro root
      rw [ih false (pos.next (by omega)) _ _]

theorem hypertreeSign_simulation (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (pk : core.PkSeed) (seed old : core.SkSeed) (message : core.Y)
    (parts : DigestParts vp.params) :
    simulateQ (replaceSeed core pk seed) (hypertreeSign vp core message old pk parts) =
      hypertreeSign vp core message seed pk parts := by
  unfold hypertreeSign
  exact signLayers_simulation vp core pk seed old _ _ _ _ _

end ShrincsGolfCandidate.ShrincsSecretRelabel
#print axioms ShrincsGolfCandidate.ShrincsSecretRelabel.xmssRoot_simulation
#print axioms ShrincsGolfCandidate.ShrincsSecretRelabel.forsSignature_simulation
#print axioms ShrincsGolfCandidate.ShrincsSecretRelabel.hypertreeSign_simulation
