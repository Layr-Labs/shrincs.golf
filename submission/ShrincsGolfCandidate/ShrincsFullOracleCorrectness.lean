/-
Portions adapted from ShrincsFullOracle and the vendored SLHDSA hypertree proofs.
Copyright (c) 2026 Nicolas Consigny, Quang Dao, Alexander Hicks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import ShrincsGolfCandidate.ShrincsFullOracle

/-!
# Honest correctness for every full-oracle answer function

The program's core contains historical pure PRF fields, but the full programs
issue explicit secret queries. Package the actual answers as deterministic
primitives and transport only the XMSS signature's fields. This avoids assuming
that secret queries happen to agree with the historical pure PRFs.

The public interpreter keeps the original core, so all existing wire types stay
unchanged. Correctness follows from XMSS consistency and the typed layer
trajectory. No collision-resistance or probabilistic security assumption is used.
-/

namespace ShrincsGolfCandidate.ShrincsFullOracle.FixedAnswer

open SLHDSA OracleComp

variable {p : Params}

/-- The public part of the same fixed answer function. -/
abbrev publicPrimitives (core : CorePrimitives p) (answer : QueryImpl (spec core) Id) :=
  PublicHash.withPublicHash core (fun q => answer (.publicHash q))

/-- Both secret and public primitive implementations come from the actual oracle. -/
abbrev primitives (core : CorePrimitives p) (answer : QueryImpl (spec core) Id) :
    Primitives p where
  toCorePrimitives := { core with
    PRF := fun pk sk adrs => answer (.prf pk sk adrs)
    PRFmsg := fun sk randomizer message => answer (.prfmsg sk randomizer message) }
  Thash := fun pk adrs xs => answer (.publicHash (.thash pk adrs xs))
  Hmsg := fun r pk root message => answer (.publicHash (.hmsg r pk root message))

variable (core : CorePrimitives p) (answer : QueryImpl (spec core) Id)

@[simp] theorem public_interpret {α : Type} (program : OracleComp (publicHashSpec core) α) :
    simulateQ answer (publicProgram core program) =
      simulateQ (PublicHash.impl (publicPrimitives core answer)) program := by
  induction program using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q next ih =>
      simp [publicProgram, simulateQ_bind] at *
      exact ih _

@[simp] theorem prf_interpret (pk : core.PkSeed) (sk : core.SkSeed) (adrs : Adrs) :
    simulateQ answer (prf core pk sk adrs) = (primitives core answer).PRF pk sk adrs := by
  simp [prf]

@[simp] theorem f_interpret (pk : core.PkSeed) (adrs : Adrs) (x : core.Y) :
    simulateQ answer (f core pk adrs x) = (primitives core answer).F pk adrs x := by
  simp [f, PublicHash.f]

@[simp] theorem h_interpret (pk : core.PkSeed) (adrs : Adrs) (x y : core.Y) :
    simulateQ answer (h core pk adrs x y) = (primitives core answer).H pk adrs x y := by
  simp [h, PublicHash.h]

@[simp] theorem tl_interpret (pk : core.PkSeed) (adrs : Adrs) (xs : List core.Y) :
    simulateQ answer (tl core pk adrs xs) = (primitives core answer).Tl pk adrs xs := by
  simp [tl, PublicHash.tl]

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

private theorem interpret_ofFnM {ι α : Type} {s : OracleSpec ι} {k : Nat}
    (answer : QueryImpl s Id) (g : Fin k → OracleComp s α) :
    simulateQ answer (Vector.ofFnM g) = Vector.ofFn fun i => simulateQ answer (g i) := by
  calc
    simulateQ answer (Vector.ofFnM g) = Vector.ofFnM (fun i => simulateQ answer (g i)) :=
      map_ofFnM (simulateQ' answer) g _ (fun _ => rfl)
    _ = Vector.ofFn fun i => simulateQ answer (g i) := Vector.idRun_ofFnM

/-- The pure chain is independent of the two secret-PRF fields. -/
theorem chain_public_eq (pk : core.PkSeed) (adrs : Adrs) (x : core.Y) (start steps : Nat) :
    chain (publicPrimitives core answer) pk adrs x start steps =
      chain (primitives core answer) pk adrs x start steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [chain_succ, chain_succ]
      change answer (.publicHash (.thash pk (core.adrsToKey (adrs.setHashAddress (start + steps)))
        [chain (publicPrimitives core answer) pk adrs x start steps])) = _
      rw [ih]

@[simp] theorem wotsTops_interpret (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    simulateQ answer (wotsTops core sk pk adrs) =
      wotsPkGenTops (primitives core answer) sk pk adrs := by
  simp only [wotsTops, interpret_ofFnM, simulateQ_bind, prf_interpret,
    public_interpret, PublicHash.impl_withPublicHash, simulateQ_chainM_withPublicHash,
    chain_public_eq, wotsPkGenTops_eq_ofFn]
  rfl

@[simp] theorem wotsPk_interpret (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    simulateQ answer (wotsPk core sk pk adrs) =
      wotsPkGen (primitives core answer) sk pk adrs := by
  simp only [wotsPk, simulateQ_bind, wotsTops_interpret, tl_interpret, wotsPkGen_eq_tl]
  rfl

@[simp] theorem wotsSignature_interpret (message : core.Y) (sk : core.SkSeed)
    (pk : core.PkSeed) (adrs : Adrs) :
    simulateQ answer (wotsSignature core message sk pk adrs) =
      wotsSign (primitives core answer) message sk pk adrs := by
  simp only [wotsSignature, interpret_ofFnM, simulateQ_bind, prf_interpret,
    public_interpret, PublicHash.impl_withPublicHash, simulateQ_chainM_withPublicHash,
    chain_public_eq, wotsSign_eq_ofFn]
  rfl

@[simp] theorem xmssLeaf_interpret (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs)
    (index : Nat) :
    simulateQ answer (xmssLeaf core sk pk adrs index) =
      SLHDSA.xmssLeaf (primitives core answer) sk pk adrs index := by
  simp only [xmssLeaf, wotsPk_interpret, xmssLeaf_eq_wotsPkGen]

@[simp] theorem xmssNode_interpret (pk : core.PkSeed) (adrs : Adrs)
    (height index : Nat) (x y : core.Y) :
    simulateQ answer (xmssNode core pk adrs height index x y) =
      xmssNodeHash (primitives core answer) pk adrs height index x y := by
  simp only [xmssNode, h_interpret]
  rfl

@[simp] theorem xmssRoot_interpret (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    simulateQ answer (xmssRoot core sk pk adrs) =
      SLHDSA.xmssRoot (primitives core answer) sk pk adrs := by
  simp only [xmssRoot, PerfectMerkleTree.simulateQ_merkleRootM, xmssLeaf_interpret,
    xmssNode_interpret, xmssRoot_eq_node, xmssNode_eq_merkleRoot]

/-- Re-index the signature without changing either its WOTS values or authentication path. -/
def originalXmss (sig : XmssSig p (primitives core answer).core) : XmssSig p core :=
  ⟨sig.wots, sig.auth⟩

@[simp] theorem xmssSignature_interpret (message : core.Y) (sk : core.SkSeed)
    (pk : core.PkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ answer (xmssSignature core message sk pk adrs index) =
      originalXmss core answer (xmssSign (primitives core answer) message sk pk adrs index) := by
  simp only [xmssSignature, simulateQ_bind, simulateQ_pure,
    PerfectMerkleTree.simulateQ_intrinsicAuthPathM, xmssLeaf_interpret, xmssNode_interpret,
    wotsSignature_interpret, xmssSign_eq_pair, originalXmss]
  rfl

/-- Public root recovery does not inspect either secret-PRF implementation. -/
theorem recover_originalXmss (index : Nat) (sig : XmssSig p (primitives core answer).core)
    (message : core.Y) (pk : core.PkSeed) (adrs : Adrs) :
    xmssPkFromSig (publicPrimitives core answer) index (originalXmss core answer sig)
        message pk adrs =
      xmssPkFromSig (primitives core answer) index sig message pk adrs := by
  simp only [xmssPkFromSig_eq_climb, wotsPkFromSig_eq_tl,
    wotsPkFromSigTops_eq_ofFn, chain_public_eq, originalXmss]
  have nodes : xmssNodeHash (publicPrimitives core answer) pk adrs =
      xmssNodeHash (primitives core answer) pk adrs := by
    funext height idx x y
    simp only [xmssNodeHash, xmssNodeHashM, xmssNodeHashWith, PublicHash.h,
      simulateQ_HasQuery_query, PublicHash.impl]
  rw [nodes]
  rfl

/-- An honestly generated XMSS component recovers the same root under arbitrary answers. -/
theorem xmss_correct (message : core.Y) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) (index : Nat) (hindex : index < 2 ^ p.hp) :
    xmssPkFromSig (publicPrimitives core answer) index
        (simulateQ answer (xmssSignature core message sk pk adrs index)) message pk adrs =
      simulateQ answer (xmssRoot core sk pk adrs) := by
  rw [xmssSignature_interpret, recover_originalXmss,
    xmssPkFromSig_xmssSign _ _ _ _ _ _ hindex, xmssRoot_interpret]

private theorem head_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) :
    (rest.insertIdx 0 x).head = x := by
  simp [Vector.head, Vector.insertIdx_zero]

private theorem tail_insert {X : Type} {n : Nat} (rest : Vector X n) (x : X) :
    (rest.insertIdx 0 x).tail = rest := by
  rw [Vector.insertIdx_zero]
  apply Vector.ext
  intro i hi
  simp [Vector.tail_eq_cast_extract]

/-- Following all signed layers reaches the top tree committed by key generation. -/
theorem layers_correct (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (answer : QueryImpl (spec core) Id) (sk : core.SkSeed) (pk : core.PkSeed)
    (recoverFinal : Bool) (pos : LayerPosition vp) (layers : Nat)
    (remaining : pos.layer.val + layers = vp.params.d) (message : core.Y) :
    GeneralHypertree.recoverFromPosition vp (publicPrimitives core answer) pk pos layers
        remaining message
        (simulateQ answer (signLayers vp core sk pk recoverFinal pos layers remaining message)) =
      simulateQ answer (xmssRoot core sk pk (GeneralHypertree.layerAdrs (vp.params.d - 1) 0)) := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero =>
      have := pos.layer.isLt
      omega
  | one =>
      cases recoverFinal <;>
        simp only [signLayers, simulateQ_bind, simulateQ_pure,
          Bool.false_eq_true, ↓reduceIte]
      all_goals
        change xmssPkFromSig (publicPrimitives core answer) pos.leaf.val
          (simulateQ answer (xmssSignature core message sk pk pos.toAdrs pos.leaf.val))
          message pk pos.toAdrs = _
        rw [xmss_correct core answer _ _ _ _ _ pos.leaf.isLt,
          GeneralHypertree.LayerPosition.toAdrs_eq_layerAdrs_of_isFinal pos (by omega)]
  | more layers _ ih =>
      simp only [signLayers, simulateQ_bind, simulateQ_pure, public_interpret,
        simulateQ_xmssPkFromSigM_withPublicHash, PublicHash.impl_withPublicHash,
        GeneralHypertree.recoverFromPosition]
      dsimp only [Bind.bind, Pure.pure, Id.instMonad]
      simp only [head_insert, tail_insert]
      exact ih false (pos.next (by omega)) _ _

theorem hypertree_correct (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (answer : QueryImpl (spec core) Id) [DecidableEq core.Y]
    (message : core.Y) (sk : core.SkSeed) (pk : core.PkSeed) (parts : DigestParts vp.params) :
    GeneralHypertree.verify vp (publicPrimitives core answer) message
        (simulateQ answer (hypertreeSign vp core message sk pk parts)) pk parts
        (simulateQ answer (xmssRoot core sk pk (GeneralHypertree.layerAdrs (vp.params.d - 1) 0))) =
      true := by
  rw [GeneralHypertree.verify_eq_decide, GeneralHypertree.pkFromSig_eq_recoverFromPosition]
  simp only [hypertreeSign, layers_correct, decide_true]

/-- The full programs agree for every deterministic answer function, even when
its secret answers differ from the pure PRFs carried by `core`. -/
theorem honest_correct (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (answer : QueryImpl (spec core) Id) [DecidableEq core.Y]
    (message : List Byte) (skSeed : core.SkSeed) (skPrf : core.SkPrf)
    (pkSeed : core.PkSeed) (randomizer : core.Y) :
    simulateQ answer (do
      let (pk, sk) ← keygen vp core skSeed skPrf pkSeed
      let sig ← sign vp core message sk randomizer
      verify vp core message sig pk) = true := by
  simp only [keygen, sign, verify, simulateQ_bind, simulateQ_pure, public_interpret,
    GeneralScheme.verifyInternalM, PublicHash.impl_withPublicHash,
    simulateQ_forsPkFromSigM_withPublicHash,
    GeneralHypertree.simulateQ_verifyM_withPublicHash]
  dsimp only [Bind.bind, Pure.pure, Id.instMonad]
  exact hypertree_correct vp core answer _ skSeed pkSeed _

end ShrincsGolfCandidate.ShrincsFullOracle.FixedAnswer

#print axioms ShrincsGolfCandidate.ShrincsFullOracle.FixedAnswer.honest_correct
