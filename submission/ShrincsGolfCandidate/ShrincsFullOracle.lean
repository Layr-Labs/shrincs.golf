/-
Portions adapted from the vendored SLHDSA WOTS, FORS, XMSS and general hypertree modules.
Copyright (c) 2026 Nicolas Consigny, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original authors: Nicolas Consigny, Alexander Hicks, Bolton Bailey, Quang Dao.
-/

import ShrincsGolfCandidate.SlhDsa.GeneralScheme

/-!
# SLH-DSA with explicit secret and public primitive calls

Unlike the upstream public-hash programs, these programs issue PRF and PRF_msg
queries as well. The existing signature types, chain/recovery programs and Merkle
kernels are reused. No secret primitive is evaluated as a pure function inside a
program. `implementation` supplies deterministic answers only when interpreting it.

These are typed primitive queries, not yet the contest's raw byte-block queries.
Consequently a primitive-call count is not a compression or machine-cycle bound.
-/

namespace ShrincsGolfCandidate.ShrincsFullOracle

open SLHDSA OracleComp

variable {p : Params}

inductive Request (core : CorePrimitives p) where
  | publicHash (q : PublicHashQuery core.PkSeed core.AdrsKey core.Y)
  | prf (pk : core.PkSeed) (sk : core.SkSeed) (adrs : Adrs)
  | prfmsg (sk : core.SkPrf) (randomizer : core.Y) (message : List Byte)

@[reducible] def spec (core : CorePrimitives p) : OracleSpec (Request core)
  | .publicHash q => publicHashSpec core q
  | .prf _ _ _ => core.Y
  | .prfmsg _ _ _ => core.Y

abbrev Program (core : CorePrimitives p) := OracleComp (spec core)

def implementation (prims : Primitives p) : QueryImpl (spec prims.core) Id
  | .publicHash q => PublicHash.impl prims q
  | .prf pk sk adrs => prims.PRF pk sk adrs
  | .prfmsg sk randomizer message => prims.PRFmsg sk randomizer message

/-- Reuse a program containing only public-hash requests in the full interface. -/
def publicProgram (core : CorePrimitives p) {α : Type}
    (program : OracleComp (publicHashSpec core) α) : Program core α :=
  simulateQ (fun q => query (spec := spec core) (.publicHash q)) program

def prf (core : CorePrimitives p) (pk : core.PkSeed) (sk : core.SkSeed)
    (adrs : Adrs) : Program core core.Y := query (spec := spec core) (.prf pk sk adrs)

def prfmsg (core : CorePrimitives p) (sk : core.SkPrf) (randomizer : core.Y)
    (message : List Byte) : Program core core.Y := query (spec := spec core) (.prfmsg sk randomizer message)

def f (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (x : core.Y) :=
  publicProgram core (PublicHash.f core pk adrs x)

def h (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (x y : core.Y) :=
  publicProgram core (PublicHash.h core pk adrs x y)

def tl (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (xs : List core.Y) :=
  publicProgram core (PublicHash.tl core pk adrs xs)

def wotsTops (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : Program core (Vector core.Y p.len) :=
  Vector.ofFnM fun i => do
    let start ← prf core pk sk (wotsSkAdrs adrs i.val)
    publicProgram core (chainM core pk (wotsChainAdrs adrs i.val) start 0 (p.w - 1))

def wotsPk (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : Program core core.Y := do
  let tops ← wotsTops core sk pk adrs
  tl core pk (wotsPkAdrs adrs) tops.toList

def wotsSignature (core : CorePrimitives p) (message : core.Y) (sk : core.SkSeed)
    (pk : core.PkSeed) (adrs : Adrs) : Program core (WotsSig p core) :=
  Vector.ofFnM fun i => do
    let start ← prf core pk sk (wotsSkAdrs adrs i.val)
    publicProgram core (chainM core pk (wotsChainAdrs adrs i.val) start 0
      (chainStepsCore core message i.val))

def forsLeaf (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) (index : Nat) : Program core core.Y := do
  let secret ← prf core pk sk (forsSkAdrs adrs index)
  f core pk (forsNodeAdrs adrs 0 index) secret

def forsNode (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs)
    (height index : Nat) (x y : core.Y) : Program core core.Y :=
  h core pk (forsNodeAdrs adrs height index) x y

def forsSignature (core : CorePrimitives p) (message : List Byte) (sk : core.SkSeed)
    (pk : core.PkSeed) (adrs : Adrs) : Program core (ForsSigCore p core) :=
  Vector.ofFnM fun i : Fin p.k => do
    let index := i.val * 2 ^ p.a + forsIdx p message i.val
    let path ← PerfectMerkleTree.intrinsicAuthPathM (forsLeaf core sk pk adrs)
      (forsNode core pk adrs) index p.a
    let secret ← prf core pk sk (forsSkAdrs adrs index)
    return ⟨secret, path⟩

def xmssLeaf (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) (index : Nat) : Program core core.Y :=
  wotsPk core sk pk (wotsLeafAdrs adrs index)

def xmssNode (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs)
    (height index : Nat) (x y : core.Y) : Program core core.Y :=
  h core pk (xmssNodeAdrs adrs height index) x y

def xmssRoot (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : Program core core.Y :=
  PerfectMerkleTree.merkleRootM (xmssLeaf core sk pk adrs) (xmssNode core pk adrs) p.hp 0

def xmssSignature (core : CorePrimitives p) (message : core.Y) (sk : core.SkSeed)
    (pk : core.PkSeed) (adrs : Adrs) (index : Nat) : Program core (XmssSig p core) := do
  let path ← PerfectMerkleTree.intrinsicAuthPathM (xmssLeaf core sk pk adrs)
    (xmssNode core pk adrs) index p.hp
  let sig ← wotsSignature core message sk pk (wotsLeafAdrs adrs index)
  return ⟨sig, path⟩

def signLayers (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (sk : core.SkSeed) (pk : core.PkSeed) (recoverFinal : Bool) (pos : LayerPosition vp) :
    (layers : Nat) → pos.layer.val + layers = vp.params.d → core.Y →
      Program core (Vector (XmssSig vp.params core) layers)
  | 0, _, _ => pure #v[]
  | 1, _, message => do
      let sig ← xmssSignature core message sk pk pos.toAdrs pos.leaf.val
      if recoverFinal then
        let _ ← publicProgram core (xmssPkFromSigM core pos.leaf.val sig message pk pos.toAdrs)
        return #v[sig]
      else return #v[sig]
  | layers + 2, hremaining, message => do
      let sig ← xmssSignature core message sk pk pos.toAdrs pos.leaf.val
      let root ← publicProgram core (xmssPkFromSigM core pos.leaf.val sig message pk pos.toAdrs)
      let next := pos.next (by omega)
      let rest ← signLayers vp core sk pk false next (layers + 1) (by simp [next]; omega) root
      return rest.insertIdx 0 sig

def hypertreeSign (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (message : core.Y) (sk : core.SkSeed) (pk : core.PkSeed) (parts : DigestParts vp.params) :
    Program core (HtSigCore vp.params core) :=
  let pos := LayerPosition.initial vp parts
  signLayers vp core sk pk (vp.params.d == 1) pos vp.params.d (by simp [pos]) message

def keygen (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (skSeed : core.SkSeed) (skPrf : core.SkPrf) (pkSeed : core.PkSeed) :
    Program core (PublicKeyCore core × SecretKeyCore core) := do
  let root ← xmssRoot core skSeed pkSeed (GeneralHypertree.layerAdrs (vp.params.d - 1) 0)
  return (⟨pkSeed, root⟩, ⟨skSeed, skPrf, pkSeed, root⟩)

def sign (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (message : List Byte) (sk : SecretKeyCore core) (randomizer : core.Y) :
    Program core (SignatureCore vp.params core) := do
  let randomness ← prfmsg core sk.skPrf randomizer message
  let digest ← publicProgram core (PublicHash.hmsg core randomness sk.pkSeed sk.pkRoot message)
  let parts := splitDigest vp.params digest
  let forsSig ← forsSignature core parts.md.toList sk.skSeed sk.pkSeed parts.forsAdrs
  let forsPk ← publicProgram core (forsPkFromSigM core forsSig parts.md.toList sk.pkSeed parts.forsAdrs)
  let htSig ← hypertreeSign vp core forsPk sk.skSeed sk.pkSeed parts
  return ⟨randomness, forsSig, htSig⟩

def verify (vp : ValidatedParams) (core : CorePrimitives vp.params) [DecidableEq core.Y]
    (message : List Byte) (sig : SignatureCore vp.params core) (pk : PublicKeyCore core) :
    Program core Bool := publicProgram core (GeneralScheme.verifyInternalM vp core message sig pk)

/-! Interpretation proofs connect the new programs to the already-proved reference. -/

@[simp] theorem interpret_public (prims : Primitives p) {α : Type}
    (program : OracleComp (publicHashSpec prims.core) α) :
    simulateQ (implementation prims) (publicProgram prims.core program) =
      simulateQ (PublicHash.impl prims) program := by
  induction program using OracleComp.inductionOn with
  | pure x => simp [publicProgram]
  | query_bind q next ih =>
      simp [publicProgram, simulateQ_bind, implementation] at *
      exact ih _

@[simp] theorem interpret_prf (prims : Primitives p) (pk : prims.PkSeed) (sk : prims.SkSeed)
    (adrs : Adrs) : simulateQ (implementation prims) (prf prims.core pk sk adrs) =
      prims.PRF pk sk adrs := by simp [prf, implementation]

@[simp] theorem interpret_prfmsg (prims : Primitives p) (sk : prims.SkPrf)
    (randomizer : prims.Y) (message : List Byte) :
    simulateQ (implementation prims) (prfmsg prims.core sk randomizer message) =
      prims.PRFmsg sk randomizer message := by simp [prfmsg, implementation]

@[simp] theorem interpret_f (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (x : prims.Y) :
    simulateQ (implementation prims) (f prims.core pk adrs x) = prims.F pk adrs x := by
  simp [f]

@[simp] theorem interpret_h (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs) (x y : prims.Y) :
    simulateQ (implementation prims) (h prims.core pk adrs x y) = prims.H pk adrs x y := by
  simp [h]

@[simp] theorem interpret_tl (prims : Primitives p) (pk : prims.PkSeed) (adrs : Adrs)
    (xs : List prims.Y) :
    simulateQ (implementation prims) (tl prims.core pk adrs xs) = prims.Tl pk adrs xs := by
  simp [tl]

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

@[simp] theorem interpret_wotsTops (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (implementation prims) (wotsTops prims.core sk pk adrs) =
      wotsPkGenTops prims sk pk adrs := by
  simp only [wotsTops, interpret_ofFnM, simulateQ_bind, interpret_prf,
    interpret_public, wotsPkGenTops_eq_ofFn]
  rfl

@[simp] theorem interpret_wotsPk (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (implementation prims) (wotsPk prims.core sk pk adrs) =
      wotsPkGen prims sk pk adrs := by
  simp only [wotsPk, simulateQ_bind, interpret_wotsTops, interpret_tl, wotsPkGen_eq_tl]
  rfl

@[simp] theorem interpret_wotsSignature (prims : Primitives p) (message : prims.Y)
    (sk : prims.SkSeed) (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (implementation prims) (wotsSignature prims.core message sk pk adrs) =
      wotsSign prims message sk pk adrs := by
  simp only [wotsSignature, interpret_ofFnM, simulateQ_bind, interpret_prf,
    interpret_public, wotsSign_eq_ofFn]
  rfl

@[simp] theorem interpret_forsLeaf (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ (implementation prims) (forsLeaf prims.core sk pk adrs index) =
      SLHDSA.forsLeaf prims sk pk adrs index := by
  simp only [forsLeaf, simulateQ_bind, interpret_prf, interpret_f, forsLeaf_eq_f]
  rfl

@[simp] theorem interpret_forsNode (prims : Primitives p) (pk : prims.PkSeed)
    (adrs : Adrs) (height index : Nat) (x y : prims.Y) :
    simulateQ (implementation prims) (forsNode prims.core pk adrs height index x y) =
      forsNodeHash prims pk adrs height index x y := by simp [forsNode]

@[simp] theorem interpret_forsSignature (prims : Primitives p) (message : List Byte)
    (sk : prims.SkSeed) (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (implementation prims) (forsSignature prims.core message sk pk adrs) =
      forsSign prims message sk pk adrs := by
  simp only [forsSignature, interpret_ofFnM, simulateQ_bind, simulateQ_pure,
    PerfectMerkleTree.simulateQ_intrinsicAuthPathM, interpret_forsLeaf, interpret_forsNode,
    interpret_prf, forsSign_eq_ofFn]
  rfl

@[simp] theorem interpret_xmssLeaf (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ (implementation prims) (xmssLeaf prims.core sk pk adrs index) =
      SLHDSA.xmssLeaf prims sk pk adrs index := by simp [xmssLeaf]

@[simp] theorem interpret_xmssNode (prims : Primitives p) (pk : prims.PkSeed)
    (adrs : Adrs) (height index : Nat) (x y : prims.Y) :
    simulateQ (implementation prims) (xmssNode prims.core pk adrs height index x y) =
      xmssNodeHash prims pk adrs height index x y := by simp [xmssNode]

@[simp] theorem interpret_xmssRoot (prims : Primitives p) (sk : prims.SkSeed)
    (pk : prims.PkSeed) (adrs : Adrs) :
    simulateQ (implementation prims) (xmssRoot prims.core sk pk adrs) =
      SLHDSA.xmssRoot prims sk pk adrs := by
  simp only [xmssRoot, PerfectMerkleTree.simulateQ_merkleRootM, interpret_xmssLeaf,
    interpret_xmssNode, xmssRoot_eq_node, xmssNode_eq_merkleRoot]

@[simp] theorem interpret_xmssSignature (prims : Primitives p) (message : prims.Y)
    (sk : prims.SkSeed) (pk : prims.PkSeed) (adrs : Adrs) (index : Nat) :
    simulateQ (implementation prims) (xmssSignature prims.core message sk pk adrs index) =
      xmssSign prims message sk pk adrs index := by
  simp only [xmssSignature, simulateQ_bind, simulateQ_pure,
    PerfectMerkleTree.simulateQ_intrinsicAuthPathM, interpret_xmssLeaf, interpret_xmssNode,
    interpret_wotsSignature, xmssSign_eq_pair]
  rfl


@[simp] theorem interpret_signLayers (vp : ValidatedParams) (prims : Primitives vp.params)
    (sk : prims.SkSeed) (pk : prims.PkSeed) (recoverFinal : Bool) (pos : LayerPosition vp)
    (layers : Nat) (remaining : pos.layer.val + layers = vp.params.d) (message : prims.Y) :
    simulateQ (implementation prims)
      (signLayers vp prims.core sk pk recoverFinal pos layers remaining message) =
    GeneralHypertree.signFromPosition vp prims sk pk recoverFinal pos layers remaining message := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero => rfl
  | one =>
      cases recoverFinal <;>
        simp only [signLayers, GeneralHypertree.signFromPosition, simulateQ_bind, simulateQ_pure,
          interpret_xmssSignature, interpret_public, simulateQ_xmssPkFromSigM,
          Bool.false_eq_true, ↓reduceIte] <;> rfl
  | more layers _ ih =>
      simp only [signLayers, GeneralHypertree.signFromPosition, simulateQ_bind, simulateQ_pure,
        interpret_xmssSignature, interpret_public, simulateQ_xmssPkFromSigM, ih]
      rfl

@[simp] theorem interpret_hypertreeSign (vp : ValidatedParams) (prims : Primitives vp.params)
    (message : prims.Y) (sk : prims.SkSeed) (pk : prims.PkSeed) (parts : DigestParts vp.params) :
    simulateQ (implementation prims) (hypertreeSign vp prims.core message sk pk parts) =
      GeneralHypertree.sign vp prims message sk pk parts := by
  simp only [hypertreeSign, interpret_signLayers, GeneralHypertree.sign_eq_signFromPosition]

@[simp] theorem interpret_keygen (vp : ValidatedParams) (prims : Primitives vp.params)
    (skSeed : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    simulateQ (implementation prims) (keygen vp prims.core skSeed skPrf pkSeed) =
      GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed := by
  unfold GeneralScheme.keygenInternal GeneralScheme.keygenInternalM
  simp only [keygen, simulateQ_bind, simulateQ_pure, interpret_xmssRoot]
  rfl

@[simp] theorem interpret_sign (vp : ValidatedParams) (prims : Primitives vp.params)
    (message : List Byte) (sk : SecretKeyCore prims.core) (randomizer : prims.Y) :
    simulateQ (implementation prims) (sign vp prims.core message sk randomizer) =
      GeneralScheme.signInternal vp prims message sk randomizer := by
  unfold GeneralScheme.signInternal GeneralScheme.signInternalM
  simp only [sign, simulateQ_bind, simulateQ_pure, interpret_prfmsg, interpret_public,
    PublicHash.simulateQ_hmsg, interpret_forsSignature, simulateQ_forsSignM,
    simulateQ_forsPkFromSigM, interpret_hypertreeSign]
  rfl

@[simp] theorem interpret_verify (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y] (message : List Byte) (sig : SignatureCore vp.params prims.core)
    (pk : PublicKeyCore prims.core) :
    simulateQ (implementation prims) (verify vp prims.core message sig pk) =
      GeneralScheme.verifyInternal vp prims message sig pk := by simp [verify]

/-- All secret and public operations may be arbitrary deterministic primitives.
This establishes honest correctness, not a probabilistic security statement. -/
theorem honest_correct (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y] (message : List Byte) (skSeed : prims.SkSeed)
    (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) (randomizer : prims.Y) :
    simulateQ (implementation prims) (do
      let (pk, sk) ← keygen vp prims.core skSeed skPrf pkSeed
      let sig ← sign vp prims.core message sk randomizer
      verify vp prims.core message sig pk) = true := by
  simp only [simulateQ_bind, interpret_keygen, interpret_sign, interpret_verify]
  exact GeneralScheme.verifyInternal_signInternal vp prims message skSeed skPrf pkSeed randomizer

end ShrincsGolfCandidate.ShrincsFullOracle

#print axioms ShrincsGolfCandidate.ShrincsFullOracle.honest_correct
