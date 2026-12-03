/-
Portions adapted from the vendored SLHDSA WOTS, FORS, XMSS and general hypertree modules.
Copyright (c) 2026 Nicolas Consigny, Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original authors: Nicolas Consigny, Alexander Hicks, Bolton Bailey, Quang Dao.
-/

import ShrincsGolfCandidate.ShrincsFullOracle
import ShrincsGolfCandidate.ShrincsSha2

/-!
# Structural bounds including secret derivation

These bounds hold for every possible oracle response, not just the fixtures.
The unit is a typed primitive call. Variable-arity compression and message-hash
lowering still require their own weights before applying the competition limits.
-/

namespace ShrincsGolfCandidate.ShrincsFullOracle

open SLHDSA OracleComp

variable {p : Params}

private theorem calls_ofFnM {ι α : Type} {s : OracleSpec ι} {k : Nat}
    (g : Fin k → OracleComp s α) (budget : Fin k → Nat)
    (h : ∀ i, IsTotalQueryBound (g i) (budget i)) :
    IsTotalQueryBound (Vector.ofFnM g) (∑ i, budget i) := by
  induction k with
  | zero => rw [Vector.ofFnM_zero]; trivial
  | succ k ih =>
      rw [Vector.ofFnM_succ, Fin.sum_univ_castSucc]
      apply isTotalQueryBound_bind
        (ih (fun i => g i.castSucc) (fun i => budget i.castSucc) (fun i => h i.castSucc))
      intro xs
      simpa using isTotalQueryBound_bind (n₂ := 0) (h (Fin.last k))
        (fun a => show IsTotalQueryBound (pure (xs.push a) : OracleComp s _) 0 from trivial)

theorem publicProgram_calls (core : CorePrimitives p) {α : Type}
    (program : OracleComp (publicHashSpec core) α) {budget : Nat}
    (hbound : IsTotalQueryBound program budget) :
    IsTotalQueryBound (publicProgram core program) budget := by
  simpa [publicProgram] using hbound.simulateQ_of_step_le (step := 1)
    (impl := fun q => (query (spec := spec core) (.publicHash q) :
      Program core (publicHashSpec core q)))
    (fun q => by simp [IsTotalQueryBound])

theorem prf_calls (core : CorePrimitives p) (pk : core.PkSeed) (sk : core.SkSeed) (adrs : Adrs) :
    IsTotalQueryBound (prf core pk sk adrs) 1 := by simp [prf, IsTotalQueryBound]

theorem f_calls (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (x : core.Y) :
    IsTotalQueryBound (f core pk adrs x) 1 :=
  publicProgram_calls core _ (by simp [PublicHash.f, IsTotalQueryBound])

theorem h_calls (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (x y : core.Y) :
    IsTotalQueryBound (h core pk adrs x y) 1 :=
  publicProgram_calls core _ (by simp [PublicHash.h, IsTotalQueryBound])

theorem tl_calls (core : CorePrimitives p) (pk : core.PkSeed) (adrs : Adrs) (xs : List core.Y) :
    IsTotalQueryBound (tl core pk adrs xs) 1 :=
  publicProgram_calls core _ (by simp [PublicHash.tl, IsTotalQueryBound])

theorem wotsTops_calls (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : IsTotalQueryBound (wotsTops core sk pk adrs) (p.len * (1 + (p.w - 1))) := by
  simpa [wotsTops] using calls_ofFnM
    (fun i : Fin p.len => do
      let start ← prf core pk sk (wotsSkAdrs adrs i.val)
      publicProgram core (chainM core pk (wotsChainAdrs adrs i.val) start 0 (p.w - 1)))
    (fun _ => 1 + (p.w - 1)) (fun i =>
      isTotalQueryBound_bind (prf_calls core pk sk _) (fun start =>
        publicProgram_calls core _ (chainM_isTotalQueryBound core pk _ start 0 (p.w - 1))))

def leafCalls (p : Params) : Nat := p.len * (1 + (p.w - 1)) + 1

theorem wotsPk_calls (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : IsTotalQueryBound (wotsPk core sk pk adrs) (leafCalls p) :=
  isTotalQueryBound_bind (wotsTops_calls core sk pk adrs) fun tops => tl_calls core pk _ tops.toList

theorem xmssRoot_calls (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) : IsTotalQueryBound (xmssRoot core sk pk adrs)
      (2 ^ p.hp * leafCalls p + (2 ^ p.hp - 1)) := by
  simpa [xmssRoot] using PerfectMerkleTree.isTotalQueryBound_merkleRootM
    (xmssLeaf core sk pk adrs) (xmssNode core pk adrs) (leafCalls p) 1 p.hp 0
    (fun i => wotsPk_calls core sk pk _) (fun z i x y => h_calls core pk _ x y)

theorem keygen_calls (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (skSeed : core.SkSeed) (skPrf : core.SkPrf) (pkSeed : core.PkSeed) :
    IsTotalQueryBound (keygen vp core skSeed skPrf pkSeed)
      (2 ^ vp.params.hp * leafCalls vp.params + (2 ^ vp.params.hp - 1)) := by
  exact isTotalQueryBound_bind (n₂ := 0) (xmssRoot_calls core skSeed pkSeed _)
    (fun root => show IsTotalQueryBound
      (pure (PublicKeyCore.mk pkSeed root, SecretKeyCore.mk skSeed skPrf pkSeed root) :
        Program core _) 0 from trivial)

theorem forsLeaf_calls (core : CorePrimitives p) (sk : core.SkSeed) (pk : core.PkSeed)
    (adrs : Adrs) (index : Nat) : IsTotalQueryBound (forsLeaf core sk pk adrs index) 2 :=
  isTotalQueryBound_bind (prf_calls core pk sk _) fun secret => f_calls core pk _ secret

theorem forsSignature_calls (core : CorePrimitives p) (message : List Byte)
    (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    IsTotalQueryBound (forsSignature core message sk pk adrs)
      (p.k * ((2 ^ p.a - 1) * 2 + (2 ^ p.a - p.a - 1) + 1)) := by
  unfold forsSignature
  have hpaths (i : Fin p.k) := PerfectMerkleTree.isTotalQueryBound_intrinsicAuthPathM
    (forsLeaf core sk pk adrs) (forsNode core pk adrs) 2 1
    (i.val * 2 ^ p.a + forsIdx p message i.val) p.a
    (fun t => forsLeaf_calls core sk pk adrs t) (fun z t x y => h_calls core pk _ x y)
  have h := calls_ofFnM
    (fun i : Fin p.k => do
      let index := i.val * 2 ^ p.a + forsIdx p message i.val
      let path ← PerfectMerkleTree.intrinsicAuthPathM (forsLeaf core sk pk adrs)
        (forsNode core pk adrs) index p.a
      let secret ← prf core pk sk (forsSkAdrs adrs index)
      return ForsTreeSigCore.mk secret path)
    (fun _ => (2 ^ p.a - 1) * 2 + (2 ^ p.a - p.a - 1) + 1)
    (fun i => by
      simpa using isTotalQueryBound_bind (hpaths i) (fun path =>
        isTotalQueryBound_bind (n₂ := 0) (prf_calls core pk sk _)
          (fun secret => show IsTotalQueryBound (pure (ForsTreeSigCore.mk secret path) :
            Program core _) 0 from trivial)))
  simpa using h


theorem wotsSignature_calls (core : CorePrimitives p) (message : core.Y)
    (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) :
    IsTotalQueryBound (wotsSignature core message sk pk adrs) (p.len * (1 + (p.w - 1))) := by
  simpa [wotsSignature] using calls_ofFnM
    (fun i : Fin p.len => do
      let start ← prf core pk sk (wotsSkAdrs adrs i.val)
      publicProgram core (chainM core pk (wotsChainAdrs adrs i.val) start 0
        (chainStepsCore core message i.val)))
    (fun _ => 1 + (p.w - 1)) (fun i =>
      isTotalQueryBound_bind (prf_calls core pk sk _) (fun start =>
        publicProgram_calls core _
          ((chainM_isTotalQueryBound core pk _ start 0 _).mono (chainStepsCore_le core message _))))

def xmssSignatureCalls (p : Params) : Nat :=
  (2 ^ p.hp - 1) * leafCalls p + (2 ^ p.hp - p.hp - 1) + p.len * (1 + (p.w - 1))

def recoveryCalls (p : Params) : Nat := p.len * (p.w - 1) + 1 + p.hp

theorem xmssSignature_calls (core : CorePrimitives p) (message : core.Y)
    (sk : core.SkSeed) (pk : core.PkSeed) (adrs : Adrs) (index : Nat) :
    IsTotalQueryBound (xmssSignature core message sk pk adrs index) (xmssSignatureCalls p) := by
  have hpath := PerfectMerkleTree.isTotalQueryBound_intrinsicAuthPathM
    (xmssLeaf core sk pk adrs) (xmssNode core pk adrs) (leafCalls p) 1 index p.hp
    (fun i => wotsPk_calls core sk pk _) (fun z i x y => h_calls core pk _ x y)
  simpa [xmssSignature, xmssSignatureCalls] using isTotalQueryBound_bind hpath (fun path =>
    isTotalQueryBound_bind (n₂ := 0) (wotsSignature_calls core message sk pk _)
      (fun sig => show IsTotalQueryBound (pure (XmssSigCore.mk sig path) : Program core _) 0 from trivial))

theorem recovery_calls (core : CorePrimitives p) (message : core.Y) (pk : core.PkSeed)
    (adrs : Adrs) (index : Nat) (sig : XmssSig p core) :
    IsTotalQueryBound (publicProgram core (xmssPkFromSigM core index sig message pk adrs))
      (recoveryCalls p) := by
  apply publicProgram_calls
  apply (xmssPkFromSigM_isTotalQueryBound core index sig message pk adrs).mono
  have hsum : (∑ i : Fin p.len, (p.w - 1 - chainStepsCore core message i.val)) ≤ p.len * (p.w - 1) := by
    calc
      _ ≤ ∑ _i : Fin p.len, (p.w - 1) := Finset.sum_le_sum (fun i _ => Nat.sub_le _ _)
      _ = _ := by simp
  unfold recoveryCalls
  omega

theorem signLayers_calls (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (sk : core.SkSeed) (pk : core.PkSeed) (recoverFinal : Bool) (pos : LayerPosition vp)
    (layers : Nat) (remaining : pos.layer.val + layers = vp.params.d) (message : core.Y) :
    IsTotalQueryBound (signLayers vp core sk pk recoverFinal pos layers remaining message)
      (layers * (xmssSignatureCalls vp.params + recoveryCalls vp.params)) := by
  induction layers using Nat.twoStepInduction generalizing recoverFinal pos message with
  | zero => trivial
  | one =>
      cases recoverFinal with
      | false =>
          simp only [signLayers, Bool.false_eq_true, ↓reduceIte]
          have hs := isTotalQueryBound_bind (n₂ := 0)
            (xmssSignature_calls core message sk pk pos.toAdrs pos.leaf.val)
            (fun sig => show IsTotalQueryBound (pure #v[sig] : Program core _) 0 from trivial)
          exact hs.mono (by omega)
      | true =>
          simp only [signLayers, ↓reduceIte]
          simpa using isTotalQueryBound_bind
            (xmssSignature_calls core message sk pk pos.toAdrs pos.leaf.val) (fun sig =>
              isTotalQueryBound_bind (n₂ := 0) (recovery_calls core message pk pos.toAdrs pos.leaf.val sig)
                (fun _ => show IsTotalQueryBound (pure #v[sig] : Program core _) 0 from trivial))
  | more layers _ ih =>
      unfold signLayers
      have hb := isTotalQueryBound_bind
        (xmssSignature_calls core message sk pk pos.toAdrs pos.leaf.val) (fun sig =>
          isTotalQueryBound_bind (recovery_calls core message pk pos.toAdrs pos.leaf.val sig) (fun root =>
            isTotalQueryBound_bind (n₂ := 0) (ih false (pos.next (by omega)) (by simp; omega) root)
              (fun rest => show IsTotalQueryBound (pure (rest.insertIdx 0 sig) : Program core _) 0 from trivial)))
      convert hb using 1
      simp [Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, two_mul]

def signCalls (p : Params) : Nat :=
  2 + (p.k * ((2 ^ p.a - 1) * 2 + (2 ^ p.a - p.a - 1) + 1)) +
    (p.k * (p.a + 1) + 1) + p.d * (xmssSignatureCalls p + recoveryCalls p)

theorem sign_calls (vp : ValidatedParams) (core : CorePrimitives vp.params)
    (message : List Byte) (sk : SecretKeyCore core) (randomizer : core.Y) :
    IsTotalQueryBound (sign vp core message sk randomizer) (signCalls vp.params) := by
  unfold sign
  have hp : IsTotalQueryBound (prfmsg core sk.skPrf randomizer message) 1 := by
    simp [prfmsg, IsTotalQueryBound]
  have hh (r : core.Y) : IsTotalQueryBound
      (publicProgram core (PublicHash.hmsg core r sk.pkSeed sk.pkRoot message)) 1 :=
    publicProgram_calls core _ (by simp [PublicHash.hmsg, IsTotalQueryBound])
  have hb := isTotalQueryBound_bind hp (fun r =>
    isTotalQueryBound_bind (hh r) (fun digest =>
      isTotalQueryBound_bind (forsSignature_calls core (splitDigest vp.params digest).md.toList
        sk.skSeed sk.pkSeed (splitDigest vp.params digest).forsAdrs) (fun forsSig =>
        isTotalQueryBound_bind (publicProgram_calls core _ (forsPkFromSigM_isTotalQueryBound core forsSig
          (splitDigest vp.params digest).md.toList sk.pkSeed (splitDigest vp.params digest).forsAdrs))
          (fun forsPk => isTotalQueryBound_bind (n₂ := 0)
            (signLayers_calls vp core sk.skSeed sk.pkSeed (vp.params.d == 1)
              (LayerPosition.initial vp (splitDigest vp.params digest)) vp.params.d (by simp) forsPk)
            (fun htSig => show IsTotalQueryBound (pure (SignatureCore.mk r forsSig htSig) : Program core _) 0 from trivial)))))
  simpa only [hypertreeSign, signCalls, Nat.add_zero, ← Nat.add_assoc, Nat.reduceAdd] using hb

/-- A uniform primitive-call bound including message PRF and every secret leaf derivation. -/
theorem candidate1_sign_calls (message : List Byte) (sk : ShrincsSha2.SecretKey)
    (randomizer : ShrincsSha2.Node) :
    IsTotalQueryBound (sign ShrincsSha2.validated ShrincsSha2.primitives.core message sk randomizer)
      3014199 := sign_calls ShrincsSha2.validated ShrincsSha2.primitives.core message sk randomizer

/-- Candidate 1 keygen includes all 17,920 secret PRF calls. This is a call bound,
not the 292,351 compression limit, because T_35 costs more than a unary hash. -/
theorem candidate1_keygen_calls (skSeed skPrf pkSeed : ShrincsSha2.Node) :
    IsTotalQueryBound (keygen ShrincsSha2.validated ShrincsSha2.primitives.core
      skSeed skPrf pkSeed) 287743 :=
  keygen_calls ShrincsSha2.validated ShrincsSha2.primitives.core skSeed skPrf pkSeed

theorem candidate1_fors_calls (message : List Byte) (sk pk : ShrincsSha2.Node) (adrs : Adrs) :
    IsTotalQueryBound (forsSignature ShrincsSha2.primitives.core message sk pk adrs) 1572720 :=
  forsSignature_calls ShrincsSha2.primitives.core message sk pk adrs

end ShrincsGolfCandidate.ShrincsFullOracle

#print axioms ShrincsGolfCandidate.ShrincsFullOracle.candidate1_keygen_calls
#print axioms ShrincsGolfCandidate.ShrincsFullOracle.candidate1_fors_calls

#print axioms ShrincsGolfCandidate.ShrincsFullOracle.candidate1_sign_calls
