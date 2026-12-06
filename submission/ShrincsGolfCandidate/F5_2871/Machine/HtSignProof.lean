import ShrincsGolfCandidate.F5_2871.Machine.HtTreeSignProof

/-!
# F5_2871 RV64IM `ht_sign` Full Refinement Proof (`HtSignProof.lean`)

Composes `wotsLeafSign_spec`, `wotsEvalDigest_spec`, and `ht_tree_spec` across all 4 hypertree
layers `l = 0..3` on `SG_CODE_ht_sign` (`0x2364#64`, 196 insns), exporting:
- `htSignIdeal`: monadic oracle ideal returning `(totalBlocks, grindCalls, Option ((l : Fin 4) → HtLayerSig l))`
- `evalWithAnswerFn_htSignIdeal`: exact semantic equivalence with the 4 `signHtLayerF` calls,
  exact compression upper bound `≤ HT_DET_BLOCKS + w0 + w1 + w2 + w3` (`HT_DET_BLOCKS = 2,726,140`),
  and exact billed grind-call count matching `signCallsF`.
- `htSignIdeal_bounded`: `AllQueriesBounded (htSignIdeal skSeed pos rBgs)`.
- `htSign_spec`: `SimRun signImage` refinement with `c.blocks = res.1`, `res.2.1 ≤ c.calls`,
  `c.steps ≤ 8_500_000_000`, `c.cycles ≤ 28_000_000_000`, exact `NARR` + `ADDR_CTRS` layout on
  success, and `a0 = 0 / 1` status code.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.HtSignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.F5_2871.Machine.BgsSignProof
open ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof

set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

private theorem SimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop}
    {Q : MachineState → β → ExecCost → Prop}
    (h₁ : SimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    SimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl (by rintro u b c ⟨_, _, _, _, _, _, hq, _, rfl⟩ _; exact hq)

private theorem SimRun.bind_pure {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (f : α → β) (h : SimRun image s ideal m P) :
    SimRun image s (ideal >>= fun a => pure (f a)) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  simpa only [← map_eq_pure_bind] using h.map f

/-! ### Section 1: Monadic Ideals & Exact Semantics / Compression / Call Bounds -/

abbrev HT_DET_BLOCKS : Nat := 2726140

def htLayerDetBlocks (l : Fin 4) : Nat := wotsLeafBlocks l + htTreeBlocks l

theorem htLayerDetBlocks_sum :
    htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) +
    htLayerDetBlocks (2 : Fin 4) + htLayerDetBlocks (3 : Fin 4) = HT_DET_BLOCKS := by decide

theorem htCtrCap_eq_gm_succ (l : Fin 4) : htCtrCap l = htGm l + 1 := by
  fin_cases l <;> decide

theorem htCtrCap_le_pow24 (l : Fin 4) : htCtrCap l ≤ 2 ^ 24 := by
  fin_cases l <;> decide

theorem htCtrCap_le_powBits (l : Fin 4) : htCtrCap l ≤ 2 ^ htCtrBits l := by
  fin_cases l <;> decide

def htGrindIdeal (l : Fin 4) (lf : Nat) (ta : Word) (claim : BitVec 256) (target : Nat) :
    Nat → Nat → Nat → OracleComp HashSpec (Nat × Option (Nat × BitVec 256))
  | 0, _, acc => pure (acc, none)
  | rem + 1, ctr, acc =>
    qQuery (reqWotsDigest l.val lf ctr ta claim) >>= fun ans =>
    if wotsAcceptAns l ans target then pure (acc + 1, some (ctr, ans))
    else htGrindIdeal l lf ta claim target rem (ctr + 1) (acc + 1)

def htSignLayerIdeal (skSeed : Node) (pos : Nat) (l : Fin 4) (claim : BitVec 256) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig l × BitVec 256)) :=
  let lf := htLeafIdx pos l
  let ta := htTreeAddr pos l
  wotsLeafSignIdeal skSeed l (lf ^^^ 1) ta false (fun _ => 0) >>= fun auth0Res =>
  let auth0 := auth0Res.1
  let target := carryTarget l auth0
  htGrindIdeal l lf ta claim target (htCtrCap l) 0 0 >>= fun gr =>
  match gr.2 with
  | none => pure (wotsLeafBlocks l + gr.1, gr.1, none)
  | some (ctr, ans) =>
    let w := merkleWords ans
    let dig : Fin (htL l) → Nat := fun c => extractDigitC l w.1 w.2 c
    htTreeIdeal skSeed l lf ta auth0 dig >>= fun tr =>
    pure (htLayerDetBlocks l + gr.1, gr.1,
      some ({ wots := tr.1, auth := tr.2.1, ctr := BitVec.ofNat (htCtrBits l) ctr }, tr.2.2))

def mkHtFn (ls0 : HtLayerSig (0 : Fin 4)) (ls1 : HtLayerSig (1 : Fin 4))
    (ls2 : HtLayerSig (2 : Fin 4)) (ls3 : HtLayerSig (3 : Fin 4)) :
    (l : Fin 4) → HtLayerSig l
  | ⟨0, _⟩ => ls0
  | ⟨1, _⟩ => ls1
  | ⟨2, _⟩ => ls2
  | ⟨3, _⟩ => ls3

def htSignIdeal (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) :
    OracleComp HashSpec (Nat × Nat × Option ((l : Fin 4) → HtLayerSig l)) :=
  htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
  match o0.2.2 with
  | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
  | some (ls0, r0) =>
    htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
    match o1.2.2 with
    | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
    | some (ls1, r1) =>
      htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
      match o2.2.2 with
      | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls2, r2) =>
        htSignLayerIdeal skSeed pos (3 : Fin 4) r2 >>= fun o3 =>
        match o3.2.2 with
        | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls3, _r3) =>
          pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))

attribute [irreducible] htSignIdeal

theorem htSignIdeal_eq (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) :
    htSignIdeal skSeed pos rBgs =
      (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
      match o0.2.2 with
      | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls0, r0) =>
        htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
        match o1.2.2 with
        | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls1, r1) =>
          htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
          match o2.2.2 with
          | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
          | some (ls2, r2) =>
            htSignLayerIdeal skSeed pos (3 : Fin 4) r2 >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some (ls3, _r3) =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))) := by
  unfold htSignIdeal; rfl

private theorem evalWithAnswerFn_htGrindIdeal (h : Hash) (l : Fin 4) (lf : Nat) (ta : Word)
    (claim : BitVec 256) (target : Nat) :
    ∀ (rem ctr acc : Nat),
      let pred := fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c ta claim)) target
      evalWithAnswerFn h (htGrindIdeal l lf ta claim target rem ctr acc) =
        (acc + findCtrSteps pred rem ctr,
         (findCtrAux pred rem ctr).map (fun c => (c, h (reqWotsDigest l.val lf c ta claim)))) := by
  intro rem; induction rem with
  | zero =>
    intro ctr acc; simp [htGrindIdeal, findCtrSteps, findCtrAux]
  | succ rem ih =>
    intro ctr acc
    unfold htGrindIdeal findCtrSteps findCtrAux
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    by_cases hacc : wotsAcceptAns l (h (reqWotsDigest l.val lf ctr ta claim)) target = true
    · rw [if_pos hacc, if_pos hacc, if_pos hacc, evalWithAnswerFn_pure, Option.map_some]
    · rw [if_neg hacc, if_neg hacc, if_neg hacc]
      have hrec := ih (ctr + 1) (acc + 1)
      dsimp only at hrec
      rw [hrec]
      exact Prod.ext (by omega) rfl

private theorem htGrindIdeal_bounded (l : Fin 4) (lf : Nat) (ta : Word) (claim : BitVec 256)
    (target : Nat) :
    ∀ rem ctr acc, AllQueriesBounded (htGrindIdeal l lf ta claim target rem ctr acc) := by
  intro rem; induction rem with
  | zero => intro _ _; exact trivial
  | succ rem ih =>
    intro ctr acc; unfold htGrindIdeal
    refine allQueriesBounded_bind ⟨show (0 : Nat) < 6 by decide, fun _ => trivial⟩ fun ans => ?_
    split
    · exact trivial
    · exact ih (ctr + 1) (acc + 1)

private theorem htTargetF_eq_wotsLeaf (h : Hash) (skSeed : Node) (pos : Nat) (l : Fin 4) :
    htTargetF h skSeed pos l =
      carryTarget l (wotsLeafF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1)) := by
  unfold htTargetF xmssAuthF authZero xmssNodeMF; simp

private theorem evalWithAnswerFn_htSignLayerIdeal (h : Hash) (skSeed : Node) (pos : Nat)
    (l : Fin 4) (claim : BitVec 256) :
    let lf := htLeafIdx pos l
    let ta := htTreeAddr pos l
    let target := htTargetF h skSeed pos l
    let grSteps := findCtrSteps (fun c => wotsAcceptAns l (h (reqWotsDigest l.val lf c ta claim)) target) (htGm l + 1) 0
    let out := evalWithAnswerFn h (htSignLayerIdeal skSeed pos l claim)
    out.2.1 = grSteps ∧
    out.2.2 = signHtLayerF h skSeed pos l claim ∧
    out.1 = (if (signHtLayerF h skSeed pos l claim).isSome then htLayerDetBlocks l else wotsLeafBlocks l) + grSteps := by
  dsimp only
  unfold htSignLayerIdeal
  simp only [evalWithAnswerFn_bind]
  have hleaf := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed l (htLeafIdx pos l ^^^ 1)
    (htTreeAddr pos l) false (fun _ => 0) (fun h => by cases h)).1
  have htgt : carryTarget l (evalWithAnswerFn h (wotsLeafSignIdeal skSeed l (htLeafIdx pos l ^^^ 1)
      (htTreeAddr pos l) false (fun _ => 0))).1 = htTargetF h skSeed pos l := by
    rw [hleaf, htTargetF_eq_wotsLeaf]
  rw [htgt, htCtrCap_eq_gm_succ l, evalWithAnswerFn_htGrindIdeal]
  simp only [Nat.zero_add]
  have hfc_def : findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) claim (htTargetF h skSeed pos l) =
      findCtrAux (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) claim))
        (htTargetF h skSeed pos l)) (htGm l + 1) 0 := rfl
  cases hfc : findCtrAux (fun c => wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) claim))
      (htTargetF h skSeed pos l)) (htGm l + 1) 0 with
  | none =>
    have hsnone : signHtLayerF h skSeed pos l claim = none := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hsnone]
    simp only [Option.map_none, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      and_self, true_and]
  | some ctr =>
    have hssome : signHtLayerF h skSeed pos l claim = some ({
        wots := fun c =>
          let w := merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))
          wotsChainF h l (htLeafIdx pos l) c.val (htTreeAddr pos l) 0
            (loNodeC (h (reqPrfWots l.val (htLeafIdx pos l) c.val (htTreeAddr pos l) skSeed)))
            (extractDigitC l w.1 w.2 c)
        auth := fun k =>
          if k.val = 0 then carryClear l (xmssAuthF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l) k)
          else xmssAuthF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l) k
        ctr := BitVec.ofNat (htCtrBits l) ctr
      }, xmssRoot256F h skSeed l (htTreeAddr pos l)) := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hssome]
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte]
    have hspec := findCtrAux_spec _ (htGm l + 1) 0 ctr hfc
    have hacc : wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))
        (htTargetF h skSeed pos l) = true := hspec.2.2.1
    have hval : wotsValidC l (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).1
        (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).2 = true := by
      unfold wotsAcceptAns wotsAcceptC at hacc
      exact (Bool.and_eq_true _ _ |>.mp hacc).1
    have hlf_lt : htLeafIdx pos l < 2 ^ htH l := Nat.mod_lt _ (by positivity)
    obtain ⟨hw, ha, hr⟩ := evalWithAnswerFn_htTreeIdeal h skSeed l (htLeafIdx pos l) hlf_lt
      (htTreeAddr pos l) _ (fun c => extractDigitC l _ _ c) hleaf
      (fun c => extractDigitC_le_max l _ _ hval c)
    refine ⟨trivial, ?_, trivial⟩
    congr 1; apply Prod.ext
    · have hw' : (evalWithAnswerFn h (htTreeIdeal skSeed l (htLeafIdx pos l) (htTreeAddr pos l)
          (evalWithAnswerFn h (wotsLeafSignIdeal skSeed l (htLeafIdx pos l ^^^ 1) (htTreeAddr pos l) false fun _ => 0)).1
          fun c => extractDigitC l (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).1
            (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).2 c)).1 =
        (fun c => wotsChainF h l (htLeafIdx pos l) c.val (htTreeAddr pos l) 0
          (loNodeC (h (reqPrfWots l.val (htLeafIdx pos l) c.val (htTreeAddr pos l) skSeed)))
          (extractDigitC l (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).1
            (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).2 c)) := funext hw
      have ha' : (evalWithAnswerFn h (htTreeIdeal skSeed l (htLeafIdx pos l) (htTreeAddr pos l)
          (evalWithAnswerFn h (wotsLeafSignIdeal skSeed l (htLeafIdx pos l ^^^ 1) (htTreeAddr pos l) false fun _ => 0)).1
          fun c => extractDigitC l (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).1
            (merkleWords (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) claim))).2 c)).2.1 =
        (fun k => if k.val = 0 then carryClear l (xmssAuthF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l) k)
          else xmssAuthF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l) k) := funext ha
      rw [hw', ha']
    · exact hr

private theorem htSignLayerIdeal_bounded (skSeed : Node) (pos : Nat) (l : Fin 4) (claim : BitVec 256) :
    AllQueriesBounded (htSignLayerIdeal skSeed pos l claim) := by
  unfold htSignLayerIdeal
  refine allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun auth0Res => ?_
  refine allQueriesBounded_bind (htGrindIdeal_bounded ..) fun gr => ?_
  cases gr.2 with
  | none => exact trivial
  | some p => exact allQueriesBounded_bind (htTreeIdeal_bounded ..) fun _ => trivial

theorem htSignIdeal_bounded (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) :
    AllQueriesBounded (htSignIdeal skSeed pos rBgs) := by
  rw [htSignIdeal_eq]
  refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o0 => ?_
  cases o0.2.2 with
  | none => exact trivial
  | some p0 =>
    refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o1 => ?_
    cases o1.2.2 with
    | none => exact trivial
    | some p1 =>
      refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o2 => ?_
      cases o2.2.2 with
      | none => exact trivial
      | some p2 =>
        refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o3 => ?_
        cases o3.2.2 <;> exact trivial

/-- Exact semantics, compression upper bound, and billed grind-call count of `htSignIdeal`. -/
theorem evalWithAnswerFn_htSignIdeal (h : Hash) (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) :
    let out := evalWithAnswerFn h (htSignIdeal skSeed pos rBgs)
    let r0 := xmssRoot256F h skSeed ⟨0, by decide⟩ (htTreeAddr pos ⟨0, by decide⟩)
    let r1 := xmssRoot256F h skSeed ⟨1, by decide⟩ (htTreeAddr pos ⟨1, by decide⟩)
    let r2 := xmssRoot256F h skSeed ⟨2, by decide⟩ (htTreeAddr pos ⟨2, by decide⟩)
    let w0 := findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
      (h (reqWotsDigest 0 (htLeafIdx pos ⟨0, by decide⟩) c (htTreeAddr pos ⟨0, by decide⟩) rBgs))
      (htTargetF h skSeed pos ⟨0, by decide⟩)) (htGm ⟨0, by decide⟩ + 1) 0
    let w1 := findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
      (h (reqWotsDigest 1 (htLeafIdx pos ⟨1, by decide⟩) c (htTreeAddr pos ⟨1, by decide⟩) r0))
      (htTargetF h skSeed pos ⟨1, by decide⟩)) (htGm ⟨1, by decide⟩ + 1) 0
    let w2 := findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
      (h (reqWotsDigest 2 (htLeafIdx pos ⟨2, by decide⟩) c (htTreeAddr pos ⟨2, by decide⟩) r1))
      (htTargetF h skSeed pos ⟨2, by decide⟩)) (htGm ⟨2, by decide⟩ + 1) 0
    let w3 := findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
      (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) r2))
      (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0
    out.2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos ⟨0, by decide⟩ rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos ⟨1, by decide⟩ r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos ⟨2, by decide⟩ r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos ⟨3, by decide⟩ r2'
        pure (mkHtFn ls0 ls1 ls2 ls3)) ∧
    out.1 ≤ HT_DET_BLOCKS + w0 + w1 + w2 + w3 ∧
    out.2.1 =
      (match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx pos ⟨0, by decide⟩) (htTreeAddr pos ⟨0, by decide⟩) rBgs (htTargetF h skSeed pos ⟨0, by decide⟩) with
       | none => w0
       | some _ =>
         match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx pos ⟨1, by decide⟩) (htTreeAddr pos ⟨1, by decide⟩) r0 (htTargetF h skSeed pos ⟨1, by decide⟩) with
         | none => w0 + w1
         | some _ =>
           match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx pos ⟨2, by decide⟩) (htTreeAddr pos ⟨2, by decide⟩) r1 (htTargetF h skSeed pos ⟨2, by decide⟩) with
           | none => w0 + w1 + w2
           | some _ => w0 + w1 + w2 + w3) := by
  have hsum := htLayerDetBlocks_sum
  have hle_wb : ∀ l : Fin 4, wotsLeafBlocks l ≤ htLayerDetBlocks l := fun l => Nat.le_add_right _ _
  have hsign_root : ∀ (l : Fin 4) (cl : BitVec 256) (ls : HtLayerSig l) (rt : BitVec 256),
      signHtLayerF h skSeed pos l cl = some (ls, rt) → rt = xmssRoot256F h skSeed l (htTreeAddr pos l) := by
    intro l cl ls rt hs; unfold signHtLayerF at hs; dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
    cases hf : findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) with
    | none => rw [hf] at hs; cases hs
    | some c => rw [hf] at hs; cases hs; rfl
  have hsign_isNone : ∀ (l : Fin 4) (cl : BitVec 256),
      signHtLayerF h skSeed pos l cl = none ↔
        findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) = none := by
    intro l cl; unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) <;> simp
  dsimp only
  change (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs)).2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos (0 : Fin 4) rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos (1 : Fin 4) r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos (2 : Fin 4) r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos (3 : Fin 4) r2'
        pure (mkHtFn ls0 ls1 ls2 ls3)) ∧
    (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs)).1 ≤ HT_DET_BLOCKS +
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
        (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
        (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
        (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
          (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
        (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
        (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
          (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
        (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
        (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
          (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
        (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 ∧
    (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs)).2.1 =
      (match findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) with
       | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
           (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
           (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0
       | some _ =>
         match findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4))
             (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))) (htTargetF h skSeed pos (1 : Fin 4)) with
         | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
             (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
             (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
           findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
             (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
               (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
             (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0
         | some _ =>
           match findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4))
               (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))) (htTargetF h skSeed pos (2 : Fin 4)) with
           | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0
           | some _ => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
               (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
                 (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
               (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0)
  have hdo : ∀ (m0 : Option (HtLayerSig (0 : Fin 4) × BitVec 256))
      (f1 : BitVec 256 → Option (HtLayerSig (1 : Fin 4) × BitVec 256))
      (f2 : BitVec 256 → Option (HtLayerSig (2 : Fin 4) × BitVec 256))
      (f3 : BitVec 256 → Option (HtLayerSig (3 : Fin 4) × BitVec 256)),
      (do let (ls0, r0') ← m0; let (ls1, r1') ← f1 r0'; let (ls2, r2') ← f2 r1'; let (ls3, _) ← f3 r2';
          pure (mkHtFn ls0 ls1 ls2 ls3)) =
      (match m0 with
       | none => none
       | some (ls0, r0') =>
         match f1 r0' with
         | none => none
         | some (ls1, r1') =>
           match f2 r1' with
           | none => none
           | some (ls2, r2') =>
             match f3 r2' with
             | none => none
             | some (ls3, _) => some (mkHtFn ls0 ls1 ls2 ls3)) := by
    intro m0 f1 f2 f3
    cases m0 with
    | none => rfl
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; dsimp only [Bind.bind, Option.bind]
      cases f1 r0 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; dsimp only [Bind.bind, Option.bind]
        cases f2 r1 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; dsimp only [Bind.bind, Option.bind]
          cases f3 r2 with
          | none => rfl
          | some p3 => rcases p3 with ⟨ls3, r3⟩; rfl
  rw [hdo, htSignIdeal_eq, evalWithAnswerFn_bind]
  obtain ⟨h0_gr, h0_res, h0_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (0 : Fin 4) rBgs
  rw [h0_res]
  cases hs0 : signHtLayerF h skSeed pos (0 : Fin 4) rBgs with
  | none =>
    rw [hs0] at h0_blk
    have hfn0 := (hsign_isNone (0 : Fin 4) rBgs).mp hs0
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalWithAnswerFn_pure]
    · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0_blk ⊢
      have := hle_wb (0 : Fin 4); omega
    · simp only [evalWithAnswerFn_pure, hfn0, h0_gr]
  | some p0 =>
    rcases p0 with ⟨ls0, r0'⟩
    have hr0_eq : r0' = xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)) :=
      hsign_root (0 : Fin 4) rBgs ls0 r0' hs0
    have hfn0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) ≠ none := fun hn => by
      have := (hsign_isNone (0 : Fin 4) rBgs).mpr hn; rw [hs0] at this; cases this
    cases hfc0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) with
    | none => exact absurd hfc0 hfn0
    | some c0 =>
      subst hr0_eq
      rw [hs0] at h0_blk
      simp only [Option.isSome_some, ↓reduceIte] at h0_blk
      dsimp only; rw [evalWithAnswerFn_bind]
      obtain ⟨h1_gr, h1_res, h1_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (1 : Fin 4) _
      rw [h1_res]
      cases hs1 : signHtLayerF h skSeed pos (1 : Fin 4) _ with
      | none =>
        rw [hs1] at h1_blk
        have hfn1 := (hsign_isNone (1 : Fin 4) _).mp hs1
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalWithAnswerFn_pure]
        · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1_blk ⊢
          have := hle_wb (1 : Fin 4); omega
        · simp only [evalWithAnswerFn_pure, hfn1, h0_gr, h1_gr]
      | some p1 =>
        rcases p1 with ⟨ls1, r1'⟩
        have hr1_eq : r1' = xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)) :=
          hsign_root (1 : Fin 4) _ ls1 r1' hs1
        have hfn1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) ≠ none := fun hn => by
          have := (hsign_isNone (1 : Fin 4) _).mpr hn; rw [hs1] at this; cases this
        cases hfc1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) with
        | none => exact absurd hfc1 hfn1
        | some c1 =>
          subst hr1_eq
          rw [hs1] at h1_blk
          simp only [Option.isSome_some, ↓reduceIte] at h1_blk
          dsimp only; rw [evalWithAnswerFn_bind]
          obtain ⟨h2_gr, h2_res, h2_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (2 : Fin 4) _
          rw [h2_res]
          cases hs2 : signHtLayerF h skSeed pos (2 : Fin 4) _ with
          | none =>
            rw [hs2] at h2_blk
            have hfn2 := (hsign_isNone (2 : Fin 4) _).mp hs2
            refine ⟨?_, ?_, ?_⟩
            · simp only [evalWithAnswerFn_pure]
            · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2_blk ⊢
              have := hle_wb (2 : Fin 4); omega
            · simp only [evalWithAnswerFn_pure, hfn2, h0_gr, h1_gr, h2_gr]
          | some p2 =>
            rcases p2 with ⟨ls2, r2'⟩
            have hr2_eq : r2' = xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)) :=
              hsign_root (2 : Fin 4) _ ls2 r2' hs2
            have hfn2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) ≠ none := fun hn => by
              have := (hsign_isNone (2 : Fin 4) _).mpr hn; rw [hs2] at this; cases this
            cases hfc2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) with
            | none => exact absurd hfc2 hfn2
            | some c2 =>
              subst hr2_eq
              rw [hs2] at h2_blk
              simp only [Option.isSome_some, ↓reduceIte] at h2_blk
              dsimp only; rw [evalWithAnswerFn_bind]
              obtain ⟨h3_gr, h3_res, h3_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (3 : Fin 4) _
              rw [h3_res]
              cases hs3 : signHtLayerF h skSeed pos (3 : Fin 4) _ with
              | none =>
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [evalWithAnswerFn_pure]
                · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h3_blk ⊢
                  have := hle_wb (3 : Fin 4); omega
                · simp only [evalWithAnswerFn_pure, h0_gr, h1_gr, h2_gr, h3_gr]
              | some p3 =>
                rcases p3 with ⟨ls3, r3'⟩
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [evalWithAnswerFn_pure]
                · simp only [evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte] at h3_blk ⊢
                  omega
                · simp only [evalWithAnswerFn_pure, h0_gr, h1_gr, h2_gr, h3_gr]

/-! ### Section 1b: Layer 3 from the top-tree table (2869) -/

/-- Heap index of the level-`k` authentication node of top-layer leaf `lf`. -/
def topAuthIdx (lf k : Nat) : Nat := ((256 + lf) >>> k) ^^^ 1

theorem topAuthIdx_eq : ∀ lf, lf < 256 → ∀ k, k < 8 →
    topAuthIdx lf k = 2 ^ (8 - k) + ((lf / 2 ^ k) ^^^ 1) ∧ (lf / 2 ^ k) ^^^ 1 < 2 ^ (8 - k) := by
  unfold topAuthIdx; decide

/-- `auth[l][k]` read from the table, carry-cleared at `k = 0` and gate-cleared at `k = 7` (used at `l = 3`). -/
def topAuthOfL (l : Fin 4) (T : Nat → NodeM) (lf : Nat) (k : Fin (htH l)) : NodeM :=
  if k.val = 0 then carryClear l (T (topAuthIdx lf k.val))
  else if k.val = 7 then GateCarry.gateClear (T (topAuthIdx lf k.val))
  else T (topAuthIdx lf k.val)

/-- Layer `l` (used at `l = 3`) with the top table `T`: `auth0` and the authentication path come from
the table; only leaf `lf` is recomputed (record mode) for its WOTS signature. -/
def htSignTopIdealL (skSeed : Node) (pos : Nat) (l : Fin 4) (claim : BitVec 256) (T : Nat → NodeM) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig l)) :=
  htGrindIdeal l (htLeafIdx pos l) (htTreeAddr pos l) claim
    (carryTarget l (T (256 + (htLeafIdx pos l ^^^ 1)))) (htCtrCap l) 0 0 >>= fun gr =>
  match gr.2 with
  | none => pure (gr.1, gr.1, none)
  | some (ctr, ans) =>
    wotsLeafSignIdeal skSeed l (htLeafIdx pos l) (htTreeAddr pos l) true
      (fun c => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c) >>= fun res =>
    pure (wotsLeafBlocks l + gr.1, gr.1,
      some { wots := res.2, auth := topAuthOfL l T (htLeafIdx pos l),
             ctr := BitVec.ofNat (htCtrBits l) ctr })

abbrev topAuthOf (T : Nat → NodeM) (lf : Nat) : Fin (htH (3 : Fin 4)) → NodeM := topAuthOfL (3 : Fin 4) T lf

abbrev htSignTopIdeal (skSeed : Node) (pos : Nat) (claim : BitVec 256) (T : Nat → NodeM) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig (3 : Fin 4))) :=
  htSignTopIdealL skSeed pos (3 : Fin 4) claim T

/-- The table hypothesis: slot `2^(8-k) + p` holds top-tree node `(k, p)`. -/
def TopTblGood (h : Hash) (skSeed : Node) (T : Nat → NodeM) : Prop :=
  ∀ k p, k ≤ 7 → p < 2 ^ (8 - k) → T (2 ^ (8 - k) + p) = xmssNodeMF h skSeed (3 : Fin 4) 0#64 k p

/-- The spec's layer-3 authentication path (carry-cleared at level 0). -/
def specAuth3 (h : Hash) (skSeed : Node) (pos : Nat) (j : Fin (htH (3 : Fin 4))) : NodeM :=
  if j.val = 0 then carryClear (3 : Fin 4) (xmssAuthF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) (htLeafIdx pos (3 : Fin 4)) j)
  else xmssAuthF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) (htLeafIdx pos (3 : Fin 4)) j

private theorem topAuthOf_eq (h : Hash) (skSeed : Node) (T : Nat → NodeM) (hT : TopTblGood h skSeed T)
    (pos : Nat) (hpos : pos < BGS_POS) (k : Fin (htH (3 : Fin 4))) :
    topAuthOf T (htLeafIdx pos (3 : Fin 4)) k =
      if k.val = 7 then GateCarry.gateClear (specAuth3 h skSeed pos k) else specAuth3 h skSeed pos k := by
  have hlf : htLeafIdx pos (3 : Fin 4) < 256 := Nat.mod_lt _ (by decide)
  have hk8 : k.val < 8 := k.isLt
  obtain ⟨hidx, hlt⟩ := topAuthIdx_eq _ hlf k.val hk8
  have htz : htTreeAddr pos (3 : Fin 4) = 0#64 := htTreeAddr_top_zero pos hpos
  have hval : T (topAuthIdx (htLeafIdx pos (3 : Fin 4)) k.val) =
      xmssAuthF h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4)) (htLeafIdx pos (3 : Fin 4)) k := by
    rw [hidx, hT k.val _ (by omega) hlt, htz]; rfl
  unfold topAuthOf topAuthOfL specAuth3
  by_cases h0 : k.val = 0
  · rw [if_pos h0, if_neg (show ¬ k.val = 7 by omega), if_pos h0, hval]
  · by_cases h7 : k.val = 7
    · rw [if_neg h0, if_pos h7, if_pos h7, if_neg h0, hval]
    · rw [if_neg h0, if_neg h7, if_neg h7, if_neg h0, hval]

private theorem evalWithAnswerFn_htSignTopIdeal (h : Hash) (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS)
    (claim : BitVec 256) (T : Nat → NodeM) (hT : TopTblGood h skSeed T) :
    let grSteps := findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val
      (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) claim)) (htTargetF h skSeed pos (3 : Fin 4)))
      (htGm (3 : Fin 4) + 1) 0
    let out := evalWithAnswerFn h (htSignTopIdeal skSeed pos claim T)
    out.2.1 = grSteps ∧
    out.2.2 = (signHtLayerF h skSeed pos (3 : Fin 4) claim).map (fun p => gateClearLayer p.1) ∧
    out.1 = (if (signHtLayerF h skSeed pos (3 : Fin 4) claim).isSome then wotsLeafBlocks (3 : Fin 4) else 0) +
      grSteps := by
  dsimp only
  have hlf : htLeafIdx pos (3 : Fin 4) < 256 := Nat.mod_lt _ (by decide)
  have hxor : htLeafIdx pos (3 : Fin 4) ^^^ 1 < 256 := Nat.xor_lt_two_pow (n := 8) hlf (by decide)
  have htgt : carryTarget (3 : Fin 4) (T (256 + (htLeafIdx pos (3 : Fin 4) ^^^ 1))) =
      htTargetF h skSeed pos (3 : Fin 4) := by
    have h0 := hT 0 (htLeafIdx pos (3 : Fin 4) ^^^ 1) (by decide) (by simpa using hxor)
    simp only [Nat.sub_zero, show (2 : Nat) ^ 8 = 256 from rfl] at h0
    have htz : htTreeAddr pos (3 : Fin 4) = 0#64 := htTreeAddr_top_zero pos hpos
    rw [h0, htTargetF_eq_wotsLeaf, htz]; rfl
  unfold htSignTopIdeal htSignTopIdealL
  simp only [evalWithAnswerFn_bind]
  rw [htgt, htCtrCap_eq_gm_succ, evalWithAnswerFn_htGrindIdeal]
  simp only [Nat.zero_add]
  have hfc_def : findWotsCtrF h (3 : Fin 4) (htLeafIdx pos (3 : Fin 4)) (htTreeAddr pos (3 : Fin 4)) claim
      (htTargetF h skSeed pos (3 : Fin 4)) =
      findCtrAux (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c
        (htTreeAddr pos (3 : Fin 4)) claim)) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 := rfl
  cases hfc : findCtrAux (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c
      (htTreeAddr pos (3 : Fin 4)) claim)) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 with
  | none =>
    have hsnone : signHtLayerF h skSeed pos (3 : Fin 4) claim = none := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hsnone]
    simp only [Option.map_none, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      and_self, true_and, Nat.zero_add]
  | some ctr =>
    set ans := h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) ctr (htTreeAddr pos (3 : Fin 4)) claim) with hans
    set dig : Fin (htL (3 : Fin 4)) → Nat := fun c => extractDigitC (3 : Fin 4) (merkleWords ans).1 (merkleWords ans).2 c with hdig
    have hssome : signHtLayerF h skSeed pos (3 : Fin 4) claim = some ({
        wots := fun c => wotsChainF h (3 : Fin 4) (htLeafIdx pos (3 : Fin 4)) c.val (htTreeAddr pos (3 : Fin 4)) 0
            (loNodeC (h (reqPrfWots (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c.val (htTreeAddr pos (3 : Fin 4)) skSeed)))
            (dig c)
        auth := specAuth3 h skSeed pos
        ctr := BitVec.ofNat (htCtrBits (3 : Fin 4)) ctr
      }, xmssRoot256F h skSeed (3 : Fin 4) (htTreeAddr pos (3 : Fin 4))) := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]; rfl
    rw [hssome]
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte]
    have hspec := findCtrAux_spec _ (htGm (3 : Fin 4) + 1) 0 ctr hfc
    have hacc : wotsAcceptAns (3 : Fin 4) ans (htTargetF h skSeed pos (3 : Fin 4)) = true := hspec.2.2.1
    have hval : wotsValidC (3 : Fin 4) (merkleWords ans).1 (merkleWords ans).2 = true := by
      unfold wotsAcceptAns wotsAcceptC at hacc
      exact (Bool.and_eq_true _ _ |>.mp hacc).1
    have hrec := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed (3 : Fin 4) (htLeafIdx pos (3 : Fin 4))
      (htTreeAddr pos (3 : Fin 4)) true dig (fun _ c => extractDigitC_le_max (3 : Fin 4) _ _ hval c)).2 rfl
    have hw : (evalWithAnswerFn h (wotsLeafSignIdeal skSeed (3 : Fin 4) (htLeafIdx pos (3 : Fin 4))
        (htTreeAddr pos (3 : Fin 4)) true dig)).2 = fun c => wotsChainF h (3 : Fin 4) (htLeafIdx pos (3 : Fin 4)) c.val
          (htTreeAddr pos (3 : Fin 4)) 0
          (loNodeC (h (reqPrfWots (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c.val (htTreeAddr pos (3 : Fin 4)) skSeed)))
          (dig c) := funext hrec
    have ha : topAuthOfL (3 : Fin 4) T (htLeafIdx pos (3 : Fin 4)) =
        fun k => if k.val = 7 then GateCarry.gateClear (specAuth3 h skSeed pos k) else specAuth3 h skSeed pos k :=
      funext (topAuthOf_eq h skSeed T hT pos hpos)
    refine ⟨trivial, ?_, trivial⟩
    rw [hw, ha]; rfl

private theorem htSignTopIdeal_bounded (skSeed : Node) (pos : Nat) (claim : BitVec 256) (T : Nat → NodeM) :
    AllQueriesBounded (htSignTopIdeal skSeed pos claim T) := by
  unfold htSignTopIdeal htSignTopIdealL
  refine allQueriesBounded_bind (htGrindIdeal_bounded ..) fun gr => ?_
  cases gr.2 with
  | none => exact trivial
  | some p => exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => trivial

/-- The 2869 hypertree ideal: layers 0..2 as before, layer 3 from the table. -/
def htSignIdealT (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) (T : Nat → NodeM) :
    OracleComp HashSpec (Nat × Nat × Option ((l : Fin 4) → HtLayerSig l)) :=
  htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
  match o0.2.2 with
  | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
  | some (ls0, r0) =>
    htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
    match o1.2.2 with
    | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
    | some (ls1, r1) =>
      htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
      match o2.2.2 with
      | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls2, r2) =>
        htSignTopIdeal skSeed pos r2 T >>= fun o3 =>
        match o3.2.2 with
        | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some ls3 =>
          pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))

attribute [irreducible] htSignIdealT

theorem htSignIdealT_eq (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) (T : Nat → NodeM) :
    htSignIdealT skSeed pos rBgs T =
      (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
      match o0.2.2 with
      | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls0, r0) =>
        htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
        match o1.2.2 with
        | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls1, r1) =>
          htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
          match o2.2.2 with
          | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
          | some (ls2, r2) =>
            htSignTopIdeal skSeed pos r2 T >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))) := by
  unfold htSignIdealT; rfl

theorem htSignIdealT_bounded (skSeed : Node) (pos : Nat) (rBgs : BitVec 256) (T : Nat → NodeM) :
    AllQueriesBounded (htSignIdealT skSeed pos rBgs T) := by
  rw [htSignIdealT_eq]
  refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o0 => ?_
  cases o0.2.2 with
  | none => exact trivial
  | some p0 =>
    refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o1 => ?_
    cases o1.2.2 with
    | none => exact trivial
    | some p1 =>
      refine allQueriesBounded_bind (htSignLayerIdeal_bounded ..) fun o2 => ?_
      cases o2.2.2 with
      | none => exact trivial
      | some p2 =>
        refine allQueriesBounded_bind (htSignTopIdeal_bounded ..) fun o3 => ?_
        cases o3.2.2 <;> exact trivial

/-- Deterministic blocks of the 2869 hypertree phase (layer 3 is one recorded leaf). -/
abbrev HT_DET_BLOCKS_T : Nat :=
  htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) + htLayerDetBlocks (2 : Fin 4) + wotsLeafBlocks (3 : Fin 4)

theorem ht_det_blocks_t_eq : HT_DET_BLOCKS_T = 2372455 := by decide

/-- Exact semantics, compression upper bound, and billed grind-call count of `htSignIdealT` (2869). -/
theorem evalWithAnswerFn_htSignIdealT (h : Hash) (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS)
    (rBgs : BitVec 256) (T : Nat → NodeM) (hT : TopTblGood h skSeed T) :
    let out := evalWithAnswerFn h (htSignIdealT skSeed pos rBgs T)
    let r0 := xmssRoot256F h skSeed ⟨0, by decide⟩ (htTreeAddr pos ⟨0, by decide⟩)
    let r1 := xmssRoot256F h skSeed ⟨1, by decide⟩ (htTreeAddr pos ⟨1, by decide⟩)
    let r2 := xmssRoot256F h skSeed ⟨2, by decide⟩ (htTreeAddr pos ⟨2, by decide⟩)
    let w0 := findCtrSteps (fun c => wotsAcceptAns ⟨0, by decide⟩
      (h (reqWotsDigest 0 (htLeafIdx pos ⟨0, by decide⟩) c (htTreeAddr pos ⟨0, by decide⟩) rBgs))
      (htTargetF h skSeed pos ⟨0, by decide⟩)) (htGm ⟨0, by decide⟩ + 1) 0
    let w1 := findCtrSteps (fun c => wotsAcceptAns ⟨1, by decide⟩
      (h (reqWotsDigest 1 (htLeafIdx pos ⟨1, by decide⟩) c (htTreeAddr pos ⟨1, by decide⟩) r0))
      (htTargetF h skSeed pos ⟨1, by decide⟩)) (htGm ⟨1, by decide⟩ + 1) 0
    let w2 := findCtrSteps (fun c => wotsAcceptAns ⟨2, by decide⟩
      (h (reqWotsDigest 2 (htLeafIdx pos ⟨2, by decide⟩) c (htTreeAddr pos ⟨2, by decide⟩) r1))
      (htTargetF h skSeed pos ⟨2, by decide⟩)) (htGm ⟨2, by decide⟩ + 1) 0
    let w3 := findCtrSteps (fun c => wotsAcceptAns ⟨3, by decide⟩
      (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) r2))
      (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0
    out.2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos ⟨0, by decide⟩ rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos ⟨1, by decide⟩ r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos ⟨2, by decide⟩ r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos ⟨3, by decide⟩ r2'
        pure (mkHtFn ls0 ls1 ls2 (gateClearLayer ls3))) ∧
    out.1 ≤ HT_DET_BLOCKS_T + w0 + w1 + w2 + w3 ∧
    out.2.1 =
      (match findWotsCtrF h ⟨0, by decide⟩ (htLeafIdx pos ⟨0, by decide⟩) (htTreeAddr pos ⟨0, by decide⟩) rBgs (htTargetF h skSeed pos ⟨0, by decide⟩) with
       | none => w0
       | some _ =>
         match findWotsCtrF h ⟨1, by decide⟩ (htLeafIdx pos ⟨1, by decide⟩) (htTreeAddr pos ⟨1, by decide⟩) r0 (htTargetF h skSeed pos ⟨1, by decide⟩) with
         | none => w0 + w1
         | some _ =>
           match findWotsCtrF h ⟨2, by decide⟩ (htLeafIdx pos ⟨2, by decide⟩) (htTreeAddr pos ⟨2, by decide⟩) r1 (htTargetF h skSeed pos ⟨2, by decide⟩) with
           | none => w0 + w1 + w2
           | some _ => w0 + w1 + w2 + w3) := by
  have hsum := htLayerDetBlocks_sum
  have hle_wb : ∀ l : Fin 4, wotsLeafBlocks l ≤ htLayerDetBlocks l := fun l => Nat.le_add_right _ _
  have hsign_root : ∀ (l : Fin 4) (cl : BitVec 256) (ls : HtLayerSig l) (rt : BitVec 256),
      signHtLayerF h skSeed pos l cl = some (ls, rt) → rt = xmssRoot256F h skSeed l (htTreeAddr pos l) := by
    intro l cl ls rt hs; unfold signHtLayerF at hs; dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
    cases hf : findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) with
    | none => rw [hf] at hs; cases hs
    | some c => rw [hf] at hs; cases hs; rfl
  have hsign_isNone : ∀ (l : Fin 4) (cl : BitVec 256),
      signHtLayerF h skSeed pos l cl = none ↔
        findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) = none := by
    intro l cl; unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]
    cases findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) cl (htTargetF h skSeed pos l) <;> simp
  dsimp only
  change (evalWithAnswerFn h (htSignIdealT skSeed pos rBgs T)).2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos (0 : Fin 4) rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos (1 : Fin 4) r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos (2 : Fin 4) r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos (3 : Fin 4) r2'
        pure (mkHtFn ls0 ls1 ls2 (gateClearLayer ls3))) ∧
    (evalWithAnswerFn h (htSignIdealT skSeed pos rBgs T)).1 ≤ HT_DET_BLOCKS_T +
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
        (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
        (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
        (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
          (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
        (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
        (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
          (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
        (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
        (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
          (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
        (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 ∧
    (evalWithAnswerFn h (htSignIdealT skSeed pos rBgs T)).2.1 =
      (match findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) with
       | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
           (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
           (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0
       | some _ =>
         match findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4))
             (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))) (htTargetF h skSeed pos (1 : Fin 4)) with
         | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
             (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
             (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
           findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
             (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
               (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
             (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0
         | some _ =>
           match findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4))
               (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))) (htTargetF h skSeed pos (2 : Fin 4)) with
           | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0
           | some _ => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4)
               (h (reqWotsDigest (0 : Fin 4).val (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs))
               (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4)
               (h (reqWotsDigest (1 : Fin 4).val (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4))
                 (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))))
               (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4)
               (h (reqWotsDigest (2 : Fin 4).val (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4))
                 (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))))
               (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
             findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4)
               (h (reqWotsDigest (3 : Fin 4).val (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4))
                 (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))))
               (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0)
  have hdo : ∀ (m0 : Option (HtLayerSig (0 : Fin 4) × BitVec 256))
      (f1 : BitVec 256 → Option (HtLayerSig (1 : Fin 4) × BitVec 256))
      (f2 : BitVec 256 → Option (HtLayerSig (2 : Fin 4) × BitVec 256))
      (f3 : BitVec 256 → Option (HtLayerSig (3 : Fin 4) × BitVec 256)),
      (do let (ls0, r0') ← m0; let (ls1, r1') ← f1 r0'; let (ls2, r2') ← f2 r1'; let (ls3, _) ← f3 r2';
          pure (mkHtFn ls0 ls1 ls2 (gateClearLayer ls3))) =
      (match m0 with
       | none => none
       | some (ls0, r0') =>
         match f1 r0' with
         | none => none
         | some (ls1, r1') =>
           match f2 r1' with
           | none => none
           | some (ls2, r2') =>
             match f3 r2' with
             | none => none
             | some (ls3, _) => some (mkHtFn ls0 ls1 ls2 (gateClearLayer ls3))) := by
    intro m0 f1 f2 f3
    cases m0 with
    | none => rfl
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩; dsimp only [Bind.bind, Option.bind]
      cases f1 r0 with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩; dsimp only [Bind.bind, Option.bind]
        cases f2 r1 with
        | none => rfl
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩; dsimp only [Bind.bind, Option.bind]
          cases f3 r2 with
          | none => rfl
          | some p3 => rcases p3 with ⟨ls3, r3⟩; rfl
  have hsumT : HT_DET_BLOCKS_T = htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) +
      htLayerDetBlocks (2 : Fin 4) + wotsLeafBlocks (3 : Fin 4) := rfl
  rw [hdo, htSignIdealT_eq, evalWithAnswerFn_bind]
  obtain ⟨h0_gr, h0_res, h0_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (0 : Fin 4) rBgs
  rw [h0_res]
  cases hs0 : signHtLayerF h skSeed pos (0 : Fin 4) rBgs with
  | none =>
    rw [hs0] at h0_blk
    have hfn0 := (hsign_isNone (0 : Fin 4) rBgs).mp hs0
    refine ⟨?_, ?_, ?_⟩
    · simp only [evalWithAnswerFn_pure]
    · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h0_blk ⊢
      have := hle_wb (0 : Fin 4); omega
    · simp only [evalWithAnswerFn_pure, hfn0, h0_gr]
  | some p0 =>
    rcases p0 with ⟨ls0, r0'⟩
    have hr0_eq : r0' = xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)) :=
      hsign_root (0 : Fin 4) rBgs ls0 r0' hs0
    have hfn0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) ≠ none := fun hn => by
      have := (hsign_isNone (0 : Fin 4) rBgs).mpr hn; rw [hs0] at this; cases this
    cases hfc0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs
        (htTargetF h skSeed pos (0 : Fin 4)) with
    | none => exact absurd hfc0 hfn0
    | some c0 =>
      subst hr0_eq
      rw [hs0] at h0_blk
      simp only [Option.isSome_some, ↓reduceIte] at h0_blk
      dsimp only; rw [evalWithAnswerFn_bind]
      obtain ⟨h1_gr, h1_res, h1_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (1 : Fin 4) _
      rw [h1_res]
      cases hs1 : signHtLayerF h skSeed pos (1 : Fin 4) _ with
      | none =>
        rw [hs1] at h1_blk
        have hfn1 := (hsign_isNone (1 : Fin 4) _).mp hs1
        refine ⟨?_, ?_, ?_⟩
        · simp only [evalWithAnswerFn_pure]
        · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1_blk ⊢
          have := hle_wb (1 : Fin 4); omega
        · simp only [evalWithAnswerFn_pure, hfn1, h0_gr, h1_gr]
      | some p1 =>
        rcases p1 with ⟨ls1, r1'⟩
        have hr1_eq : r1' = xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)) :=
          hsign_root (1 : Fin 4) _ ls1 r1' hs1
        have hfn1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) ≠ none := fun hn => by
          have := (hsign_isNone (1 : Fin 4) _).mpr hn; rw [hs1] at this; cases this
        cases hfc1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _
            (htTargetF h skSeed pos (1 : Fin 4)) with
        | none => exact absurd hfc1 hfn1
        | some c1 =>
          subst hr1_eq
          rw [hs1] at h1_blk
          simp only [Option.isSome_some, ↓reduceIte] at h1_blk
          dsimp only; rw [evalWithAnswerFn_bind]
          obtain ⟨h2_gr, h2_res, h2_blk⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (2 : Fin 4) _
          rw [h2_res]
          cases hs2 : signHtLayerF h skSeed pos (2 : Fin 4) _ with
          | none =>
            rw [hs2] at h2_blk
            have hfn2 := (hsign_isNone (2 : Fin 4) _).mp hs2
            refine ⟨?_, ?_, ?_⟩
            · simp only [evalWithAnswerFn_pure]
            · simp only [evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2_blk ⊢
              have := hle_wb (2 : Fin 4); omega
            · simp only [evalWithAnswerFn_pure, hfn2, h0_gr, h1_gr, h2_gr]
          | some p2 =>
            rcases p2 with ⟨ls2, r2'⟩
            have hr2_eq : r2' = xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)) :=
              hsign_root (2 : Fin 4) _ ls2 r2' hs2
            have hfn2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) ≠ none := fun hn => by
              have := (hsign_isNone (2 : Fin 4) _).mpr hn; rw [hs2] at this; cases this
            cases hfc2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _
                (htTargetF h skSeed pos (2 : Fin 4)) with
            | none => exact absurd hfc2 hfn2
            | some c2 =>
              subst hr2_eq
              rw [hs2] at h2_blk
              simp only [Option.isSome_some, ↓reduceIte] at h2_blk
              dsimp only; rw [evalWithAnswerFn_bind]
              obtain ⟨h3_gr, h3_res, h3_blk⟩ := evalWithAnswerFn_htSignTopIdeal h skSeed pos hpos _ T hT
              rw [h3_res]
              cases hs3 : signHtLayerF h skSeed pos (3 : Fin 4) _ with
              | none =>
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [Option.map_none, evalWithAnswerFn_pure]
                · simp only [Option.map_none, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h3_blk ⊢
                  omega
                · simp only [Option.map_none, evalWithAnswerFn_pure, h0_gr, h1_gr, h2_gr, h3_gr]
              | some p3 =>
                rcases p3 with ⟨ls3, r3'⟩
                rw [hs3] at h3_blk
                refine ⟨?_, ?_, ?_⟩
                · simp only [Option.map_some, evalWithAnswerFn_pure]
                · simp only [Option.map_some, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte] at h3_blk ⊢
                  omega
                · simp only [Option.map_some, evalWithAnswerFn_pure, h0_gr, h1_gr, h2_gr, h3_gr]


/-! ### Section 2: Symbolic Basic Blocks for `SG_CODE_ht_sign[0..91]` & `[177..195]` -/

private def hsBlkProl : List (BitVec 32) := (SG_CODE_ht_sign.drop 0).take 15
private def hsBlkLHdr : List (BitVec 32) := (SG_CODE_ht_sign.drop 15).take 19
private def hsBlkAuth0St : List (BitVec 32) := (SG_CODE_ht_sign.drop 35).take 4
private def hsBlkTgt : List (BitVec 32) := (SG_CODE_ht_sign.drop 39).take 8
private def hsBlkDigCp0 : List (BitVec 32) := (SG_CODE_ht_sign.drop 47).take 2
private def hsBlkDigCp1 : List (BitVec 32) := (SG_CODE_ht_sign.drop 49).take 2
private def hsBlkDigCp2 : List (BitVec 32) := (SG_CODE_ht_sign.drop 51).take 2
private def hsBlkDigCp3 : List (BitVec 32) := (SG_CODE_ht_sign.drop 53).take 9
private def hsBlkGrInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 62).take 1
private def hsBlkGrPre : List (BitVec 32) := (SG_CODE_ht_sign.drop 63).take 8
private def hsBlkGrWed : List (BitVec 32) := (SG_CODE_ht_sign.drop 72).take 3
private def hsBlkGrBr : List (BitVec 32) := (SG_CODE_ht_sign.drop 76).take 1
private def hsBlkGrInc : List (BitVec 32) := (SG_CODE_ht_sign.drop 77).take 2
private def hsBlkGrFail : List (BitVec 32) := (SG_CODE_ht_sign.drop 79).take 2
private def hsBlkCtrSt : List (BitVec 32) := (SG_CODE_ht_sign.drop 81).take 5
private def hsBlkTreeInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 86).take 1
private def hsBlkLNext : List (BitVec 32) := (SG_CODE_ht_sign.drop 167).take 3
private def hsBlkOk : List (BitVec 32) := (SG_CODE_ht_sign.drop 170).take 1
private def hsBlkEp : List (BitVec 32) := (SG_CODE_ht_sign.drop 171).take 14

shrincs_block hsSymProl := symRun {} hsBlkProl 0x1000#64 20
shrincs_block hsSymLHdr := symRun {} hsBlkLHdr 0x1000#64 25
shrincs_block hsSymAuth0St := symRun {} hsBlkAuth0St 0x1000#64 8
shrincs_block hsSymTgt := symRun {} hsBlkTgt 0x1000#64 12
shrincs_block hsSymDigCp0 := symRun {} hsBlkDigCp0 0x1000#64 4
shrincs_block hsSymDigCp1 := symRun {} hsBlkDigCp1 0x1000#64 4
shrincs_block hsSymDigCp2 := symRun {} hsBlkDigCp2 0x1000#64 4
shrincs_block hsSymDigCp3 := symRun {} hsBlkDigCp3 0x1000#64 12
shrincs_block hsSymGrInit := symRun {} hsBlkGrInit 0x1000#64 4
shrincs_block hsSymGrPre := symRun {} hsBlkGrPre 0x1000#64 12
shrincs_block hsSymGrWed := symRun {} hsBlkGrWed 0x1000#64 6
shrincs_block hsSymGrBr := symRun {} hsBlkGrBr 0x1000#64 4
shrincs_block hsSymGrInc := symRun {} hsBlkGrInc 0x1000#64 4
shrincs_block hsSymGrFail := symRun {} hsBlkGrFail 0x1000#64 4
shrincs_block hsSymCtrSt := symRun {} hsBlkCtrSt 0x1000#64 10
shrincs_block hsSymTreeInit := symRun {} hsBlkTreeInit 0x1000#64 4
shrincs_block hsSymLNext := symRun {} hsBlkLNext 0x1000#64 6
shrincs_block hsSymOk := symRun {} hsBlkOk 0x1000#64 4
shrincs_block hsSymEp := symRun {} hsBlkEp 0x1000#64 20

private theorem hsIndepProl : allPcIndep hsBlkProl = true := rfl
private theorem hsIndepLHdr : allPcIndep hsBlkLHdr = true := rfl
private theorem hsIndepAuth0St : allPcIndep hsBlkAuth0St = true := rfl
private theorem hsIndepTgt : allPcIndep hsBlkTgt = true := rfl
private theorem hsIndepDigCp0 : allPcIndep hsBlkDigCp0 = true := rfl
private theorem hsIndepDigCp1 : allPcIndep hsBlkDigCp1 = true := rfl
private theorem hsIndepDigCp2 : allPcIndep hsBlkDigCp2 = true := rfl
private theorem hsIndepDigCp3 : allPcIndep hsBlkDigCp3 = true := rfl
private theorem hsIndepGrInit : allPcIndep hsBlkGrInit = true := rfl
private theorem hsIndepGrPre : allPcIndep hsBlkGrPre = true := rfl
private theorem hsIndepGrWed : allPcIndep hsBlkGrWed = true := rfl
private theorem hsIndepGrBr : allPcIndep hsBlkGrBr = true := rfl
private theorem hsIndepGrInc : allPcIndep hsBlkGrInc = true := rfl
private theorem hsIndepGrFail : allPcIndep hsBlkGrFail = true := rfl
private theorem hsIndepCtrSt : allPcIndep hsBlkCtrSt = true := rfl
private theorem hsIndepTreeInit : allPcIndep hsBlkTreeInit = true := rfl
private theorem hsIndepLNext : allPcIndep hsBlkLNext = true := rfl
private theorem hsIndepOk : allPcIndep hsBlkOk = true := rfl
private theorem hsIndepEp : allPcIndep hsBlkEp = true := rfl

private theorem hsMemNilLHdr : hsSymLHdr.res.st.mem = [] := rfl
private theorem hsMemNilGrInit : hsSymGrInit.res.st.mem = [] := rfl
private theorem hsMemNilGrWed : hsSymGrWed.res.st.mem = [] := rfl
private theorem hsMemNilGrBr : hsSymGrBr.res.st.mem = [] := rfl
private theorem hsMemNilGrInc : hsSymGrInc.res.st.mem = [] := rfl
private theorem hsMemNilGrFail : hsSymGrFail.res.st.mem = [] := rfl
private theorem hsMemNilTreeInit : hsSymTreeInit.res.st.mem = [] := rfl
private theorem hsMemNilLNext : hsSymLNext.res.st.mem = [] := rfl
private theorem hsMemNilOk : hsSymOk.res.st.mem = [] := rfl
private theorem hsMemNilEp : hsSymEp.res.st.mem = [] := rfl

/-! ### Section 3: Bitwise Helpers & WOTS Digest Grind Loop `ht_grind_spec` -/

private theorem htLeafIdx_rv64 (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4) :
    (BitVec.ofNat 64 pos >>> htShift l) &&& ((1#64 <<< htH l) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (htLeafIdx pos l) := by
  have hmask : (1#64 <<< htH l) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ htH l - 1) := by
    fin_cases l <;> decide
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  have hhlt : htH l < 64 := by fin_cases l <;> decide
  have hpos64 : pos < 2 ^ 64 := lt_trans hpos (by decide)
  rw [bv_and_mask_toNat _ (htH l) hhlt, bv_shr_ofNat_toNat pos (htShift l) hpos64]
  have hlt : htLeafIdx pos l < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by positivity)) (by fin_cases l <;> decide)
  rw [bv_ofNat_toNat_of_lt hlt]; rfl

private theorem htTreeAddr_rv64 (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4) :
    BitVec.ofNat 64 pos >>> (htShift l + htH l) = htTreeAddr pos l := by
  apply BitVec.eq_of_toNat_eq
  have hpos64 : pos < 2 ^ 64 := lt_trans hpos (by decide)
  rw [bv_shr_ofNat_toNat pos (htShift l + htH l) hpos64]
  unfold htTreeAddr
  rw [bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hpos64)]

private theorem carryTarget_rv64 (l : Fin 4) (x : Word) :
    x &&& ((1#64 <<< htP l) + 0xffffffffffffffff#64) = BitVec.ofNat 64 (carryTarget l (x, 0#61, ⟨0, by decide⟩)) := by
  have hmask : (1#64 <<< htP l) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ htP l - 1) := by
    fin_cases l <;> decide
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  have hplt : htP l < 64 := by fin_cases l <;> decide
  rw [bv_and_mask_toNat x (htP l) hplt]
  unfold carryTarget; dsimp only
  have hlt : x.toNat % 2 ^ htP l < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by positivity)) (by fin_cases l <;> decide)
  rw [bv_ofNat_toNat_of_lt hlt]

private theorem w0WotsDigest_rv64 (l lf ctr : Nat) (hl : l < 4) (hlf : lf < 1024) (hctr : ctr < 2 ^ 24) :
    (((BitVec.ofNat 64 l <<< 8) ||| 36#64) ||| (BitVec.ofNat 64 lf <<< 12)) ||| (BitVec.ofNat 64 ctr <<< 24) =
      w0WotsDigest l lf ctr := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 36#64 = BitVec.ofNat 64 (36 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 36 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (36 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf) := by
    rw [bv_or_shift_eq_add (by omega : 36 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf) ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (36 + 2 ^ 8 * l + 2 ^ 12 * lf + 2 ^ 24 * ctr) := by
    rw [bv_or_shift_eq_add (by omega : 36 + 2 ^ 8 * l + 2 ^ 12 * lf < 2 ^ 24) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt (by omega : lf < 4096), Nat.mod_eq_of_lt hctr]

private def hsGrindClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x28, .x29, .x30, .x31]

private def HBufWotsDigReady (s : MachineState) (ta : Word) (claim : BitVec 256) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = ta ∧
  s.getMem (ADDR_HBUF + 16#64) = claim.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 24#64) = claim.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 32#64) = claim.extractLsb' 128 64 ∧
  s.getMem (ADDR_HBUF + 40#64) = claim.extractLsb' 192 64 ∧
  s.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

private theorem HBufWotsDigReady.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {ta : Word} {claim : BitVec 256} (h : HBufWotsDigReady s ta claim) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1008 ∨ 0x1040 ≤ rng.1) :
    HBufWotsDigReady t ta claim := by
  have hg : ∀ off : Nat, 8 ≤ off → off < 64 → t.getMem (ADDR_HBUF + BitVec.ofNat 64 off) = s.getMem (ADDR_HBUF + BitVec.ofNat 64 off) :=
    fun off h1 h2 => hm _ (fun rng hrng => by
      have hto : (ADDR_HBUF + BitVec.ofNat 64 off).toNat = 0x1000 + off := by
        simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with ha | hb <;> omega)
  exact ⟨(hg 8 (by decide) (by decide)).trans h.1,
    (hg 16 (by decide) (by decide)).trans h.2.1,
    (hg 24 (by decide) (by decide)).trans h.2.2.1,
    (hg 32 (by decide) (by decide)).trans h.2.2.2.1,
    (hg 40 (by decide) (by decide)).trans h.2.2.2.2.1,
    (hg 48 (by decide) (by decide)).trans h.2.2.2.2.2.1,
    (hg 56 (by decide) (by decide)).trans h.2.2.2.2.2.2⟩

private theorem ht_grind_spec (l : Fin 4) (lf : Nat) (hlf : lf < 1024)
    (ta : Word) (claim : BitVec 256) (target : Nat) (htgt : target < 2 ^ 64) :
    ∀ (rem ctr acc : Nat) (_hcr : ctr + rem = htCtrCap l) (_hpos : 0 < rem) (s : MachineState),
      s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 63) →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x20 = BitVec.ofNat 64 ctr →
      s.getReg .x21 = BitVec.ofNat 64 (htCtrCap l) →
      s.getReg .x22 = BitVec.ofNat 64 target →
      s.getReg .x23 = ((BitVec.ofNat 64 l.val <<< 8) ||| 36#64) ||| (BitVec.ofNat 64 lf <<< 12) →
      HBufWotsDigReady s ta claim →
      RodataAt s →
      SimRun signImage s
        (htGrindIdeal l lf ta claim target rem ctr acc)
        (230 * rem)
        (fun t res c =>
          acc < res.1 ∧ res.1 - acc ≤ rem ∧
          c.blocks = res.1 - acc ∧
          c.calls = res.1 - acc ∧
          c.steps ≤ 230 * (res.1 - acc) ∧
          c.cycles ≤ 830 * (res.1 - acc) ∧
          RegsPreserved hsGrindClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s t ∧
          match res.2 with
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 81) ∧
              t.getReg .x20 = BitVec.ofNat 64 cFound ∧
              cFound < htCtrCap l ∧
              wotsAcceptAns l ans target = true ∧
              WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2) := by
  have hcap24 : htCtrCap l ≤ 2 ^ 24 := htCtrCap_le_pow24 l
  intro rem; induction rem with
  | zero => intro _ _ _ h0; omega
  | succ m ih =>
    intro ctr acc hcr _ s hpc h8 h20 h21 h22 h23 hhbuf hro
    have hctr_lt : ctr < htCtrCap l := by omega
    have hctr24 : ctr < 2 ^ 24 := lt_of_lt_of_le hctr_lt hcap24
    -- `[66..74]` write `HBUF[0] = w0WotsDigest l lf ctr` + hash args
    have hstPre := symRun_reloc hsSymGrPre hsIndepGrPre (hsSub 63 8 hsBlkGrPre rfl (by decide)) s hpc
      (by simp [Result.obligs, hsSymGrPre.res, Oblig.all])
    set s1 := hsSymGrPre.res.st.toState s (hsSymGrPre.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 71) := by rw [hs1, SymState.toState_pc]; simp only [hsSymGrPre.res, E.eval]; decide
    have hregPre : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmemPre : MemEqOutside [(0x1000, 0x1008)] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (0x1000, 0x1008) (by simp)
      simp only [hsSymGrPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp at h0
    have hhbuf1 : HBufWotsDigReady s1 ta claim :=
      hhbuf.of_memEqOutside hmemPre (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; omega)
    have hs1_w0 : s1.getMem ADDR_HBUF = w0WotsDigest l.val lf ctr := by
      rw [hs1, SymState.toState_getMem]
      simp only [hsSymGrPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, BitVec.add_zero, ↓reduceIte,
        h20, h23, show (24#64 : Word).toNat % 64 = 24 from rfl]
      exact w0WotsDigest_rv64 l.val lf ctr l.isLt hlf hctr24
    have hfe : fetch signImage s1 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_SG_ht_sign 71 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
    have ht0 : s1.getReg .x5 = 0#64 := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval]
    have ha0 : s1.getReg .x10 = ADDR_HBUF := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have ha1 : s1.getReg .x11 = 64#64 := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval]
    have ha2 : s1.getReg .x12 = ADDR_HOUT := by rw [hs1, SymState.toState_getReg]; simp [hsSymGrPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hv : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 ha0 ha1 ha2 le_rfl (by decide) (by decide) (by decide) (by decide)
    have hq : hashInput s1 = reqWotsDigest l.val lf ctr ta claim :=
      hashInput_eq_qBlock1 s1 ADDR_HBUF ha0 ha1 (by decide) (by decide) _ _ _ _ _ _ _ _
        hs1_w0 hhbuf1.1 hhbuf1.2.1 hhbuf1.2.2.1 hhbuf1.2.2.2.1 hhbuf1.2.2.2.2.1 hhbuf1.2.2.2.2.2.1 hhbuf1.2.2.2.2.2.2
    have hsimQ := SimRun.steps_then hstPre (SimRun.of_hash hfe ht0 hv hq)
    unfold htGrindIdeal
    have hstep : SimRun signImage s
        (qQuery (reqWotsDigest l.val lf ctr ta claim) >>= fun ans =>
          if wotsAcceptAns l ans target then pure (acc + 1, some (ctr, ans))
          else htGrindIdeal l lf ta claim target m (ctr + 1) (acc + 1))
        ((hsSymGrPre.res.steps + 1) + (220 + 230 * m))
        (fun t res c =>
          acc < res.1 ∧ res.1 - acc ≤ m + 1 ∧
          c.blocks = res.1 - acc ∧
          c.calls = res.1 - acc ∧
          c.steps ≤ 230 * (res.1 - acc) ∧
          c.cycles ≤ 830 * (res.1 - acc) ∧
          RegsPreserved hsGrindClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s t ∧
          match res.2 with
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 81) ∧
              t.getReg .x20 = BitVec.ofNat 64 cFound ∧
              cFound < htCtrCap l ∧
              wotsAcceptAns l ans target = true ∧
              WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2) :=
      SimRun.bind_flat hsimQ (m₂ := 220 + 230 * m) (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_eq, hc1'_eq⟩, _, hc1_eq⟩ := hP1
        subst hs2_eq hc1'_eq
        have hs2_pc : (writeHash s1 ans).pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 72) := by
          rw [writeHash_pc, hs1_pc]; decide
        have hmemWH : MemEqOutside [(0x1040, 0x1060)] s1 (writeHash s1 ans) := by
          intro a ha; have h0 := ha (0x1040, 0x1060) (by simp)
          exact writeHash_getMem_ne s1 ans a
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
            (by rw [ha2]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HOUT] at this; omega)
        have hmem02 : MemEqOutside [(0x1000, 0x1060)] s (writeHash s1 ans) := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp)
          rw [hmemWH a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmemPre a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]
        -- `[76..78]` setup `wots_eval_digest(l, 1, target)` + `[79]` JAL
        have hstWed := symRun_reloc hsSymGrWed hsIndepGrWed (hsSub 72 3 hsBlkGrWed rfl (by decide)) (writeHash s1 ans) hs2_pc
          (by simp [Result.obligs, hsSymGrWed.res, Oblig.all])
        set s3 := hsSymGrWed.res.st.toState (writeHash s1 ans)
          (hsSymGrWed.res.pc.eval (writeHash s1 ans) + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 72)) - 0x1000#64)) with hs3
        have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 75) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrWed.res, E.eval]; decide
        have hregWed : RegsPreserved [.x10, .x11, .x12] (writeHash s1 ans) s3 := SymState.regsPreserved (by decide) _ _
        have hmemWed : ∀ a, s3.getMem a = (writeHash s1 ans).getMem a := SymState.memEq_of_nil hsMemNilGrWed _ _
        have hfjW : fetch signImage s3 = some (.base (.JAL .x1 (-3920#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_ht_sign 75 0x8b0ff0ef#32 rfl s3 hs3_pc]; rfl
        have hstJW := Steps.of_jal_ra hfjW
        set s3a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-3920#21)) with hs3a
        have hro3a : RodataAt s3a :=
          hro.of_memEqOutside (ranges := [(0x1000, 0x1060)]) (fun a ha => by rw [hs3a, jal_getMem, hmemWed, hmem02 a ha])
            (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        obtain ⟨hw0, hw8, hw16, hw24⟩ := writeHash_getMem_words s1 ans
        rw [ha2] at hw0 hw8 hw16 hw24
        obtain ⟨stW, cycW, s4, hstW_le, hcycW_le, hstW, hs4_pc, hs4_10, _, hs4_dig, hregW, hmemW⟩ :=
          wotsEvalDigest_spec codeAt_SG_wots_eval_digest s3a hro3a (by change s3.pc + _ = _; rw [hs3_pc]; decide)
            l true target htgt ans
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
                simp [hsSymGrWed.res, RegFile.get, E.eval, writeHash_getReg, hregPre .x8 (by decide), h8])
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]; simp [hsSymGrWed.res, RegFile.get, E.eval])
            (by rw [hs3a, jal_getReg_ne _ _ _ (by decide), hs3, SymState.toState_getReg]
                simp [hsSymGrWed.res, RegFile.get, E.eval, writeHash_getReg, hregPre .x22 (by decide), h22])
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw0)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw8)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw16)
            (by rw [hs3a, jal_getMem, hmemWed]; exact hw24)
        have hs4_pc' : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 76) := by rw [hs4_pc, hs3a, jal_getReg_x1, hs3_pc]; decide
        have hstBr := symRun_reloc hsSymGrBr hsIndepGrBr (hsSub 76 1 hsBlkGrBr rfl (by decide)) s4 hs4_pc'
          (by simp [Result.obligs, hsSymGrBr.res, Oblig.all])
        set s5 := hsSymGrBr.res.st.toState s4 (hsSymGrBr.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 76)) - 0x1000#64)) with hs5
        have hregBr : ∀ r, s5.getReg r = s4.getReg r := fun r => by rw [hs5, SymState.toState_getReg]; cases r <;> rfl
        have hmemBr : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilGrBr s4 _
        have hreg05 : RegsPreserved hsGrindClob s s5 := fun r hr => by
          rw [hregBr, hregW r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hs3a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregWed r (fun hm => hr (reg_mem_of_subset rfl hm)),
            writeHash_getReg, hregPre r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem05 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s s5 := fun a ha => by
          have h0 := ha (0x1000, 0x1060) (by simp)
          have h1 := ha (0x1500, 0x1600) (by simp)
          rw [hmemBr, hmemW a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h1),
            hs3a, jal_getMem, hmemWed, hmem02 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact h0)]
        have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 ctr := by
          rw [hregBr, hregW .x20 (by decide), hs3a, jal_getReg_ne _ _ _ (by decide),
            hregWed .x20 (by decide), writeHash_getReg, hregPre .x20 (by decide), h20]
        cases hacc : wotsAcceptAns l ans target with
        | true =>
          simp only [↓reduceIte]
          have hacc' : wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target = true := hacc
          have hs4_10' : s4.getReg .x10 = 1#64 := by simpa only [hacc', ↓reduceIte] using hs4_10
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 81) := by
            rw [hs5, SymState.toState_pc]; simp only [hsSymGrBr.res, E.eval, CmpOp.eval, hs4_10']; decide
          have hdig5 : WotsDigInMem s5 l (merkleWords ans).1 (merkleWords ans).2 := fun ch => by
            rw [hmemBr]; exact hs4_dig hacc' ch
          refine (SimRun.of_steps_val (acc + 1, some (ctr, ans)) (((hstWed.trans hstJW).trans hstW).trans hstBr)).conseq
            (by simp only [hsSymGrWed.res, hsSymGrBr.res]; omega) ?_
          rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq]; simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
            hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, ORACLE_QUERY_RISCV_CYCLES]
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hreg05, hmem05,
            hs5_pc, hs5_20, hctr_lt, hacc, hdig5⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hacc' : wotsAcceptC l (merkleWords ans).1 (merkleWords ans).2 target = false := hacc
          have hs4_10' : s4.getReg .x10 = 0#64 := by simpa only [hacc', Bool.false_eq_true, ↓reduceIte] using hs4_10
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 77) := by
            rw [hs5, SymState.toState_pc]; simp only [hsSymGrBr.res, E.eval, CmpOp.eval, hs4_10']; decide
          have hstInc := symRun_reloc hsSymGrInc hsIndepGrInc (hsSub 77 2 hsBlkGrInc rfl (by decide)) s5 hs5_pc
            (by simp [Result.obligs, hsSymGrInc.res, Oblig.all])
          set s6 := hsSymGrInc.res.st.toState s5 (hsSymGrInc.res.pc.eval s5 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hs6
          have hregInc : RegsPreserved [.x20] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemInc : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil hsMemNilGrInc s5 _
          have hadd1 : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := bv_ofNat_add ctr 1
          have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (htCtrCap l) := (hreg05 .x21 (by decide)).trans h21
          have hult_eq : (BitVec.ofNat 64 (ctr + 1)).ult (BitVec.ofNat 64 (htCtrCap l)) = decide (ctr + 1 < htCtrCap l) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          cases m with
          | zero =>
            have hcmpF : decide (ctr + 1 < htCtrCap l) = false := decide_eq_false (by omega)
            have hs6_pc : s6.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 79) := by
              rw [hs6, SymState.toState_pc]
              simp only [hsSymGrInc.res, E.eval, BinOp.eval, CmpOp.eval, hs5_20, hs5_21, hadd1, hult_eq, hcmpF, Bool.false_eq_true, ↓reduceIte]; decide
            have hstFail := symRun_reloc hsSymGrFail hsIndepGrFail (hsSub 79 2 hsBlkGrFail rfl (by decide)) s6 hs6_pc
              (by simp [Result.obligs, hsSymGrFail.res, Oblig.all])
            set s7 := hsSymGrFail.res.st.toState s6 (hsSymGrFail.res.pc.eval s6 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 79)) - 0x1000#64)) with hs7
            have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) := by rw [hs7, SymState.toState_pc]; simp only [hsSymGrFail.res, E.eval]; decide
            have hs7_10 : s7.getReg .x10 = 1#64 := by rw [hs7, SymState.toState_getReg]; simp [hsSymGrFail.res, RegFile.get, E.eval]
            have hregFail : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved (by decide) s6 _
            have hmemFail : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil hsMemNilGrFail s6 _
            unfold htGrindIdeal
            refine (SimRun.of_steps_val (acc + 1, none) (((((hstWed.trans hstJW).trans hstW).trans hstBr).trans hstInc).trans hstFail)).conseq
              (by simp only [hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, hsSymGrFail.res]; omega) ?_
            rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
            rw [hc1_eq]; simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
              hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, hsSymGrFail.res, ORACLE_QUERY_RISCV_CYCLES]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              fun r hr => by
                rw [hregFail r (fun hm => hr (reg_mem_of_subset rfl hm)),
                  hregInc r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg05 r hr],
              fun a ha => by rw [hmemFail, hmemInc, hmem05 a ha],
              hs7_pc, hs7_10⟩
          | succ m' =>
            have hcmpT : decide (ctr + 1 < htCtrCap l) = true := decide_eq_true (by omega)
            have hs6_pc : s6.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 63) := by
              rw [hs6, SymState.toState_pc]
              simp only [hsSymGrInc.res, E.eval, BinOp.eval, CmpOp.eval, hs5_20, hs5_21, hadd1, hult_eq, hcmpT, ↓reduceIte]; decide
            have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (ctr + 1) := by
              rw [hs6, SymState.toState_getReg]; simp only [hsSymGrInc.res, RegFile.get, E.eval, BinOp.eval, hs5_20, hadd1]
            have hreg06 : RegsPreserved hsGrindClob s s6 := fun r hr =>
              (hregInc r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg05 r hr)
            have hmem06 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600)] s s6 := fun a ha =>
              (hmemInc a).trans (hmem05 a ha)
            have hhbuf6 : HBufWotsDigReady s6 ta claim := by
              have hhbuf2 : HBufWotsDigReady (writeHash s1 ans) ta claim :=
                hhbuf1.of_memEqOutside hmemWH (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
              exact hhbuf2.of_memEqOutside (ranges := [(0x1500, 0x1600)])
                (fun a ha => by rw [hmemInc, hmemBr, hmemW a ha, hs3a, jal_getMem, hmemWed])
                (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
            have hro6 : RodataAt s6 := hro.of_memEqOutside hmem06 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
            have hrec := ih (ctr + 1) (acc + 1) (by omega) (by omega) s6 hs6_pc
              ((hreg06 .x8 (by decide)).trans h8) hs6_20 ((hreg06 .x21 (by decide)).trans h21)
              ((hreg06 .x22 (by decide)).trans h22) ((hreg06 .x23 (by decide)).trans h23) hhbuf6 hro6
            refine (SimRun.steps_then ((((hstWed.trans hstJW).trans hstW).trans hstBr).trans hstInc) hrec).conseq
              (by simp only [hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res]; omega) ?_
            rintro t' res' c2 ⟨c2', ⟨hacc_lt, hrem_le, hblk2, hcal2, hst2, hcyc2, hreg6t, hmem6t, hmatch⟩, _, hc2_eq⟩ _
            rw [hc1_eq, hc2_eq]
            simp only [ExecCost.add, reqWotsDigest, qBlock1, Query.blocks,
              hsSymGrPre.res, hsSymGrWed.res, hsSymGrBr.res, hsSymGrInc.res, ORACLE_QUERY_RISCV_CYCLES] at hst2 hcyc2 ⊢
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              fun r hr => (hreg6t r hr).trans (hreg06 r hr),
              fun a ha => (hmem6t a ha).trans (hmem06 a ha), hmatch⟩)
    exact hstep.conseq (by simp only [hsSymGrPre.res]; omega) (fun _ _ _ h _ => h)

/-! ### Section 3b: 2869 top-tree table and the layer-3 stubs (`a0stub`, `tstub`) -/

/-- Heap slot `i` of the top-tree table (`ADDR_TBL + 32 i`, three words). -/
def TblSlot (s : MachineState) (i : Nat) (v : NodeM) : Prop :=
  s.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i)) = v.1 ∧
  s.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + 8)) = v.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + 16)) = quint64 v.2.2

/-- The whole top tree in memory (heap slots `2 ≤ i < 512`). -/
def TblInMem (s : MachineState) (T : Nat → NodeM) : Prop :=
  ∀ i, 2 ≤ i → i < 512 → TblSlot s i (T i)

/-- The table's byte range. -/
abbrev tblRange : Nat × Nat := (ADDR_TBL.toNat, ADDR_TBL.toNat + 32 * 512)

theorem TblInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {T : Nat → NodeM}
    (h : TblInMem s T) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ tblRange.1 ∨ tblRange.2 ≤ rng.1) : TblInMem t T := by
  intro i hi1 hi2
  have hget : ∀ off : Nat, off < 32 → t.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)) =
      s.getMem (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have hto : (ADDR_TBL + BitVec.ofNat 64 (32 * i + off)).toNat = 0x100000 + 32 * i + off := by
        simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h12 | h12 <;> simp only [tblRange, ADDR_TBL, BitVec.toNat_ofNat] at h12 <;> omega)
  have h0 := h i hi1 hi2
  exact ⟨by simpa using (hget 0 (by decide)).trans (by simpa using h0.1),
    (hget 8 (by decide)).trans h0.2.1, (hget 16 (by decide)).trans h0.2.2⟩

theorem a0Sub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_a0stub.drop k).take n) (hle : k + n ≤ 10) :
    CodeAt signImage (SG_PC_a0stub + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_a0stub k n hle

theorem tSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_tstub.drop k).take n) (hle : k + n ≤ 41) :
    CodeAt signImage (SG_PC_tstub + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_tstub k n hle

private def a0BlkChk : List (BitVec 32) := SG_CODE_a0stub.take 2
private def a0BlkTbl : List (BitVec 32) := (SG_CODE_a0stub.drop 2).take 7
private def tBlkChk : List (BitVec 32) := SG_CODE_tstub.take 2
private def tBlkPass : List (BitVec 32) := (SG_CODE_tstub.drop 2).take 2

shrincs_block a0SymChk := symRun {} a0BlkChk 0x1000#64 4
shrincs_block a0SymTbl := symRun {} a0BlkTbl 0x1000#64 9
shrincs_block tSymChk := symRun {} tBlkChk 0x1000#64 4
shrincs_block tSymPass := symRun {} tBlkPass 0x1000#64 4

private theorem a0IndepChk : allPcIndep a0BlkChk = true := by decide
private theorem a0IndepTbl : allPcIndep a0BlkTbl = true := by decide
private theorem tIndepChk : allPcIndep tBlkChk = true := by decide
private theorem tIndepPass : allPcIndep tBlkPass = true := by decide
private theorem a0MemNilChk : a0SymChk.res.st.mem = [] := rfl
private theorem a0MemNilTbl : a0SymTbl.res.st.mem = [] := rfl
private theorem tMemNilChk : tSymChk.res.st.mem = [] := rfl
private theorem tMemNilPass : tSymPass.res.st.mem = [] := rfl

private theorem bne3_of_lt (l : Fin 4) (hl : l.val < 3) : (BitVec.ofNat 64 l.val != 3#64) = true := by
  fin_cases l <;> simp_all <;> decide

/-- `a0stub` for `l < 3`: two steps on to `wots_leaf_sign`; only `t0` is written. -/
theorem a0stub_pass (s : MachineState) (hpc : s.pc = SG_PC_a0stub) (l : Fin 4) (hl : l.val < 3)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l.val) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_WL_BASE ∧ RegsPreserved [.x5] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hpc' : s.pc = SG_PC_a0stub + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; rfl
  have hst := symRun_reloc a0SymChk a0IndepChk (a0Sub 0 2 a0BlkChk rfl (by decide)) s hpc'
    (by simp [Result.obligs, a0SymChk.res, Oblig.all])
  set t := a0SymChk.res.st.toState s (a0SymChk.res.pc.eval s + ((SG_PC_a0stub + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [a0SymChk.res]) (by simp [a0SymChk.res]), ?_,
    SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil a0MemNilChk s _⟩
  rw [ht, SymState.toState_pc]; simp only [a0SymChk.res, E.eval, CmpOp.eval, h10, bne3_of_lt l hl, ↓reduceIte]; decide

/-- `tstub` for `l < 3`: `s4 = 0` and back to `[91]`. -/
theorem tstub_pass (s : MachineState) (hpc : s.pc = SG_PC_tstub) (l : Fin 4) (hl : l.val < 3)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 86) ∧
      t.getReg .x20 = 0#64 ∧ RegsPreserved [.x5, .x20] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hpc' : s.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; rfl
  have hst1 := symRun_reloc tSymChk tIndepChk (tSub 0 2 tBlkChk rfl (by decide)) s hpc'
    (by simp [Result.obligs, tSymChk.res, Oblig.all])
  set u := tSymChk.res.st.toState s (tSymChk.res.pc.eval s + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu
  have hne3 : (BitVec.ofNat 64 l.val == 3#64) = false := by
    have := bne3_of_lt l hl; simpa [bne] using this
  have hu_pc : u.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 2) := by
    rw [hu, SymState.toState_pc]; simp only [tSymChk.res, E.eval, CmpOp.eval, h8, hne3, Bool.false_eq_true, ↓reduceIte]; decide
  have hregU : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilChk s _
  have hst2 := symRun_reloc tSymPass tIndepPass (tSub 2 2 tBlkPass rfl (by decide)) u hu_pc
    (by simp [Result.obligs, tSymPass.res, Oblig.all])
  set t := tSymPass.res.st.toState u (tSymPass.res.pc.eval u + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x20] u t := SymState.regsPreserved (by decide) u _
  refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [tSymChk.res, tSymPass.res]) (by simp [tSymChk.res, tSymPass.res]),
    by rw [ht, SymState.toState_pc]; simp only [tSymPass.res, E.eval]; decide,
    by rw [ht, SymState.toState_getReg]; simp [tSymPass.res, RegFile.get, E.eval],
    hregU.trans hregT (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm),
    fun a => (SymState.memEq_of_nil tMemNilPass u _ a).trans (hmemU a)⟩

/-! ### Section 3c: the layer-3 top path (`top3`: record leaf `lf`, copy `auth[3][*]` from the table) -/

private def tBlkTop3 : List (BitVec 32) := (SG_CODE_tstub.drop 4).take 4
private def tBlkInit : List (BitVec 32) := (SG_CODE_tstub.drop 9).take 6
private def tBlkLoop : List (BitVec 32) := (SG_CODE_tstub.drop 15).take 16
private def tBlkFix : List (BitVec 32) := (SG_CODE_tstub.drop 31).take 10

shrincs_block tSymTop3 := symRun {} tBlkTop3 0x1000#64 6
shrincs_block tSymInit := symRun {} tBlkInit 0x1000#64 9
shrincs_block tSymLoop := symRun {} tBlkLoop 0x1000#64 20
shrincs_block tSymFix := symRun {} tBlkFix 0x1000#64 14

private theorem tIndepTop3 : allPcIndep tBlkTop3 = true := by decide
private theorem tIndepInit : allPcIndep tBlkInit = true := by decide
private theorem tIndepLoop : allPcIndep tBlkLoop = true := by decide
private theorem tIndepFix : allPcIndep tBlkFix = true := by decide
private theorem tMemNilTop3 : tSymTop3.res.st.mem = [] := rfl
private theorem tMemNilInit : tSymInit.res.st.mem = [] := rfl

theorem topAuthIdx_bounds (lf : Nat) (hlf : lf < 256) (k : Nat) (hk : k < 8) :
    2 ≤ topAuthIdx lf k ∧ topAuthIdx lf k < 512 := by
  obtain ⟨h1, h2⟩ := topAuthIdx_eq lf hlf k hk
  have hp : 2 ≤ 2 ^ (8 - k) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (8 - k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ (8 - k) ≤ 256 := by
    calc 2 ^ (8 - k) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 256 := rfl
  omega

private theorem xor1_ofNat (x : Nat) (hx : x < 512) :
    BitVec.ofNat 64 x ^^^ 1#64 = BitVec.ofNat 64 (x ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x ^^^ 1 < 512 := Nat.xor_lt_two_pow (n := 9) hx (by decide)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]

private theorem shr1_ofNat (x : Nat) (hx : x < 2 ^ 64) : BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x >>> 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x >>> 1 < 2 ^ 64 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt h1]

private theorem shr_idx_lt (lf k : Nat) (hlf : lf < 256) : (256 + lf) >>> k < 512 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

private theorem narrNodeM_of_memEqOutside' {ranges : List (Nat × Nat)} {s t : MachineState}
    {idx : Nat} {v : NodeM} (h : NarrNodeM s idx v) (hm : MemEqOutside ranges s t) (hidx : idx < 256)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * idx ∨ ADDR_NARR.toNat + 32 * (idx + 1) ≤ rng.1) :
    NarrNodeM t idx v := by
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) = s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

/-- The `t3loop` copy loop: iterations `k .. 7` copy table slot `topAuthIdx lf j` into `NARR[base + j]`. -/
private theorem ht_t3loop_spec (base lf : Nat) (hbase : base + 8 ≤ 256) (hlf : lf < 256) (T : Nat → NodeM) :
    ∀ (rem k : Nat), k + rem = 8 → 0 < rem → ∀ (s : MachineState),
      s.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x25 = BitVec.ofNat 64 k →
      s.getReg .x26 = BitVec.ofNat 64 ((256 + lf) >>> k) →
      s.getReg .x27 = ADDR_NARR + BitVec.ofNat 64 (32 * base) →
      TblInMem s T →
      ∃ t, Steps signImage s (16 * rem) (16 * rem) t ∧
        t.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 31) ∧
        RegsPreserved [.x6, .x7, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
        (∀ j, k ≤ j → j < 8 → NarrNodeM t (base + j) (T (topAuthIdx lf j))) ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (base + k), ADDR_NARR.toNat + 32 * (base + 8))] s t := by
  intro rem
  induction rem with
  | zero => intro k _ h0; omega
  | succ rem ih =>
    intro k hsum _ s hpc h25 h26 h27 htbl
    have hk8 : k < 8 := by omega
    obtain ⟨hi2, hi512⟩ := topAuthIdx_bounds lf hlf k hk8
    have hx : (256 + lf) >>> k < 512 := shr_idx_lt lf k hlf
    have hxor : BitVec.ofNat 64 ((256 + lf) >>> k) ^^^ 1#64 = BitVec.ofNat 64 (topAuthIdx lf k) := xor1_ofNat _ hx
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have ht0 : (BitVec.ofNat 64 (topAuthIdx lf k) <<< 5) + 0x100000#64 = ADDR_TBL + BitVec.ofNat 64 (32 * topAuthIdx lf k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have ht8 : (BitVec.ofNat 64 (topAuthIdx lf k) <<< 5) + 0x100008#64 = ADDR_TBL + BitVec.ofNat 64 (32 * topAuthIdx lf k + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have ht16 : (BitVec.ofNat 64 (topAuthIdx lf k) <<< 5) + 0x100010#64 = ADDR_TBL + BitVec.ofNat 64 (32 * topAuthIdx lf k + 16) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hn0 : (BitVec.ofNat 64 k <<< 5) + (ADDR_NARR + BitVec.ofNat 64 (32 * base)) =
        ADDR_NARR + BitVec.ofNat 64 (32 * (base + k)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hn8 : ADDR_NARR + BitVec.ofNat 64 (32 * (base + k)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hn16 : ADDR_NARR + BitVec.ofNat 64 (32 * (base + k)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    obtain ⟨hT0, hT8, hT16⟩ := htbl _ hi2 hi512
    have hst := symRun_reloc tSymLoop tIndepLoop (tSub 15 16 tBlkLoop rfl (by decide)) s hpc
      (by simp only [Result.obligs, tSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h25, h26, h27,
            hxor, hsh5, ht0, ht8, ht16, hn0, hn8, hn16, BitVec.add_zero]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (apply accessValid_of_nat <;> (simp only [ADDR_NARR, ADDR_TBL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set t1 := tSymLoop.res.st.toState s (tSymLoop.res.pc.eval s + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with ht1
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
    have hreg1 : RegsPreserved [.x6, .x7, .x25, .x26, .x28, .x29, .x30, .x31] s t1 := SymState.regsPreserved (by decide) s _
    have hA08 : ADDR_NARR + BitVec.ofNat 64 (32 * (base + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 8) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hA016 : ADDR_NARR + BitVec.ofNat 64 (32 * (base + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 16) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hA816 : ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + k) + 16) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hnode1 : NarrNodeM t1 (base + k) (T (topAuthIdx lf k)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [ht1, SymState.toState_getMem]
        simp only [tSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, h25, h26, h27, hxor, hsh5, ht0, ht8, ht16,
          hn0, hn8, hn16, BitVec.add_zero, if_neg hA016, if_neg hA08, ↓reduceIte, hT0]
      · rw [ht1, SymState.toState_getMem]
        simp only [tSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, h25, h26, h27, hxor, hsh5, ht0, ht8, ht16,
          hn0, hn8, hn16, BitVec.add_zero, if_neg hA816, ↓reduceIte, hT8]
      · rw [ht1, SymState.toState_getMem]
        simp only [tSymLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, h25, h26, h27, hxor, hsh5, ht0, ht8, ht16,
          hn0, hn8, hn16, BitVec.add_zero, ↓reduceIte, hT16]
    have hmem1 : MemEqOutside [(ADDR_NARR.toNat + 32 * (base + k), ADDR_NARR.toNat + 32 * (base + k + 1))] s t1 := by
      rw [ht1]; apply SymState.memEqOutside s _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (base + k), ADDR_NARR.toNat + 32 * (base + k + 1)) (by simp)
      simp only [tSymLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h25, h27, hsh5, hn0, hn8, hn16, BitVec.add_zero] at heq
         have hto := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
    have htbl1 : TblInMem t1 T := htbl.of_memEqOutside hmem1 (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; left
      simp only [tblRange, ADDR_NARR, ADDR_TBL, BitVec.toNat_ofNat]; omega)
    rcases Nat.eq_zero_or_pos rem with h0 | hpos
    · subst h0
      have hk7 : k = 7 := by omega
      subst hk7
      have hultF : BitVec.ult (BitVec.ofNat 64 (7 + 1)) 8#64 = false := by decide
      have ht1_pc : t1.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 31) := by
        rw [ht1, SymState.toState_pc]; simp only [tSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h25, hk1, hultF]; decide
      refine ⟨t1, hst.of_eq (by simp only [tSymLoop.res]) (by simp only [tSymLoop.res]), ht1_pc, hreg1,
        fun j hj1 hj2 => by have : j = 7 := by omega
                            subst this; exact hnode1, ?_⟩
      exact hmem1
    · have hultT : BitVec.ult (BitVec.ofNat 64 (k + 1)) 8#64 = true := by
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp only [decide_eq_true_eq]
        show k + 1 < 8; omega
      have ht1_pc : t1.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 15) := by
        rw [ht1, SymState.toState_pc]; simp only [tSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h25, hk1, hultT, ↓reduceIte]; decide
      have ht1_25 : t1.getReg .x25 = BitVec.ofNat 64 (k + 1) := by
        rw [ht1, SymState.toState_getReg]; simp only [tSymLoop.res, RegFile.get, E.eval, BinOp.eval, h25, hk1]
      have ht1_26 : t1.getReg .x26 = BitVec.ofNat 64 ((256 + lf) >>> (k + 1)) := by
        rw [ht1, SymState.toState_getReg]; simp only [tSymLoop.res, RegFile.get, E.eval, BinOp.eval, h26, hsh1]
        rw [shr1_ofNat _ (by omega), Nat.shiftRight_add]
      have ht1_27 : t1.getReg .x27 = ADDR_NARR + BitVec.ofNat 64 (32 * base) := (hreg1 .x27 (by decide)).trans h27
      obtain ⟨t, hstT, htpc, hregT, hnodesT, hmemT⟩ := ih (k + 1) (by omega) hpos t1 ht1_pc ht1_25 ht1_26 ht1_27 htbl1
      refine ⟨t, (hst.trans hstT).of_eq (by simp only [tSymLoop.res]; ring) (by simp only [tSymLoop.res]; ring), htpc,
        fun r hr => (hregT r hr).trans (hreg1 r hr), fun j hj1 hj2 => ?_, fun a ha => ?_⟩
      · rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          exact narrNodeM_of_memEqOutside' hnode1 hmemT (by omega) (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
        · exact hnodesT j (by omega) hj2
      · have h0 := ha _ (List.mem_singleton_self _)
        rw [hmemT a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)]

private theorem gateClear_rv64 (x : Word) :
    (x >>> 16) <<< 16 = (GateCarry.gateClear (x, 0#61, ⟨0, by decide⟩)).1 := by
  unfold GateCarry.gateClear; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hlt : i < 16
  · simp [hlt]
  · simp [hlt, show 16 + (i - 16) = i by omega]

private theorem carryClear_rv64' (l : Fin 4) (x : Word) :
    (x >>> htP l) <<< htP l = (carryClear l (x, 0#61, ⟨0, by decide⟩)).1 := by
  unfold carryClear; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hP := htP_le_14 l
  have hpow : 2 ^ htP l - 1 < 2 ^ 64 := by
    have : 2 ^ htP l ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hP
    omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_two_pow_sub_one]
  by_cases hlt : i < htP l
  · simp [hlt]
  · simp [hlt, show htP l + (i - htP l) = i by omega]

/-- The fixups `[31..40]`: carry-clear `auth[0]`, gate-clear `auth[7]`, then `j 0x26b8` (`ht_sign[177]`). -/
private theorem ht_tfix_spec (base : Nat) (hbase : base + 8 ≤ 256) (l : Fin 4) (n0 n7 : NodeM) (s : MachineState)
    (hpc : s.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 31))
    (h27 : s.getReg .x27 = ADDR_NARR + BitVec.ofNat 64 (32 * base))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (hP : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l))
    (hn0 : NarrNodeM s base n0) (hn7 : NarrNodeM s (base + 7) n7) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
      RegsPreserved [.x28, .x31] s t ∧
      NarrNodeM t base (carryClear l n0) ∧ NarrNodeM t (base + 7) (GateCarry.gateClear n7) ∧
      MemEqOutside [(ADDR_NARR.toNat + 32 * base, ADDR_NARR.toNat + 32 * base + 8),
        (ADDR_NARR.toNat + 32 * (base + 7), ADDR_NARR.toNat + 32 * (base + 7) + 8)] s t := by
  have h224 : ADDR_NARR + BitVec.ofNat 64 (32 * base) + 224#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7)) := by
    rw [BitVec.add_assoc, bv_ofNat_add, show 32 * base + 224 = 32 * (base + 7) by omega]
  have h88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hshP : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hst := symRun_reloc tSymFix tIndepFix (tSub 31 10 tBlkFix rfl (by decide)) s hpc
    (by simp only [Result.obligs, tSymFix.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h27, h9, h224, h88, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;>
          (apply accessValid_of_nat <;> (simp only [ADDR_NARR, DATA_BASE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; fin_cases l <;> omega)))
  set t := tSymFix.res.st.toState s (tSymFix.res.pc.eval s + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with ht
  have hne1 : ∀ off : Nat, off < 32 → 0 < off → ADDR_NARR + BitVec.ofNat 64 (32 * base + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * base) := by
    intro off h1 h2 h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne2 : ∀ off : Nat, off < 32 → ADDR_NARR + BitVec.ofNat 64 (32 * base + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7)) := by
    intro off h1 h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne3 : ∀ off : Nat, off < 32 → 0 < off → ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7) + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7)) := by
    intro off h1 h2 h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne4 : ∀ off : Nat, off < 32 → ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7) + off) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * base) := by
    intro off h1 h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  have hne07 : ADDR_NARR + BitVec.ofNat 64 (32 * base) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (base + 7)) := by
    intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
  refine ⟨t, hst.of_eq (by simp only [tSymFix.res]) (by simp only [tSymFix.res]), ?_, SymState.regsPreserved (by decide) s _, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [tSymFix.res, E.eval]; decide
  · refine ⟨?_, ?_, ?_⟩
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero, if_neg hne07,
        ↓reduceIte, hP, hshP, hn0.1]
      exact carryClear_rv64' l n0.1
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero,
        if_neg (hne1 8 (by decide) (by decide)), if_neg (hne2 8 (by decide)), ↓reduceIte]
      exact hn0.2.1
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero,
        if_neg (hne1 16 (by decide) (by decide)), if_neg (hne2 16 (by decide)), ↓reduceIte]
      exact hn0.2.2
  · refine ⟨?_, ?_, ?_⟩
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero,
        ↓reduceIte, hsh16, hn7.1]
      exact gateClear_rv64 n7.1
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero,
        if_neg (hne3 8 (by decide) (by decide)), if_neg (hne4 8 (by decide)), ↓reduceIte]
      exact hn7.2.1
    · rw [ht, SymState.toState_getMem]
      simp only [tSymFix.res, memEval, Addr.eval, E.eval, BinOp.eval, h27, h9, h224, h88, BitVec.add_zero,
        if_neg (hne3 16 (by decide) (by decide)), if_neg (hne4 16 (by decide)), ↓reduceIte]
      exact hn7.2.2
  · rw [ht]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hA := ha (ADDR_NARR.toNat + 32 * base, ADDR_NARR.toNat + 32 * base + 8) (by simp)
    have hB := ha (ADDR_NARR.toNat + 32 * (base + 7), ADDR_NARR.toNat + 32 * (base + 7) + 8) (by simp)
    simp only [tSymFix.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, h27, h224, BitVec.add_zero] at heq
       have hto := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hA hB hto; omega)

private theorem narrNodeC_of_memEqOutside' {ranges : List (Nat × Nat)} {s t : MachineState}
    {idx : Nat} {v : NodeC} (h : NarrNodeC s idx v) (hm : MemEqOutside ranges s t) (hidx : idx < 256)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * idx ∨ ADDR_NARR.toNat + 32 * (idx + 1) ≤ rng.1) :
    NarrNodeC t idx v := by
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) = s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

/-- `a0stub` for `l = 3`: `auth0 = T (256 + x)` read from the table (`x = lf ^^^ 1`), then `ret`. -/
theorem a0stub_tbl (s : MachineState) (hpc : s.pc = SG_PC_a0stub) (l : Fin 4) (hl : l.val = 3)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l.val) (x : Nat) (hx : x < 256)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 x) (T : Nat → NodeM) (htbl : TblInMem s T) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (T (256 + x)).1 ∧ t.getReg .x11 = (T (256 + x)).2.1.zeroExtend 64 ∧
      t.getReg .x12 = quint64 (T (256 + x)).2.2 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hpc' : s.pc = SG_PC_a0stub + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; rfl
  have hst1 := symRun_reloc a0SymChk a0IndepChk (a0Sub 0 2 a0BlkChk rfl (by decide)) s hpc'
    (by simp [Result.obligs, a0SymChk.res, Oblig.all])
  set u := a0SymChk.res.st.toState s (a0SymChk.res.pc.eval s + ((SG_PC_a0stub + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu
  have hne : (BitVec.ofNat 64 l.val != 3#64) = false := by
    have hl' : l = 3 := Fin.ext hl
    subst hl'; decide
  have hu_pc : u.pc = SG_PC_a0stub + BitVec.ofNat 64 (4 * 2) := by
    rw [hu, SymState.toState_pc]; simp only [a0SymChk.res, E.eval, CmpOp.eval, h10, hne, Bool.false_eq_true, ↓reduceIte]; decide
  have hregU : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil a0MemNilChk s _
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 x := (hregU .x11 (by decide)).trans h11
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hx2 : BitVec.ofNat 64 x + 256#64 = BitVec.ofNat 64 (256 + x) := by rw [bv_ofNat_add, Nat.add_comm]
  have ha0 : (BitVec.ofNat 64 (256 + x) <<< 5) + 0x100000#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + x)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have ha8 : (BitVec.ofNat 64 (256 + x) <<< 5) + 0x100008#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + x) + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have ha16 : (BitVec.ofNat 64 (256 + x) <<< 5) + 0x100010#64 = ADDR_TBL + BitVec.ofNat 64 (32 * (256 + x) + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_TBL, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  obtain ⟨hT0, hT8, hT16⟩ := htbl (256 + x) (by omega) (by omega)
  have hst2 := symRun_reloc a0SymTbl a0IndepTbl (a0Sub 2 7 a0BlkTbl rfl (by decide)) u hu_pc
    (by simp only [Result.obligs, a0SymTbl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu11, hx2, hsh5,
          ha0, ha8, ha16]
        refine ⟨?_, ?_, ?_⟩ <;>
          (apply accessValid_of_nat <;> (simp only [ADDR_TBL, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  set v := a0SymTbl.res.st.toState u (a0SymTbl.res.pc.eval u + ((SG_PC_a0stub + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hv
  have hv_pc : v.pc = SG_PC_a0stub + BitVec.ofNat 64 (4 * 9) := by
    rw [hv, SymState.toState_pc]; simp only [a0SymTbl.res, E.eval]; decide
  have hregV : RegsPreserved [.x6, .x7, .x10, .x11, .x12] u v := SymState.regsPreserved (by decide) u _
  have hmemV : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil a0MemNilTbl u _
  have hst3 := Steps.of_ret codeAt_SG_a0stub 9 rfl v hv_pc
  refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64),
    (hst1.trans (hst2.trans hst3)).of_eq (by simp [a0SymChk.res, a0SymTbl.res]) (by simp [a0SymChk.res, a0SymTbl.res]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [hregV .x1 (by decide), hregU .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hv, SymState.toState_getReg]
    simp only [a0SymTbl.res, RegFile.get, E.eval, BinOp.eval, hu11, hx2, hsh5, ha0, hmemU, hT0]
  · rw [MachineState.getReg_setPC, hv, SymState.toState_getReg]
    simp only [a0SymTbl.res, RegFile.get, E.eval, BinOp.eval, hu11, hx2, hsh5, ha8, hmemU, hT8]
  · rw [MachineState.getReg_setPC, hv, SymState.toState_getReg]
    simp only [a0SymTbl.res, RegFile.get, E.eval, BinOp.eval, hu11, hx2, hsh5, ha16, hmemU, hT16]
  · intro r hr
    rw [MachineState.getReg_setPC, hregV r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregU r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a
    rw [MachineState.getMem_setPC, hmemV, hmemU]

/-- `tstub` for `l = 3`: branch to `top3`, set `a0..a3 = (s0, s2, s3, 1)`, `jal wots_leaf_sign`. -/
theorem tstub_top3 (s : MachineState) (hpc : s.pc = SG_PC_tstub) (l : Fin 4) (hl : l.val = 3)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val) :
    ∃ t, Steps signImage s 7 7 t ∧ t.pc = SG_WL_BASE ∧
      t.getReg .x1 = SG_PC_tstub + BitVec.ofNat 64 (4 * 9) ∧
      t.getReg .x10 = s.getReg .x8 ∧ t.getReg .x11 = s.getReg .x18 ∧ t.getReg .x12 = s.getReg .x19 ∧
      t.getReg .x13 = 1#64 ∧
      RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hpc' : s.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; rfl
  have hst1 := symRun_reloc tSymChk tIndepChk (tSub 0 2 tBlkChk rfl (by decide)) s hpc'
    (by simp [Result.obligs, tSymChk.res, Oblig.all])
  set u := tSymChk.res.st.toState s (tSymChk.res.pc.eval s + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu
  have heq3 : (BitVec.ofNat 64 l.val == 3#64) = true := by
    have hl' : l = 3 := Fin.ext hl
    subst hl'; decide
  have hu_pc : u.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 4) := by
    rw [hu, SymState.toState_pc]; simp only [tSymChk.res, E.eval, CmpOp.eval, h8, heq3, ↓reduceIte]; decide
  have hregU : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilChk s _
  have hst2 := symRun_reloc tSymTop3 tIndepTop3 (tSub 4 4 tBlkTop3 rfl (by decide)) u hu_pc
    (by simp [Result.obligs, tSymTop3.res, Oblig.all])
  set v := tSymTop3.res.st.toState u (tSymTop3.res.pc.eval u + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with hv
  have hv_pc : v.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 8) := by
    rw [hv, SymState.toState_pc]; simp only [tSymTop3.res, E.eval]; decide
  have hregV : RegsPreserved [.x10, .x11, .x12, .x13] u v := SymState.regsPreserved (by decide) u _
  have hmemV : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil tMemNilTop3 u _
  have hf : fetch signImage v = some (.base (.JAL .x1 (-1436#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_tstub 8 0xa65ff0ef#32 rfl v hv_pc]; rfl
  have hst3 := Steps.of_jal_ra hf
  refine ⟨(v.setReg .x1 (v.pc + 4#64)).setPC (v.pc + signExtend21 (-1436#21)),
    (hst1.trans (hst2.trans hst3)).of_eq (by simp [tSymChk.res, tSymTop3.res]) (by simp [tSymChk.res, tSymTop3.res]),
    by change v.pc + _ = _; rw [hv_pc]; decide,
    by rw [jal_getReg_x1, hv_pc]; decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jal_getReg_ne _ _ _ (by decide), hv, SymState.toState_getReg]
    simp only [tSymTop3.res, RegFile.get, E.eval]; exact hregU .x8 (by decide)
  · rw [jal_getReg_ne _ _ _ (by decide), hv, SymState.toState_getReg]
    simp only [tSymTop3.res, RegFile.get, E.eval]; exact hregU .x18 (by decide)
  · rw [jal_getReg_ne _ _ _ (by decide), hv, SymState.toState_getReg]
    simp only [tSymTop3.res, RegFile.get, E.eval]; exact hregU .x19 (by decide)
  · rw [jal_getReg_ne _ _ _ (by decide), hv, SymState.toState_getReg]
    simp only [tSymTop3.res, RegFile.get, E.eval]
  · intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by subst h; decide)
    rw [jal_getReg_ne _ _ _ h1, hregV r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregU r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a
    rw [jal_getMem, hmemV, hmemU]

/-! ### Section 4: Single-Layer Specification `ht_layer_spec` (`[15..177]`) -/

private def hsLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def hsLayerMemRanges (l : Fin 4) : List (Nat × Nat) :=
  [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
   (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)),
   (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)),
   (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1500, 0x1780),
   (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
   (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * htH l),
   (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)]

private def hsLayerMaxSteps (l : Fin 4) : Nat :=
  wotsLeafSteps l + 230 * htCtrCap l + htTreeSteps l + 100

private def hsLayerMaxCycles (l : Fin 4) : Nat :=
  wotsLeafCycles l + 830 * htCtrCap l + htTreeCycles l + 100

private theorem ht_layer_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4)
    (hl3 : l.val < 3) (claim : BitVec 256) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15))
    (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimInMem s claim)
    (hsk : SkSeedInMem s skSeed)
    (hro : RodataAt s) :
    SimRun signImage s
      (htSignLayerIdeal skSeed pos l claim)
      (hsLayerMaxSteps l)
      (fun t out c =>
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x8 = BitVec.ofNat 64 l.val ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayerMaxSteps l ∧
        c.cycles ≤ hsLayerMaxCycles l ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges l) s t ∧
        match out.2.2 with
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
        | some (ls, rt) =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l ∧
            ClaimInMem t rt) := by
  set lf := htLeafIdx pos l with hlf_def
  set ta := htTreeAddr pos l with hta_def
  have hh_le10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hlf_pow : lf < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf_pow (Nat.pow_le_pow_right (by decide) hh_le10)
  have hlf_xor : lf ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) hlf1024 (by decide)
  have hta_lt : ta.toNat < 2 ^ 40 := htTreeAddr_toNat_lt pos hpos l
  have hwb_le : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  have hab_ge : 141 ≤ htAuthBase l := by fin_cases l <;> decide
  have hab_le : htAuthBase l + htH l ≤ 178 := by fin_cases l <;> decide
  have hhtBase : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    fin_cases l <;> decide
  have hhtBase' : 0xfffcb0#64 + (BitVec.ofNat 64 l.val <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [BitVec.add_comm]; exact hhtBase
  have hht96 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffd10#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12) := by
    fin_cases l <;> decide
  have hht88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht104 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 104#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 13) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht8 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 8#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hmem_h : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val)) = BitVec.ofNat 64 (htH l) := by
    simpa [htParamField] using hro.htParam l ⟨0, by decide⟩
  have hmem_sh : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12)) = BitVec.ofNat 64 (htShift l) := by
    simpa [htParamField] using hro.htParam l ⟨12, by decide⟩
  -- 1. `[15..34]` layer header + `[35]` JAL `wots_leaf_sign(l, lf ^^^ 1, ta, false)`
  have hstHdr := symRun_reloc hsSymLHdr hsIndepLHdr (hsSub 15 19 hsBlkLHdr rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase', hht96, BitVec.add_zero]
        fin_cases l <;> decide)
  set s1 := hsSymLHdr.res.st.toState s (hsSymLHdr.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 34) := by rw [hs1, SymState.toState_pc]; simp only [hsSymLHdr.res, E.eval]; decide
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x27, .x28, .x29] s s1 :=
    SymState.regsPreserved (by decide) s _
  have hmemHdr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilLHdr s _
  have hsh_s : (BitVec.ofNat 64 (htShift l)).toNat % 64 = htShift l := by fin_cases l <;> decide
  have hsh_h : (BitVec.ofNat 64 (htH l)).toNat % 64 = htH l := by fin_cases l <;> decide
  have hsh_sh : (BitVec.ofNat 64 (htShift l) + BitVec.ofNat 64 (htH l)).toNat % 64 = htShift l + htH l := by
    fin_cases l <;> decide
  have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase']
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htH l) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', BitVec.add_zero, hmem_h]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_s, hsh_h]
    exact htLeafIdx_rv64 pos hpos l
  have hs1_19 : s1.getReg .x19 = ta := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_sh]
    exact htTreeAddr_rv64 pos hpos l
  have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  -- 2869: `[35]` now calls `a0stub`, which passes `l < 3` on to `wots_leaf_sign`
  have hfjWL : fetch signImage s1 = some (.base (.JAL .x1 680#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_ht_sign 34 0x2a8000ef#32 rfl s1 hs1_pc]; rfl
  have hstJ := Steps.of_jal_ra hfjWL
  set s1j := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 680#21) with hs1j
  have hs1j_pc : s1j.pc = SG_PC_a0stub := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1j_10 : s1j.getReg .x10 = BitVec.ofNat 64 l.val := by
    rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [hsSymLHdr.res, RegFile.get, E.eval, h8]
  obtain ⟨s1a, hstA, hs1a_pc, hs1a_reg, hs1a_mem⟩ := a0stub_pass s1j hs1j_pc l hl3 hs1j_10
  have hstJWL := hstJ.trans hstA
  have hs1a_r : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → s1a.getReg r = s1.getReg r := fun r h1 h5 => by
    rw [hs1a_reg r (fun hm => h5 (by simpa using hm)), hs1j, jal_getReg_ne _ _ _ h1]
  have hs1a_ra : s1a.getReg .x1 = s1.pc + 4#64 := by
    rw [hs1a_reg .x1 (by decide), hs1j, jal_getReg_x1]
  have hs1a_m : ∀ a, s1a.getMem a = s1.getMem a := fun a => by rw [hs1a_mem, hs1j, jal_getMem]
  have hwl := wotsLeafSign_spec skSeed l (lf ^^^ 1) hlf_xor ta hta_lt false (fun _ => 0) (fun h => by cases h) s1a
    hs1a_pc
    (by rw [hs1a_r _ (by decide) (by decide), hregHdr .x2 (by decide), hsp])
    (by rw [hs1a_r _ (by decide) (by decide), hs1, SymState.toState_getReg]; simp [hsSymLHdr.res, RegFile.get, E.eval, h8])
    (by rw [hs1a_r _ (by decide) (by decide), hs1, SymState.toState_getReg]
        simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
          hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
          hsh_s, hsh_h, htLeafIdx_rv64 pos hpos l]
        rw [← hlf_def, hxor1])
    (by rw [hs1a_r _ (by decide) (by decide), hs1, SymState.toState_getReg]
        simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
          hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
          hsh_sh, htTreeAddr_rv64 pos hpos l, ← hta_def])
    (by rw [hs1a_r _ (by decide) (by decide), hs1, SymState.toState_getReg]; simp [hsSymLHdr.res, RegFile.get, E.eval])
    ⟨by rw [hs1a_m, hmemHdr]; exact hsk.1, by rw [hs1a_m, hmemHdr]; exact hsk.2⟩
    (hro.of_memEqOutside (ranges := []) (fun a _ => by rw [hs1a_m, hmemHdr]) (fun _ h => by cases h))
    (fun h => by cases h)
  unfold htSignLayerIdeal
  have hstep : SimRun signImage s
      (wotsLeafSignIdeal skSeed l (lf ^^^ 1) ta false (fun _ => 0) >>= fun auth0Res =>
        htGrindIdeal l lf ta claim (carryTarget l auth0Res.1) (htCtrCap l) 0 0 >>= fun gr =>
        match gr.2 with
        | none => pure (wotsLeafBlocks l + gr.1, gr.1, none)
        | some (ctr, ans) =>
          htTreeIdeal skSeed l lf ta auth0Res.1 (fun c => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c) >>= fun tr =>
          pure (htLayerDetBlocks l + gr.1, gr.1,
            some (({ wots := tr.1, auth := tr.2.1, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l), tr.2.2)))
      ((hsSymLHdr.res.steps + 3 + wotsLeafSteps l) + (30 + 230 * htCtrCap l + (11 + htTreeSteps l)))
      (fun t out c =>
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x8 = BitVec.ofNat 64 l.val ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayerMaxSteps l ∧
        c.cycles ≤ hsLayerMaxCycles l ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges l) s t ∧
        match out.2.2 with
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
        | some (ls, rt) =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l ∧
            ClaimInMem t rt) :=
    SimRun.bind_flat (SimRun.steps_then (hstHdr.trans hstJWL) hwl) (m₂ := 30 + 230 * htCtrCap l + (11 + htTreeSteps l)) (fun s2 auth0Res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_10, hs2_11, hs2_12, _, hregWL, hmemWL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      set auth0 := auth0Res.1 with hauth0_def
      have hs2_pc' : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hs2_pc, hs1a_ra, hs1_pc]; decide
      have hmem02 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s2 := fun a ha => by
        rw [hmemWL a (fun rng hrng => by unfold wotsLeafSignMemRanges at hrng; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrng; exact ha rng hrng),
          hs1a_m, hmemHdr]
      have hro2 : RodataAt s2 := hro.of_memEqOutside hmem02 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have hclaim2 : ClaimInMem s2 claim :=
        have hcl : ∀ off : Nat, off < 32 → s2.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
          hmem02 _ (fun rng hrng => by
            have hto : (ADDR_CLAIM + BitVec.ofNat 64 off).toNat = 0x1080 + off := by
              simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (simp only [WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
        ⟨(hcl 0 (by decide)).trans hclaim.1, (hcl 8 (by decide)).trans hclaim.2.1,
         (hcl 16 (by decide)).trans hclaim.2.2.1, (hcl 24 (by decide)).trans hclaim.2.2.2⟩
      -- 2. `[36..40]` store `auth0` into `ADDR_AUTH0`
      have hstA0 := symRun_reloc hsSymAuth0St hsIndepAuth0St (hsSub 35 4 hsBlkAuth0St rfl (by decide)) s2 hs2_pc'
        (by simp [Result.obligs, hsSymAuth0St.res, Oblig.all])
      set s3a := hsSymAuth0St.res.st.toState s2 (hsSymAuth0St.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs3a
      have hs3a_pc : s3a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hs3a, SymState.toState_pc]; simp only [hsSymAuth0St.res, E.eval]; decide
      have hregA0 : RegsPreserved [.x5] s2 s3a := SymState.regsPreserved (by decide) s2 _
      have hmemA0 : MemEqOutside [(ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3a := by
        rw [hs3a]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
        simp only [hsSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp [ADDR_AUTH0] at h0)
      have hauth0_3a : Auth0InMem s3a auth0 := ⟨
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_10],
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_11],
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_12]⟩
      -- 3. `[41..65]` compute `target` + copy `ta, claim, 0, 0` into `HBUF[1..7]` + init grind regs
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := by rw [hregWL .x8 (by decide), hs1a_r _ (by decide) (by decide), hregHdr .x8 (by decide), h8]
      have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by rw [hregWL .x9 (by decide), hs1a_r _ (by decide) (by decide), hs1_9]
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := by rw [hregWL .x18 (by decide), hs1a_r _ (by decide) (by decide), hs1_18]
      have hs2_19 : s2.getReg .x19 = ta := by rw [hregWL .x19 (by decide), hs1a_r _ (by decide) (by decide), hs1_19]
      have hs2_27 : s2.getReg .x27 = BitVec.ofNat 64 (htH l) := by rw [hregWL .x27 (by decide), hs1a_r _ (by decide) (by decide), hs1_27]
      have hs3a_9 : s3a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregA0 .x9 (by decide)).trans hs2_9
      have hstTgt := symRun_reloc hsSymTgt hsIndepTgt (hsSub 39 8 hsBlkTgt rfl (by decide)) s3a hs3a_pc
        (by simp only [Result.obligs, hsSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3a_9, hht88]
            fin_cases l <;> decide)
      set s3b := hsSymTgt.res.st.toState s3a (hsSymTgt.res.pc.eval s3a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs3b
      have hs3b_pc : s3b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 47) := by rw [hs3b, SymState.toState_pc]; simp only [hsSymTgt.res, E.eval]; decide
      have hregTgt : RegsPreserved [.x5, .x6, .x7, .x22] s3a s3b := SymState.regsPreserved (by decide) s3a _
      have hmemTgt : MemEqOutside [(0x1008, 0x1010)] s3a s3b := by
        rw [hs3b]; apply SymState.memEqOutside s3a _
        intro kv hkv a ha; have h0 := ha (0x1008, 0x1010) (by simp)
        simp only [hsSymTgt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; simp at h0
      have hs3b_5 : s3b.getReg .x5 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3b_6 : s3b.getReg .x6 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3b_22 : s3b.getReg .x22 = BitVec.ofNat 64 (carryTarget l auth0) := by
        rw [hs3b, SymState.toState_getReg]
        have hP_3a : s3a.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
          rw [hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; fin_cases l <;> decide)]
          simpa [htParamField] using hro2.htParam l ⟨11, by decide⟩
        have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
        simp only [hsSymTgt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3a_9, hht88, hP_3a, hsh_P,
          (hregA0 .x10 (by decide)).trans hs2_10]
        simpa [carryTarget] using carryTarget_rv64 l auth0.1
      have hstCp0 := symRun_reloc hsSymDigCp0 hsIndepDigCp0 (hsSub 47 2 hsBlkDigCp0 rfl (by decide)) s3b hs3b_pc
        (by simp [Result.obligs, hsSymDigCp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5, hs3b_6]; decide)
      set s3c := hsSymDigCp0.res.st.toState s3b (hsSymDigCp0.res.pc.eval s3b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs3c
      have hs3c_pc : s3c.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 49) := by rw [hs3c, SymState.toState_pc]; simp only [hsSymDigCp0.res, E.eval]; decide
      have hregCp0 : RegsPreserved [.x7] s3b s3c := SymState.regsPreserved (by decide) s3b _
      have hmemCp0 : MemEqOutside [(0x1010, 0x1018)] s3b s3c := by
        rw [hs3c]; apply SymState.memEqOutside s3b _
        intro kv hkv a ha; have h0 := ha (0x1010, 0x1018) (by simp)
        simp only [hsSymDigCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3b_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3c_5 : s3c.getReg .x5 = ADDR_HBUF := (hregCp0 .x5 (by decide)).trans hs3b_5
      have hs3c_6 : s3c.getReg .x6 = ADDR_HBUF := (hregCp0 .x6 (by decide)).trans hs3b_6
      have hstCp1 := symRun_reloc hsSymDigCp1 hsIndepDigCp1 (hsSub 49 2 hsBlkDigCp1 rfl (by decide)) s3c hs3c_pc
        (by simp [Result.obligs, hsSymDigCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3c_5, hs3c_6]; decide)
      set s3d := hsSymDigCp1.res.st.toState s3c (hsSymDigCp1.res.pc.eval s3c + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs3d
      have hs3d_pc : s3d.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hs3d, SymState.toState_pc]; simp only [hsSymDigCp1.res, E.eval]; decide
      have hregCp1 : RegsPreserved [.x7] s3c s3d := SymState.regsPreserved (by decide) s3c _
      have hmemCp1 : MemEqOutside [(0x1018, 0x1020)] s3c s3d := by
        rw [hs3d]; apply SymState.memEqOutside s3c _
        intro kv hkv a ha; have h0 := ha (0x1018, 0x1020) (by simp)
        simp only [hsSymDigCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3c_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3d_5 : s3d.getReg .x5 = ADDR_HBUF := (hregCp1 .x5 (by decide)).trans hs3c_5
      have hs3d_6 : s3d.getReg .x6 = ADDR_HBUF := (hregCp1 .x6 (by decide)).trans hs3c_6
      have hstCp2 := symRun_reloc hsSymDigCp2 hsIndepDigCp2 (hsSub 51 2 hsBlkDigCp2 rfl (by decide)) s3d hs3d_pc
        (by simp [Result.obligs, hsSymDigCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3d_5, hs3d_6]; decide)
      set s3e := hsSymDigCp2.res.st.toState s3d (hsSymDigCp2.res.pc.eval s3d + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs3e
      have hs3e_pc : s3e.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hs3e, SymState.toState_pc]; simp only [hsSymDigCp2.res, E.eval]; decide
      have hregCp2 : RegsPreserved [.x7] s3d s3e := SymState.regsPreserved (by decide) s3d _
      have hmemCp2 : MemEqOutside [(0x1020, 0x1028)] s3d s3e := by
        rw [hs3e]; apply SymState.memEqOutside s3d _
        intro kv hkv a ha; have h0 := ha (0x1020, 0x1028) (by simp)
        simp only [hsSymDigCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3d_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3e_5 : s3e.getReg .x5 = ADDR_HBUF := (hregCp2 .x5 (by decide)).trans hs3d_5
      have hs3e_6 : s3e.getReg .x6 = ADDR_HBUF := (hregCp2 .x6 (by decide)).trans hs3d_6
      have hstCp3 := symRun_reloc hsSymDigCp3 hsIndepDigCp3 (hsSub 53 9 hsBlkDigCp3 rfl (by decide)) s3e hs3e_pc
        (by simp [Result.obligs, hsSymDigCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3e_5, hs3e_6]; decide)
      set s3f := hsSymDigCp3.res.st.toState s3e (hsSymDigCp3.res.pc.eval s3e + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hs3f
      have hs3f_pc : s3f.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 62) := by rw [hs3f, SymState.toState_pc]; simp only [hsSymDigCp3.res, E.eval]; decide
      have hregCp3 : RegsPreserved [.x5, .x7, .x20, .x23] s3e s3f := SymState.regsPreserved (by decide) s3e _
      have hmemCp3 : MemEqOutside [(0x1028, 0x1040)] s3e s3f := by
        rw [hs3f]; apply SymState.memEqOutside s3e _
        intro kv hkv a ha; have h0 := ha (0x1028, 0x1040) (by simp)
        simp only [hsSymDigCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, hs3e_5] at heq; subst heq; simp [ADDR_HBUF] at h0)
      have hreg23f : RegsPreserved [.x5, .x6, .x7, .x20, .x22, .x23] s2 s3f := fun r hr => by
        rw [hregCp3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregCp1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregTgt r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmem23f : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3f := fun a ha => by
        have hH := ha (0x1000, 0x1060) (by simp)
        have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
        rw [hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemTgt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemA0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hA)]
      have hs3f_9 : s3f.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hreg23f .x9 (by decide)).trans hs2_9
      have hstGrI := symRun_reloc hsSymGrInit hsIndepGrInit (hsSub 62 1 hsBlkGrInit rfl (by decide)) s3f hs3f_pc
        (by simp only [Result.obligs, hsSymGrInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3f_9, hht104]
            fin_cases l <;> decide)
      set s3 := hsSymGrInit.res.st.toState s3f (hsSymGrInit.res.pc.eval s3f + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrInit.res, E.eval]; decide
      have hregGrI : RegsPreserved [.x21] s3f s3 := SymState.regsPreserved (by decide) s3f _
      have hmemGrI : ∀ a, s3.getMem a = s3f.getMem a := SymState.memEq_of_nil hsMemNilGrInit s3f _
      have hro3f : RodataAt s3f := hro2.of_memEqOutside hmem23f (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
      have hro3 : RodataAt s3 := hro3f.of_getMem_eq fun a _ => hmemGrI a
      have hhbuf3 : HBufWotsDigReady s3 ta claim := by
        have hw1 : s3b.getMem (ADDR_HBUF + 8#64) = ta := by
          rw [hs3b, SymState.toState_getMem]
          simp [hsSymTgt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, (hregA0 .x19 (by decide)).trans hs2_19]
        have hw2 : s3c.getMem (ADDR_HBUF + 16#64) = claim.extractLsb' 0 64 := by
          rw [hs3c, SymState.toState_getMem]
          simp only [hsSymDigCp0.res, memEval, Addr.eval, E.eval, hs3b_5, hs3b_6, BitVec.add_zero, ↓reduceIte]
          rw [hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.1
        have hw3 : s3d.getMem (ADDR_HBUF + 24#64) = claim.extractLsb' 64 64 := by
          rw [hs3d, SymState.toState_getMem]
          simp only [hsSymDigCp1.res, memEval, Addr.eval, E.eval, hs3c_5, hs3c_6, ↓reduceIte]
          rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.1
        have hw4 : s3e.getMem (ADDR_HBUF + 32#64) = claim.extractLsb' 128 64 := by
          rw [hs3e, SymState.toState_getMem]
          simp only [hsSymDigCp2.res, memEval, Addr.eval, E.eval, hs3d_5, hs3d_6, ↓reduceIte]
          rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.1
        have hw567 : s3f.getMem (ADDR_HBUF + 40#64) = claim.extractLsb' 192 64 ∧
            s3f.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ s3f.getMem (ADDR_HBUF + 56#64) = 0#64 := by
          have hcl3e : s3e.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64 := by
            rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.2
          refine ⟨?_, ?_, ?_⟩
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, hs3e_6, ADDR_HBUF, hcl3e]; exact hcl3e
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
        refine ⟨?_, ?_, ?_, ?_, (hmemGrI _).trans hw567.1, (hmemGrI _).trans hw567.2.1, (hmemGrI _).trans hw567.2.2⟩
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw1]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw2]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw3]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw4]
      have hstPrep23 := (((((hstA0.trans hstTgt).trans hstCp0).trans hstCp1).trans hstCp2).trans hstCp3).trans hstGrI
      have hreg23 : RegsPreserved [.x5, .x6, .x7, .x20, .x21, .x22, .x23] s2 s3 := fun r hr =>
        (hregGrI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg23f r (fun hm => hr (reg_mem_of_subset rfl hm)))
      have hmem23 : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3 := fun a ha =>
        (hmemGrI a).trans (hmem23f a ha)
      -- 4. WOTS digest grind (`[66..84]`)
      have hcap_pos : 0 < htCtrCap l := by fin_cases l <;> decide
      have htgt_lt64 : carryTarget l auth0 < 2 ^ 64 := lt_trans (carryTarget_lt l auth0) (by fin_cases l <;> decide)
      have hgr := ht_grind_spec l lf hlf1024 ta claim (carryTarget l auth0) htgt_lt64 (htCtrCap l) 0 0 (by omega) hcap_pos s3 hs3_pc
        ((hreg23 .x8 (by decide)).trans hs2_8)
        (by rw [hregGrI .x20 (by decide), hs3f, SymState.toState_getReg]; simp [hsSymDigCp3.res, RegFile.get, E.eval])
        (by rw [hs3, SymState.toState_getReg]; simp only [hsSymGrInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3f_9, hht104]
            simpa [htParamField] using hro3f.htParam l ⟨13, by decide⟩)
        (by rw [hregGrI .x22 (by decide), hregCp3 .x22 (by decide), hregCp2 .x22 (by decide), hregCp1 .x22 (by decide),
              hregCp0 .x22 (by decide), hs3b_22])
        (by rw [hregGrI .x23 (by decide), hs3f, SymState.toState_getReg]
            have h3e8 : s3e.getReg .x8 = BitVec.ofNat 64 l.val := by
              rw [hregCp2 .x8 (by decide), hregCp1 .x8 (by decide), hregCp0 .x8 (by decide),
                hregTgt .x8 (by decide), hregA0 .x8 (by decide), hs2_8]
            have h3e18 : s3e.getReg .x18 = BitVec.ofNat 64 lf := by
              rw [hregCp2 .x18 (by decide), hregCp1 .x18 (by decide), hregCp0 .x18 (by decide),
                hregTgt .x18 (by decide), hregA0 .x18 (by decide), hs2_18]
            simp only [hsSymDigCp3.res, RegFile.get, E.eval, BinOp.eval, h3e8, h3e18,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl])
        hhbuf3 hro3
      refine (SimRun.bind_flat (SimRun.steps_then hstPrep23 hgr) (m₂ := 11 + htTreeSteps l) (fun s4 gr c2 hP2 _ => by
        obtain ⟨c2', ⟨hgr_pos, hgr_le, hblk2, hcal2, hst2, hcyc2, hreg34, hmem34, hgr_match⟩, _, hc2_eq⟩ := hP2
        have hreg04 : RegsPreserved hsLayerClob s s4 := fun r hr => by
          rw [hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg23 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hs1a_r r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)),
            hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem04 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1780), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
            (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s4 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hW := ha (0x1500, 0x1780) (by simp)
          have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
          have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
          rw [hmem34 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl; exact hH; omega),
            hmem23 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hA]),
            hmem02 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl; exact hH; omega; exact hS)]
        cases hgr2 : gr.2 with
        | none =>
          rw [hgr2] at hgr_match
          refine (SimRun.of_steps_val (wotsLeafBlocks l + gr.1, gr.1, none) (Steps.refl s4)).conseq (Nat.zero_le _) ?_
          rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq, hc2_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
            hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 ⊢
          refine ⟨(hreg34 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hs2_sp),
            (hreg34 .x8 (by decide)).trans ((hreg23 .x8 (by decide)).trans hs2_8),
            by omega, by omega, by omega, by omega, hreg04,
            hmem04.mono (fun a ha rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl <;> exact ha _ (by unfold hsLayerMemRanges; simp)),
            hgr_match⟩
        | some pair =>
          rcases pair with ⟨ctr, ans⟩
          rw [hgr2] at hgr_match
          obtain ⟨hs4_pc, hs4_20, hctr_lt, hacc, hdig4⟩ := hgr_match
          -- 5. `[85..90]` store `ctr` to `ADDR_CTRS[l]` + `[91]` load `s5 = htN l`
          have hctr_addr : (BitVec.ofNat 64 l.val <<< 3) + 0x10c0#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) := by
            fin_cases l <;> decide
          have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 l.val := (hreg34 .x8 (by decide)).trans ((hreg23 .x8 (by decide)).trans hs2_8)
          have hstCtr := symRun_reloc hsSymCtrSt hsIndepCtrSt (hsSub 81 5 hsBlkCtrSt rfl (by decide)) s4 hs4_pc
            (by simp only [Result.obligs, hsSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero]
                fin_cases l <;> decide)
          set s5a := hsSymCtrSt.res.st.toState s4 (hsSymCtrSt.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 81)) - 0x1000#64)) with hs5a
          have hs5c_pc : s5a.pc = SG_PC_tstub := by rw [hs5a, SymState.toState_pc]; simp only [hsSymCtrSt.res, E.eval]; decide
          have hregCtr : RegsPreserved [.x5, .x6, .x20] s4 s5a := SymState.regsPreserved (by decide) s4 _
          have hmemCtr : MemEqOutside [(ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1))] s4 s5a := by
            rw [hs5a]; apply SymState.memEqOutside s4 _
            intro kv hkv a ha; have h0 := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by simp)
            simp only [hsSymCtrSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
            intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero] at heq
            have hto := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega
          have hctr_mem5a : s5a.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
            rw [hs5a, SymState.toState_getMem]
            simp only [hsSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_8, hs4_20,
              show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero, ↓reduceIte]
          have hs5c_9 : s5a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) :=
            (hregCtr .x9 (by decide)).trans ((hreg34 .x9 (by decide)).trans ((hreg23 .x9 (by decide)).trans hs2_9))
          obtain ⟨s5b, hstT, hs5a_pc, hs5b_20, hregT, hmemT⟩ :=
            tstub_pass s5a hs5c_pc l hl3 ((hregCtr .x8 (by decide)).trans hs4_8)
          have hs5a_9 : s5b.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregT .x9 (by decide)).trans hs5c_9
          have hstTrI := symRun_reloc hsSymTreeInit hsIndepTreeInit (hsSub 86 1 hsBlkTreeInit rfl (by decide)) s5b hs5a_pc
            (by simp only [Result.obligs, hsSymTreeInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5a_9, hht8]
                fin_cases l <;> decide)
          set s5 := hsSymTreeInit.res.st.toState s5b (hsSymTreeInit.res.pc.eval s5b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with hs5
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 87) := by rw [hs5, SymState.toState_pc]; simp only [hsSymTreeInit.res, E.eval]; decide
          have hregTrI0 : RegsPreserved [.x21] s5b s5 := SymState.regsPreserved (by decide) s5b _
          have hregTrI : RegsPreserved [.x5, .x20, .x21] s5a s5 :=
            hregT.trans hregTrI0 (fun _ hm => reg_mem_of_subset rfl hm) (fun _ hm => reg_mem_of_subset rfl hm)
          have hmemTrI : ∀ a, s5.getMem a = s5a.getMem a := fun a =>
            (SymState.memEq_of_nil hsMemNilTreeInit s5b _ a).trans (hmemT a)
          have hro4 : RodataAt s4 := hro3.of_memEqOutside hmem34 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hro5a : RodataAt s5a := hro4.of_memEqOutside hmemCtr (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)
          have hro5 : RodataAt s5 := hro5a.of_getMem_eq fun a _ => hmemTrI a
          have hsk5 : SkSeedInMem s5 skSeed :=
            ((hsk.of_memEqOutside hmem04 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl | rfl <;> decide)).of_memEqOutside
              hmemCtr (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)).of_memEqOutside
              (ranges := []) (fun a _ => hmemTrI a) (fun _ h => by cases h)
          have hauth0_5 : Auth0InMem s5 auth0 := by
            have h3f : Auth0InMem s3f auth0 := hauth0_3a.of_memEqOutside
              (ranges := [(0x1000, 0x1060)]) (fun a ha => by
                have h0 := ha (0x1000, 0x1060) (by simp)
                rw [hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                  hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                  hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                  hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                  hmemTgt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)])
              (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)
            have h3 : Auth0InMem s3 auth0 := ⟨(hmemGrI _).trans h3f.1, (hmemGrI _).trans h3f.2.1, (hmemGrI _).trans h3f.2.2⟩
            have h4 : Auth0InMem s4 auth0 := h3.of_memEqOutside hmem34 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> (left; decide))
            have h5a : Auth0InMem s5a auth0 := h4.of_memEqOutside hmemCtr (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; left; fin_cases l <;> decide)
            exact ⟨(hmemTrI _).trans h5a.1, (hmemTrI _).trans h5a.2.1, (hmemTrI _).trans h5a.2.2⟩
          have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := by
            unfold wotsAcceptAns wotsAcceptC at hacc; exact (Bool.and_eq_true _ _ |>.mp hacc).1
          have hdig5 : ∀ ch : Fin (htL l), s5.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) =
              BitVec.ofNat 64 (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch) := fun ch => by
            have hL23 := htL_le_23 l; have := ch.isLt
            rw [hmemTrI, hmemCtr _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; right
              simp only [ADDR_WOTS_DIG, ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hdig4 ch
          -- 6. `[92..176]` `ht_tree_spec` -> `[177]`
          have htr := ht_tree_spec skSeed l lf hlf_pow ta hta_lt auth0
            (fun ch => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch)
            (fun ch => extractDigitC_le_max l _ _ hval ch) s5 hs5_pc
            ((hregTrI .x2 (by decide)).trans ((hregCtr .x2 (by decide)).trans ((hreg34 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hs2_sp))))
            ((hregTrI .x8 (by decide)).trans ((hregCtr .x8 (by decide)).trans hs4_8))
            ((hregTrI0 .x9 (by decide)).trans hs5a_9)
            ((hregTrI .x18 (by decide)).trans ((hregCtr .x18 (by decide)).trans ((hreg34 .x18 (by decide)).trans ((hreg23 .x18 (by decide)).trans hs2_18))))
            ((hregTrI .x19 (by decide)).trans ((hregCtr .x19 (by decide)).trans ((hreg34 .x19 (by decide)).trans ((hreg23 .x19 (by decide)).trans hs2_19))))
            (by rw [hregTrI0 .x20 (by decide), hs5b_20])
            (by rw [hs5, SymState.toState_getReg]; simp only [hsSymTreeInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5a_9, hht8]
                rw [hmemT]; simpa [htParamField] using hro5a.htParam l ⟨1, by decide⟩)
            ((hregTrI .x27 (by decide)).trans ((hregCtr .x27 (by decide)).trans ((hreg34 .x27 (by decide)).trans ((hreg23 .x27 (by decide)).trans hs2_27))))
            hsk5 hro5 hauth0_5 hdig5
          refine (SimRun.bind_pure (fun tr : (Fin (htL l) → NodeC) × (Fin (htH l) → NodeM) × BitVec 256 =>
              (htLayerDetBlocks l + gr.1, gr.1,
               some (({ wots := tr.1, auth := tr.2.1, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l), tr.2.2)))
            (SimRun.steps_then ((hstCtr.trans hstT).trans hstTrI) htr)).conseq
            (by simp only [hsSymCtrSt.res, hsSymTreeInit.res]; omega) ?_
          rintro t' out' c3 ⟨tr, ⟨c3', ⟨ht_pc, ht_sp, ht_wots, ht_auth, ht_claim, hreg5t, hmem5t, hc3_st, hc3_cyc, hc3_blk, hc3_cal⟩, _, hc3_eq⟩, rfl⟩ _
          have hctr_bv : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt (htCtrCap_le_powBits l))]
          have hctr_mem_t : t'.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
            rw [hmem5t _ (fun rng hrng => by
              unfold htTreeMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (simp only [ADDR_CTRS, ADDR_NARR, ADDR_CLAIM, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; fin_cases l <;> omega)),
              hmemTrI, hctr_mem5a]
          rw [hc1_eq, hc2_eq, hc3_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
            hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, hsSymCtrSt.res, hsSymTreeInit.res,
            htLayerDetBlocks, hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 hc3_st hc3_cyc ⊢
          refine ⟨ht_sp,
            (hreg5t .x8 (by decide)).trans ((hregTrI .x8 (by decide)).trans ((hregCtr .x8 (by decide)).trans hs4_8)),
            by omega, by omega, by omega, by omega,
            fun r hr => (hreg5t r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
              ((hregTrI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
                ((hregCtr r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg04 r hr))),
            fun a ha => by
              have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold hsLayerMemRanges; simp)
              have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)) (by unfold hsLayerMemRanges; simp)
              have hCT := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by unfold hsLayerMemRanges; simp)
              have hH := ha (0x1000, 0x1060) (by unfold hsLayerMemRanges; simp)
              have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by unfold hsLayerMemRanges; simp)
              have hW := ha (0x1500, 0x1780) (by unfold hsLayerMemRanges; simp)
              have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by unfold hsLayerMemRanges; simp)
              have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * htH l) (by unfold hsLayerMemRanges; simp)
              have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by unfold hsLayerMemRanges; simp)
              rw [hmem5t a (fun rng hrng => by
                    unfold htTreeMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hNW
                    · exact hNA
                    · exact hH
                    · exact hC
                    · omega
                    · exact hM
                    · exact hS),
                hmemTrI a,
                hmemCtr a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hCT),
                hmem04 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; exact hA; exact hS])],
            ht_pc, ht_wots, ht_auth, by rw [hctr_bv]; exact hctr_mem_t, by rw [hctr_bv]; exact hctr_lt, ht_claim⟩)).conseq
        (by simp only [hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res, hsSymDigCp2.res,
              hsSymDigCp3.res, hsSymGrInit.res]; omega) (fun _ _ _ h _ => h))
  exact hstep.conseq (by simp only [hsSymLHdr.res, hsLayerMaxSteps]; omega) (fun _ _ _ h _ => h)

/-- The `top3` tail from `tstub` (`l = 3`): record leaf `lf` (its WOTS signature into `NARR`), copy the
authentication path from the table, clear the carry/gate fields, then `j ht_sign[177]`. -/
private theorem ht_top3_tail_spec (skSeed : Node) (l : Fin 4) (hl : l = 3) (lf : Nat) (hlf : lf < 256)
    (ta : Word) (hta : ta.toNat < 2 ^ 40) (dig : Fin (htL l) → Nat) (hdig_le : ∀ c, dig c ≤ htW l - 1)
    (T : Nat → NodeM) (s : MachineState)
    (hpc : s.pc = SG_PC_tstub) (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 lf) (h19 : s.getReg .x19 = ta)
    (hsk : SkSeedInMem s skSeed) (hro : RodataAt s) (htbl : TblInMem s T)
    (hwdig : ∀ ch : Fin (htL l), s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) = BitVec.ofNat 64 (dig ch)) :
    SimRun signImage s (wotsLeafSignIdeal skSeed l lf ta true dig) (7 + wotsLeafSteps l + 144)
      (fun t res c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (res.2 ch)) ∧
        (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (topAuthOfL l T lf j)) ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
          (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)),
          (0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s t ∧
        c.steps ≤ 7 + wotsLeafSteps l + 144 ∧ c.cycles ≤ 7 + wotsLeafCycles l + 144 ∧
        c.blocks = wotsLeafBlocks l ∧ c.calls = wotsLeafCalls l) := by
  subst hl
  obtain ⟨s1, hst1, hs1_pc, hs1_ra, hs1_10, hs1_11, hs1_12, hs1_13, hreg1, hmem1⟩ := tstub_top3 s hpc 3 rfl h8
  have hwl := wotsLeafSign_spec skSeed 3 lf (by omega) ta hta true dig (fun _ => hdig_le) s1 hs1_pc
    (by rw [hreg1 .x2 (by decide), hsp]) (by rw [hs1_10, h8]) (by rw [hs1_11, h18]) (by rw [hs1_12, h19])
    (by rw [hs1_13]; rfl)
    (hsk.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (fun _ h => by cases h))
    (hro.of_getMem_eq fun a _ => hmem1 a)
    (fun _ ch => by rw [hmem1]; exact hwdig ch)
  refine SimRun.then_steps_var (SimRun.steps_then hst1 hwl) (fun s2 res c hP _ => ?_)
  obtain ⟨c', ⟨hs2_pc, hs2_sp, _, _, _, hwots, hreg2, hmem2, hc_st, hc_cyc, hc_blk, hc_cal⟩, _, hc_eq⟩ := hP
  have hs2_pc' : s2.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 9) := by rw [hs2_pc, hs1_ra]; decide
  have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 384 := by
    rw [hreg2 .x9 (by decide), hreg1 .x9 (by decide), h9]; rfl
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := by rw [hreg2 .x18 (by decide), hreg1 .x18 (by decide), h18]
  have hro2 : RodataAt s2 := (hro.of_getMem_eq fun a _ => hmem1 a).of_memEqOutside hmem2 (fun rng hrng => by
    unfold wotsLeafSignMemRanges at hrng
    simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;> decide)
  have htbl2 : TblInMem s2 T := (htbl.of_memEqOutside (ranges := []) (fun a _ => hmem1 a) (fun _ h => by cases h)).of_memEqOutside
    hmem2 (fun rng hrng => by
      unfold wotsLeafSignMemRanges at hrng
      simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl <;> decide)
  have hab : s2.getMem (DATA_BASE + BitVec.ofNat 64 384 + 120#64) = BitVec.ofNat 64 (htAuthBase 3) :=
    hro2.htParam 3 ⟨15, by decide⟩
  have hPm : s2.getMem (DATA_BASE + BitVec.ofNat 64 (128 * (3 : Fin 4).val + 8 * 11)) = BitVec.ofNat 64 (htP 3) := by
    simpa [htParamField] using hro2.htParam 3 ⟨11, by decide⟩
  -- init `[9..14]`
  have hstI := symRun_reloc tSymInit tIndepInit (tSub 9 6 tBlkInit rfl (by decide)) s2 hs2_pc'
    (by simp only [Result.obligs, tSymInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_9]; decide)
  set s3 := tSymInit.res.st.toState s2 (tSymInit.res.pc.eval s2 + ((SG_PC_tstub + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_PC_tstub + BitVec.ofNat 64 (4 * 15) := by
    rw [hs3, SymState.toState_pc]; simp only [tSymInit.res, E.eval]; decide
  have hregI : RegsPreserved [.x5, .x25, .x26, .x27, .x31] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemI : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilInit s2 _
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 0 := by
    rw [hs3, SymState.toState_getReg]; simp only [tSymInit.res, RegFile.get, E.eval]
  have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 ((256 + lf) >>> 0) := by
    rw [hs3, SymState.toState_getReg]; simp only [tSymInit.res, RegFile.get, E.eval, BinOp.eval, hs2_18]
    rw [Nat.shiftRight_zero, bv_ofNat_add, Nat.add_comm]
  have hs3_27 : s3.getReg .x27 = ADDR_NARR + BitVec.ofNat 64 (32 * htAuthBase 3) := by
    rw [hs3, SymState.toState_getReg]; simp only [tSymInit.res, RegFile.get, E.eval, BinOp.eval, hs2_9, hab]; decide
  have htbl3 : TblInMem s3 T := htbl2.of_memEqOutside (ranges := []) (fun a _ => hmemI a) (fun _ h => by cases h)
  -- copy loop `[15..30]`
  obtain ⟨s4, hst4, hs4_pc, hreg4, hnodes4, hmem4⟩ :=
    ht_t3loop_spec (htAuthBase 3) lf (by decide) hlf T 8 0 rfl (by decide) s3 hs3_pc hs3_25 hs3_26 hs3_27 htbl3
  have hs4_27 : s4.getReg .x27 = ADDR_NARR + BitVec.ofNat 64 (32 * htAuthBase 3) := (hreg4 .x27 (by decide)).trans hs3_27
  have hs4_9 : s4.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * (3 : Fin 4).val) := by
    rw [hreg4 .x9 (by decide), hregI .x9 (by decide), hs2_9]; rfl
  have hP4 : s4.getMem (DATA_BASE + BitVec.ofNat 64 (128 * (3 : Fin 4).val + 8 * 11)) = BitVec.ofNat 64 (htP 3) := by
    rw [hmem4 _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right
      simp only [ADDR_NARR, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; decide), hmemI, hPm]
  have hn0 : NarrNodeM s4 (htAuthBase 3) (T (topAuthIdx lf 0)) := by
    have := hnodes4 0 le_rfl (by decide); rwa [Nat.add_zero] at this
  -- fixups `[31..40]`
  obtain ⟨s5, hst5, hs5_pc, hreg5, hf0, hf7, hmem5⟩ :=
    ht_tfix_spec (htAuthBase 3) (by decide) 3 (T (topAuthIdx lf 0)) (T (topAuthIdx lf 7)) s4 hs4_pc hs4_27 hs4_9 hP4
      hn0 (hnodes4 7 (by decide) (by decide))
  refine ⟨144, 144, s5, le_rfl,
    ((hstI.trans hst4).trans hst5).of_eq (by simp only [tSymInit.res]) (by simp only [tSymInit.res]), ?_⟩
  have hab_v : htAuthBase (3 : Fin 4) = 170 := rfl
  have hwb_v : htWotsBase (3 : Fin 4) + htL (3 : Fin 4) ≤ 135 := by decide
  refine ⟨hs5_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg5 .x2 (by decide), hreg4 .x2 (by decide), hregI .x2 (by decide), hs2_sp]
  · intro ch
    have hch := ch.isLt
    have h2 := hwots rfl ch
    have h3 : NarrNodeC s3 (htWotsBase 3 + ch.val) (res.2 ch) := ⟨(hmemI _).trans h2.1, (hmemI _).trans h2.2.1, (hmemI _).trans h2.2.2⟩
    have h4 := narrNodeC_of_memEqOutside' h3 hmem4 (by omega) (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; right; rw [hab_v]; omega)
    exact narrNodeC_of_memEqOutside' h4 hmem5 (by omega) (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> (right; dsimp only; rw [hab_v]; omega))
  · intro j
    have hj := j.isLt
    have hH : htH (3 : Fin 4) = 8 := rfl
    unfold topAuthOfL
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, hj0, Nat.add_zero]; exact hf0
    · by_cases hj7 : j.val = 7
      · rw [if_neg hj0, if_pos hj7, hj7]; exact hf7
      · rw [if_neg hj0, if_neg hj7]
        exact narrNodeM_of_memEqOutside' (hnodes4 j.val (Nat.zero_le _) (by omega)) hmem5 (by rw [hab_v]; omega)
          (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> dsimp only <;> rw [hab_v] <;> omega)
  · intro r hr
    rw [hreg5 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg4 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregI r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase 3, ADDR_NARR.toNat + 32 * (htWotsBase 3 + htL 3)) (by simp)
    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase 3, ADDR_NARR.toNat + 32 * (htAuthBase 3 + htH 3)) (by simp)
    have hH := ha (0x1000, 0x1060) (by simp)
    have hW := ha (0x1600, 0x1780) (by simp)
    have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
    have hNA' : a.toNat < 8192 + 32 * 170 ∨ 8192 + 32 * (170 + 8) ≤ a.toNat := hNA
    rw [hmem5 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · show a.toNat < 8192 + 32 * 170 ∨ 8192 + 32 * 170 + 8 ≤ a.toNat; omega
          · show a.toNat < 8192 + 32 * (170 + 7) ∨ 8192 + 32 * (170 + 7) + 8 ≤ a.toNat; omega),
      hmem4 a (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          show a.toNat < 8192 + 32 * (170 + 0) ∨ 8192 + 32 * (170 + 8) ≤ a.toNat; omega),
      hmemI a,
      hmem2 a (fun rng hrng => by
          unfold wotsLeafSignMemRanges at hrng
          simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl
          · exact hNW
          · exact hH
          · exact hW
          · exact hS),
      hmem1 a]
  · rw [hc_eq]; simp only [ExecCost.add]; omega
  · rw [hc_eq]; simp only [ExecCost.add]; omega
  · rw [hc_eq]; simp only [ExecCost.add]; omega
  · rw [hc_eq]; simp only [ExecCost.add]; omega

private theorem ht_layer3_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4)
    (hl3 : l.val = 3) (claim : BitVec 256) (T : Nat → NodeM) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15))
    (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimInMem s claim)
    (hsk : SkSeedInMem s skSeed)
    (hro : RodataAt s) (htbl : TblInMem s T) :
    SimRun signImage s
      (htSignTopIdealL skSeed pos l claim T)
      (hsLayerMaxSteps l)
      (fun t out c =>
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x8 = BitVec.ofNat 64 l.val ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayerMaxSteps l ∧
        c.cycles ≤ hsLayerMaxCycles l ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges l) s t ∧
        match out.2.2 with
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
        | some ls =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l) := by
  set lf := htLeafIdx pos l with hlf_def
  set ta := htTreeAddr pos l with hta_def
  have hh_le10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hlf_pow : lf < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf_pow (Nat.pow_le_pow_right (by decide) hh_le10)
  have hlf_xor : lf ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) hlf1024 (by decide)
  have hta_lt : ta.toNat < 2 ^ 40 := htTreeAddr_toNat_lt pos hpos l
  have hwb_le : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  have hab_ge : 141 ≤ htAuthBase l := by fin_cases l <;> decide
  have hab_le : htAuthBase l + htH l ≤ 178 := by fin_cases l <;> decide
  have hhtBase : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    fin_cases l <;> decide
  have hhtBase' : 0xfffcb0#64 + (BitVec.ofNat 64 l.val <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [BitVec.add_comm]; exact hhtBase
  have hht96 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffd10#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12) := by
    fin_cases l <;> decide
  have hht88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht104 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 104#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 13) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht8 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 8#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hmem_h : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val)) = BitVec.ofNat 64 (htH l) := by
    simpa [htParamField] using hro.htParam l ⟨0, by decide⟩
  have hmem_sh : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12)) = BitVec.ofNat 64 (htShift l) := by
    simpa [htParamField] using hro.htParam l ⟨12, by decide⟩
  -- 1. `[15..34]` layer header + `[35]` JAL `wots_leaf_sign(l, lf ^^^ 1, ta, false)`
  have hstHdr := symRun_reloc hsSymLHdr hsIndepLHdr (hsSub 15 19 hsBlkLHdr rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase', hht96, BitVec.add_zero]
        fin_cases l <;> decide)
  set s1 := hsSymLHdr.res.st.toState s (hsSymLHdr.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 34) := by rw [hs1, SymState.toState_pc]; simp only [hsSymLHdr.res, E.eval]; decide
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x27, .x28, .x29] s s1 :=
    SymState.regsPreserved (by decide) s _
  have hmemHdr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilLHdr s _
  have hsh_s : (BitVec.ofNat 64 (htShift l)).toNat % 64 = htShift l := by fin_cases l <;> decide
  have hsh_h : (BitVec.ofNat 64 (htH l)).toNat % 64 = htH l := by fin_cases l <;> decide
  have hsh_sh : (BitVec.ofNat 64 (htShift l) + BitVec.ofNat 64 (htH l)).toNat % 64 = htShift l + htH l := by
    fin_cases l <;> decide
  have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase']
  have hs1_27 : s1.getReg .x27 = BitVec.ofNat 64 (htH l) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', BitVec.add_zero, hmem_h]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_s, hsh_h]
    exact htLeafIdx_rv64 pos hpos l
  have hs1_19 : s1.getReg .x19 = ta := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_sh]
    exact htTreeAddr_rv64 pos hpos l
  have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  -- 2869: `[35]` now calls `a0stub`, which passes `l < 3` on to `wots_leaf_sign`
  have hfjWL : fetch signImage s1 = some (.base (.JAL .x1 680#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_ht_sign 34 0x2a8000ef#32 rfl s1 hs1_pc]; rfl
  have hstJ := Steps.of_jal_ra hfjWL
  set s1j := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 680#21) with hs1j
  have hs1j_pc : s1j.pc = SG_PC_a0stub := by change s1.pc + _ = _; rw [hs1_pc]; decide
  have hs1j_10 : s1j.getReg .x10 = BitVec.ofNat 64 l.val := by
    rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [hsSymLHdr.res, RegFile.get, E.eval, h8]
  have hs1j_11 : s1j.getReg .x11 = BitVec.ofNat 64 (lf ^^^ 1) := by
    rw [hs1j, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      hsh_s, hsh_h, htLeafIdx_rv64 pos hpos l]
    rw [← hlf_def, hxor1]
  have hlf256 : lf < 256 := by
    have hH8 : htH l = 8 := by rw [show l = 3 from Fin.ext hl3]; rfl
    rw [hH8] at hlf_pow; exact hlf_pow
  have hlfx256 : lf ^^^ 1 < 256 := Nat.xor_lt_two_pow (n := 8) hlf256 (by decide)
  have htbl1j : TblInMem s1j T :=
    htbl.of_memEqOutside (ranges := []) (fun a _ => by rw [hs1j, jal_getMem, hmemHdr]) (fun _ h => by cases h)
  obtain ⟨s2t, hstA, hs2t_pc, hs2t_10, hs2t_11, hs2t_12, hregA, hmemA⟩ :=
    a0stub_tbl s1j hs1j_pc l hl3 hs1j_10 (lf ^^^ 1) hlfx256 hs1j_11 T htbl1j
  have hstJWL := hstJ
  have hs1a_r : ∀ r : Reg, r ≠ .x1 → r ≠ .x5 → s1j.getReg r = s1.getReg r := fun r h1 _ => by
    rw [hs1j, jal_getReg_ne _ _ _ h1]
  have hs1a_ra : s1j.getReg .x1 = s1.pc + 4#64 := by rw [hs1j, jal_getReg_x1]
  have hs1a_m : ∀ a, s1j.getMem a = s1.getMem a := fun a => by rw [hs1j, jal_getMem]
  have hwl : SimRun signImage s1j
      ((pure (T (256 + (lf ^^^ 1)), (fun _ => zeroNodeC)) : OracleComp HashSpec (NodeM × (Fin (htL l) → NodeC)))) 10
      (fun t res c => t.pc = s1j.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x10 = res.1.1 ∧ t.getReg .x11 = res.1.2.1.zeroExtend 64 ∧ t.getReg .x12 = quint64 res.1.2.2 ∧ True ∧
        RegsPreserved wotsLeafSignClob s1j t ∧ MemEqOutside (wotsLeafSignMemRanges l false) s1j t ∧
        c.steps ≤ 10 ∧ c.cycles ≤ 10 ∧ c.blocks = 0 ∧ c.calls = 0) :=
    (SimRun.of_steps_val _ hstA).conseq le_rfl (by
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hs2t_pc, by rw [hregA .x2 (by decide), hs1a_r _ (by decide) (by decide), hregHdr .x2 (by decide), hsp],
        hs2t_10, hs2t_11, hs2t_12, trivial,
        fun r hr => hregA r (fun hm => hr (reg_mem_of_subset rfl hm)), fun a _ => hmemA a, le_rfl, le_rfl, rfl, rfl⟩)
  have hid : htSignTopIdealL skSeed pos l claim T =
      (((pure (T (256 + (lf ^^^ 1)), (fun _ => zeroNodeC)) : OracleComp HashSpec (NodeM × (Fin (htL l) → NodeC))) >>= fun auth0Res =>
        htGrindIdeal l lf ta claim (carryTarget l auth0Res.1) (htCtrCap l) 0 0 >>= fun gr =>
        match gr.2 with
        | none => pure (gr.1, gr.1, none)
        | some (ctr, ans) =>
          wotsLeafSignIdeal skSeed l lf ta true (fun c => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c) >>= fun res =>
          pure (wotsLeafBlocks l + gr.1, gr.1,
            some ({ wots := res.2, auth := topAuthOfL l T lf, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l)))) := by
    rw [pure_bind]; rfl
  have hstep : SimRun signImage s
      (((pure (T (256 + (lf ^^^ 1)), (fun _ => zeroNodeC)) : OracleComp HashSpec (NodeM × (Fin (htL l) → NodeC))) >>= fun auth0Res =>
        htGrindIdeal l lf ta claim (carryTarget l auth0Res.1) (htCtrCap l) 0 0 >>= fun gr =>
        match gr.2 with
        | none => pure (gr.1, gr.1, none)
        | some (ctr, ans) =>
          wotsLeafSignIdeal skSeed l lf ta true (fun c => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 c) >>= fun res =>
          pure (wotsLeafBlocks l + gr.1, gr.1,
            some ({ wots := res.2, auth := topAuthOfL l T lf, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l))))
      ((hsSymLHdr.res.steps + 1 + 10) + (30 + 230 * htCtrCap l + (11 + htTreeSteps l)))
      (fun t out c =>
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x8 = BitVec.ofNat 64 l.val ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayerMaxSteps l ∧
        c.cycles ≤ hsLayerMaxCycles l ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges l) s t ∧
        match out.2.2 with
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) ∧ t.getReg .x10 = 1#64
        | some ls =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l) :=
    SimRun.bind_flat (SimRun.steps_then (hstHdr.trans hstJWL) hwl) (m₂ := 30 + 230 * htCtrCap l + (11 + htTreeSteps l)) (fun s2 auth0Res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_10, hs2_11, hs2_12, _, hregWL, hmemWL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      set auth0 := auth0Res.1 with hauth0_def
      have hs2_pc' : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 35) := by rw [hs2_pc, hs1a_ra, hs1_pc]; decide
      have hmem02 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s2 := fun a ha => by
        rw [hmemWL a (fun rng hrng => by unfold wotsLeafSignMemRanges at hrng; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrng; exact ha rng hrng),
          hs1a_m, hmemHdr]
      have hro2 : RodataAt s2 := hro.of_memEqOutside hmem02 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have hclaim2 : ClaimInMem s2 claim :=
        have hcl : ∀ off : Nat, off < 32 → s2.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
          hmem02 _ (fun rng hrng => by
            have hto : (ADDR_CLAIM + BitVec.ofNat 64 off).toNat = 0x1080 + off := by
              simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (simp only [WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
        ⟨(hcl 0 (by decide)).trans hclaim.1, (hcl 8 (by decide)).trans hclaim.2.1,
         (hcl 16 (by decide)).trans hclaim.2.2.1, (hcl 24 (by decide)).trans hclaim.2.2.2⟩
      -- 2. `[36..40]` store `auth0` into `ADDR_AUTH0`
      have hstA0 := symRun_reloc hsSymAuth0St hsIndepAuth0St (hsSub 35 4 hsBlkAuth0St rfl (by decide)) s2 hs2_pc'
        (by simp [Result.obligs, hsSymAuth0St.res, Oblig.all])
      set s3a := hsSymAuth0St.res.st.toState s2 (hsSymAuth0St.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs3a
      have hs3a_pc : s3a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hs3a, SymState.toState_pc]; simp only [hsSymAuth0St.res, E.eval]; decide
      have hregA0 : RegsPreserved [.x5] s2 s3a := SymState.regsPreserved (by decide) s2 _
      have hmemA0 : MemEqOutside [(ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3a := by
        rw [hs3a]; apply SymState.memEqOutside s2 _
        intro kv hkv a ha; have h0 := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
        simp only [hsSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp [ADDR_AUTH0] at h0)
      have hauth0_3a : Auth0InMem s3a auth0 := ⟨
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_10],
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_11],
        by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, hs2_12]⟩
      -- 3. `[41..65]` compute `target` + copy `ta, claim, 0, 0` into `HBUF[1..7]` + init grind regs
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := by rw [hregWL .x8 (by decide), hs1a_r _ (by decide) (by decide), hregHdr .x8 (by decide), h8]
      have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by rw [hregWL .x9 (by decide), hs1a_r _ (by decide) (by decide), hs1_9]
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := by rw [hregWL .x18 (by decide), hs1a_r _ (by decide) (by decide), hs1_18]
      have hs2_19 : s2.getReg .x19 = ta := by rw [hregWL .x19 (by decide), hs1a_r _ (by decide) (by decide), hs1_19]
      have hs2_27 : s2.getReg .x27 = BitVec.ofNat 64 (htH l) := by rw [hregWL .x27 (by decide), hs1a_r _ (by decide) (by decide), hs1_27]
      have hs3a_9 : s3a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregA0 .x9 (by decide)).trans hs2_9
      have hstTgt := symRun_reloc hsSymTgt hsIndepTgt (hsSub 39 8 hsBlkTgt rfl (by decide)) s3a hs3a_pc
        (by simp only [Result.obligs, hsSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3a_9, hht88]
            fin_cases l <;> decide)
      set s3b := hsSymTgt.res.st.toState s3a (hsSymTgt.res.pc.eval s3a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs3b
      have hs3b_pc : s3b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 47) := by rw [hs3b, SymState.toState_pc]; simp only [hsSymTgt.res, E.eval]; decide
      have hregTgt : RegsPreserved [.x5, .x6, .x7, .x22] s3a s3b := SymState.regsPreserved (by decide) s3a _
      have hmemTgt : MemEqOutside [(0x1008, 0x1010)] s3a s3b := by
        rw [hs3b]; apply SymState.memEqOutside s3a _
        intro kv hkv a ha; have h0 := ha (0x1008, 0x1010) (by simp)
        simp only [hsSymTgt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; simp at h0
      have hs3b_5 : s3b.getReg .x5 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3b_6 : s3b.getReg .x6 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
      have hs3b_22 : s3b.getReg .x22 = BitVec.ofNat 64 (carryTarget l auth0) := by
        rw [hs3b, SymState.toState_getReg]
        have hP_3a : s3a.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
          rw [hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; fin_cases l <;> decide)]
          simpa [htParamField] using hro2.htParam l ⟨11, by decide⟩
        have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
        simp only [hsSymTgt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3a_9, hht88, hP_3a, hsh_P,
          (hregA0 .x10 (by decide)).trans hs2_10]
        simpa [carryTarget] using carryTarget_rv64 l auth0.1
      have hstCp0 := symRun_reloc hsSymDigCp0 hsIndepDigCp0 (hsSub 47 2 hsBlkDigCp0 rfl (by decide)) s3b hs3b_pc
        (by simp [Result.obligs, hsSymDigCp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5, hs3b_6]; decide)
      set s3c := hsSymDigCp0.res.st.toState s3b (hsSymDigCp0.res.pc.eval s3b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs3c
      have hs3c_pc : s3c.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 49) := by rw [hs3c, SymState.toState_pc]; simp only [hsSymDigCp0.res, E.eval]; decide
      have hregCp0 : RegsPreserved [.x7] s3b s3c := SymState.regsPreserved (by decide) s3b _
      have hmemCp0 : MemEqOutside [(0x1010, 0x1018)] s3b s3c := by
        rw [hs3c]; apply SymState.memEqOutside s3b _
        intro kv hkv a ha; have h0 := ha (0x1010, 0x1018) (by simp)
        simp only [hsSymDigCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3b_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3c_5 : s3c.getReg .x5 = ADDR_HBUF := (hregCp0 .x5 (by decide)).trans hs3b_5
      have hs3c_6 : s3c.getReg .x6 = ADDR_HBUF := (hregCp0 .x6 (by decide)).trans hs3b_6
      have hstCp1 := symRun_reloc hsSymDigCp1 hsIndepDigCp1 (hsSub 49 2 hsBlkDigCp1 rfl (by decide)) s3c hs3c_pc
        (by simp [Result.obligs, hsSymDigCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3c_5, hs3c_6]; decide)
      set s3d := hsSymDigCp1.res.st.toState s3c (hsSymDigCp1.res.pc.eval s3c + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs3d
      have hs3d_pc : s3d.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 51) := by rw [hs3d, SymState.toState_pc]; simp only [hsSymDigCp1.res, E.eval]; decide
      have hregCp1 : RegsPreserved [.x7] s3c s3d := SymState.regsPreserved (by decide) s3c _
      have hmemCp1 : MemEqOutside [(0x1018, 0x1020)] s3c s3d := by
        rw [hs3d]; apply SymState.memEqOutside s3c _
        intro kv hkv a ha; have h0 := ha (0x1018, 0x1020) (by simp)
        simp only [hsSymDigCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3c_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3d_5 : s3d.getReg .x5 = ADDR_HBUF := (hregCp1 .x5 (by decide)).trans hs3c_5
      have hs3d_6 : s3d.getReg .x6 = ADDR_HBUF := (hregCp1 .x6 (by decide)).trans hs3c_6
      have hstCp2 := symRun_reloc hsSymDigCp2 hsIndepDigCp2 (hsSub 51 2 hsBlkDigCp2 rfl (by decide)) s3d hs3d_pc
        (by simp [Result.obligs, hsSymDigCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3d_5, hs3d_6]; decide)
      set s3e := hsSymDigCp2.res.st.toState s3d (hsSymDigCp2.res.pc.eval s3d + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hs3e
      have hs3e_pc : s3e.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 53) := by rw [hs3e, SymState.toState_pc]; simp only [hsSymDigCp2.res, E.eval]; decide
      have hregCp2 : RegsPreserved [.x7] s3d s3e := SymState.regsPreserved (by decide) s3d _
      have hmemCp2 : MemEqOutside [(0x1020, 0x1028)] s3d s3e := by
        rw [hs3e]; apply SymState.memEqOutside s3d _
        intro kv hkv a ha; have h0 := ha (0x1020, 0x1028) (by simp)
        simp only [hsSymDigCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        intro heq; simp only [Addr.eval, E.eval, hs3d_5] at heq; subst heq; simp [ADDR_HBUF] at h0
      have hs3e_5 : s3e.getReg .x5 = ADDR_HBUF := (hregCp2 .x5 (by decide)).trans hs3d_5
      have hs3e_6 : s3e.getReg .x6 = ADDR_HBUF := (hregCp2 .x6 (by decide)).trans hs3d_6
      have hstCp3 := symRun_reloc hsSymDigCp3 hsIndepDigCp3 (hsSub 53 9 hsBlkDigCp3 rfl (by decide)) s3e hs3e_pc
        (by simp [Result.obligs, hsSymDigCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3e_5, hs3e_6]; decide)
      set s3f := hsSymDigCp3.res.st.toState s3e (hsSymDigCp3.res.pc.eval s3e + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hs3f
      have hs3f_pc : s3f.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 62) := by rw [hs3f, SymState.toState_pc]; simp only [hsSymDigCp3.res, E.eval]; decide
      have hregCp3 : RegsPreserved [.x5, .x7, .x20, .x23] s3e s3f := SymState.regsPreserved (by decide) s3e _
      have hmemCp3 : MemEqOutside [(0x1028, 0x1040)] s3e s3f := by
        rw [hs3f]; apply SymState.memEqOutside s3e _
        intro kv hkv a ha; have h0 := ha (0x1028, 0x1040) (by simp)
        simp only [hsSymDigCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, hs3e_5] at heq; subst heq; simp [ADDR_HBUF] at h0)
      have hreg23f : RegsPreserved [.x5, .x6, .x7, .x20, .x22, .x23] s2 s3f := fun r hr => by
        rw [hregCp3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregCp1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregTgt r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmem23f : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3f := fun a ha => by
        have hH := ha (0x1000, 0x1060) (by simp)
        have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
        rw [hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemTgt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
          hmemA0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hA)]
      have hs3f_9 : s3f.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hreg23f .x9 (by decide)).trans hs2_9
      have hstGrI := symRun_reloc hsSymGrInit hsIndepGrInit (hsSub 62 1 hsBlkGrInit rfl (by decide)) s3f hs3f_pc
        (by simp only [Result.obligs, hsSymGrInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3f_9, hht104]
            fin_cases l <;> decide)
      set s3 := hsSymGrInit.res.st.toState s3f (hsSymGrInit.res.pc.eval s3f + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrInit.res, E.eval]; decide
      have hregGrI : RegsPreserved [.x21] s3f s3 := SymState.regsPreserved (by decide) s3f _
      have hmemGrI : ∀ a, s3.getMem a = s3f.getMem a := SymState.memEq_of_nil hsMemNilGrInit s3f _
      have hro3f : RodataAt s3f := hro2.of_memEqOutside hmem23f (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
      have hro3 : RodataAt s3 := hro3f.of_getMem_eq fun a _ => hmemGrI a
      have hhbuf3 : HBufWotsDigReady s3 ta claim := by
        have hw1 : s3b.getMem (ADDR_HBUF + 8#64) = ta := by
          rw [hs3b, SymState.toState_getMem]
          simp [hsSymTgt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, (hregA0 .x19 (by decide)).trans hs2_19]
        have hw2 : s3c.getMem (ADDR_HBUF + 16#64) = claim.extractLsb' 0 64 := by
          rw [hs3c, SymState.toState_getMem]
          simp only [hsSymDigCp0.res, memEval, Addr.eval, E.eval, hs3b_5, hs3b_6, BitVec.add_zero, ↓reduceIte]
          rw [hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.1
        have hw3 : s3d.getMem (ADDR_HBUF + 24#64) = claim.extractLsb' 64 64 := by
          rw [hs3d, SymState.toState_getMem]
          simp only [hsSymDigCp1.res, memEval, Addr.eval, E.eval, hs3c_5, hs3c_6, ↓reduceIte]
          rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.1
        have hw4 : s3e.getMem (ADDR_HBUF + 32#64) = claim.extractLsb' 128 64 := by
          rw [hs3e, SymState.toState_getMem]
          simp only [hsSymDigCp2.res, memEval, Addr.eval, E.eval, hs3d_5, hs3d_6, ↓reduceIte]
          rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
            hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.1
        have hw567 : s3f.getMem (ADDR_HBUF + 40#64) = claim.extractLsb' 192 64 ∧
            s3f.getMem (ADDR_HBUF + 48#64) = 0#64 ∧ s3f.getMem (ADDR_HBUF + 56#64) = 0#64 := by
          have hcl3e : s3e.getMem (ADDR_CLAIM + 24#64) = claim.extractLsb' 192 64 := by
            rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
              hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]; exact hclaim2.2.2.2
          refine ⟨?_, ?_, ?_⟩
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, hs3e_6, ADDR_HBUF, hcl3e]; exact hcl3e
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
          · rw [hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3e_5, ADDR_HBUF]
        refine ⟨?_, ?_, ?_, ?_, (hmemGrI _).trans hw567.1, (hmemGrI _).trans hw567.2.1, (hmemGrI _).trans hw567.2.2⟩
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw1]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw2]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
            hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw3]
        · rw [hmemGrI, hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hw4]
      have hstPrep23 := (((((hstA0.trans hstTgt).trans hstCp0).trans hstCp1).trans hstCp2).trans hstCp3).trans hstGrI
      have hreg23 : RegsPreserved [.x5, .x6, .x7, .x20, .x21, .x22, .x23] s2 s3 := fun r hr =>
        (hregGrI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg23f r (fun hm => hr (reg_mem_of_subset rfl hm)))
      have hmem23 : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3 := fun a ha =>
        (hmemGrI a).trans (hmem23f a ha)
      -- 4. WOTS digest grind (`[66..84]`)
      have hcap_pos : 0 < htCtrCap l := by fin_cases l <;> decide
      have htgt_lt64 : carryTarget l auth0 < 2 ^ 64 := lt_trans (carryTarget_lt l auth0) (by fin_cases l <;> decide)
      have hgr := ht_grind_spec l lf hlf1024 ta claim (carryTarget l auth0) htgt_lt64 (htCtrCap l) 0 0 (by omega) hcap_pos s3 hs3_pc
        ((hreg23 .x8 (by decide)).trans hs2_8)
        (by rw [hregGrI .x20 (by decide), hs3f, SymState.toState_getReg]; simp [hsSymDigCp3.res, RegFile.get, E.eval])
        (by rw [hs3, SymState.toState_getReg]; simp only [hsSymGrInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3f_9, hht104]
            simpa [htParamField] using hro3f.htParam l ⟨13, by decide⟩)
        (by rw [hregGrI .x22 (by decide), hregCp3 .x22 (by decide), hregCp2 .x22 (by decide), hregCp1 .x22 (by decide),
              hregCp0 .x22 (by decide), hs3b_22])
        (by rw [hregGrI .x23 (by decide), hs3f, SymState.toState_getReg]
            have h3e8 : s3e.getReg .x8 = BitVec.ofNat 64 l.val := by
              rw [hregCp2 .x8 (by decide), hregCp1 .x8 (by decide), hregCp0 .x8 (by decide),
                hregTgt .x8 (by decide), hregA0 .x8 (by decide), hs2_8]
            have h3e18 : s3e.getReg .x18 = BitVec.ofNat 64 lf := by
              rw [hregCp2 .x18 (by decide), hregCp1 .x18 (by decide), hregCp0 .x18 (by decide),
                hregTgt .x18 (by decide), hregA0 .x18 (by decide), hs2_18]
            simp only [hsSymDigCp3.res, RegFile.get, E.eval, BinOp.eval, h3e8, h3e18,
              show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl])
        hhbuf3 hro3
      refine (SimRun.bind_flat (SimRun.steps_then hstPrep23 hgr) (m₂ := 11 + htTreeSteps l) (fun s4 gr c2 hP2 _ => by
        obtain ⟨c2', ⟨hgr_pos, hgr_le, hblk2, hcal2, hst2, hcyc2, hreg34, hmem34, hgr_match⟩, _, hc2_eq⟩ := hP2
        have hreg04 : RegsPreserved hsLayerClob s s4 := fun r hr => by
          rw [hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hreg23 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hs1a_r r (fun h => hr (by subst h; decide)) (fun h => hr (by subst h; decide)),
            hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hmem04 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1780), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
            (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s4 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hW := ha (0x1500, 0x1780) (by simp)
          have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
          have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
          rw [hmem34 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl; exact hH; omega),
            hmem23 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hA]),
            hmem02 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl; exact hH; omega; exact hS)]
        cases hgr2 : gr.2 with
        | none =>
          rw [hgr2] at hgr_match
          refine (SimRun.of_steps_val (gr.1, gr.1, none) (Steps.refl s4)).conseq (Nat.zero_le _) ?_
          rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq, hc2_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
            hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 ⊢
          refine ⟨(hreg34 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hs2_sp),
            (hreg34 .x8 (by decide)).trans ((hreg23 .x8 (by decide)).trans hs2_8),
            by omega, by omega, by omega, by omega, hreg04,
            hmem04.mono (fun a ha rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl <;> exact ha _ (by unfold hsLayerMemRanges; simp)),
            hgr_match⟩
        | some pair =>
          rcases pair with ⟨ctr, ans⟩
          rw [hgr2] at hgr_match
          obtain ⟨hs4_pc, hs4_20, hctr_lt, hacc, hdig4⟩ := hgr_match
          -- 5. `[85..90]` store `ctr` to `ADDR_CTRS[l]` + `[91]` load `s5 = htN l`
          have hctr_addr : (BitVec.ofNat 64 l.val <<< 3) + 0x10c0#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) := by
            fin_cases l <;> decide
          have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 l.val := (hreg34 .x8 (by decide)).trans ((hreg23 .x8 (by decide)).trans hs2_8)
          have hstCtr := symRun_reloc hsSymCtrSt hsIndepCtrSt (hsSub 81 5 hsBlkCtrSt rfl (by decide)) s4 hs4_pc
            (by simp only [Result.obligs, hsSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero]
                fin_cases l <;> decide)
          set s5a := hsSymCtrSt.res.st.toState s4 (hsSymCtrSt.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 81)) - 0x1000#64)) with hs5a
          have hs5c_pc : s5a.pc = SG_PC_tstub := by rw [hs5a, SymState.toState_pc]; simp only [hsSymCtrSt.res, E.eval]; decide
          have hregCtr : RegsPreserved [.x5, .x6, .x20] s4 s5a := SymState.regsPreserved (by decide) s4 _
          have hmemCtr : MemEqOutside [(ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1))] s4 s5a := by
            rw [hs5a]; apply SymState.memEqOutside s4 _
            intro kv hkv a ha; have h0 := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by simp)
            simp only [hsSymCtrSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
            intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero] at heq
            have hto := congrArg BitVec.toNat heq; simp only [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega
          have hctr_mem5a : s5a.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
            rw [hs5a, SymState.toState_getMem]
            simp only [hsSymCtrSt.res, memEval, Addr.eval, E.eval, BinOp.eval, hs4_8, hs4_20,
              show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero, ↓reduceIte]
          have hs5c_9 : s5a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) :=
            (hregCtr .x9 (by decide)).trans ((hreg34 .x9 (by decide)).trans ((hreg23 .x9 (by decide)).trans hs2_9))
          have hro4 : RodataAt s4 := hro3.of_memEqOutside hmem34 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
          have hro5a : RodataAt s5a := hro4.of_memEqOutside hmemCtr (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)
          have hsk5a : SkSeedInMem s5a skSeed :=
            (hsk.of_memEqOutside hmem04 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl | rfl <;> decide)).of_memEqOutside
              hmemCtr (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; fin_cases l <;> decide)
          have htbl5a : TblInMem s5a T :=
            (htbl.of_memEqOutside hmem04 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl <;>
                (simp only [tblRange, ADDR_TBL, ADDR_AUTH0, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))).of_memEqOutside
              hmemCtr (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng; left
                simp only [tblRange, ADDR_TBL, ADDR_CTRS, BitVec.toNat_ofNat]; fin_cases l <;> simp <;> omega)
          have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := by
            unfold wotsAcceptAns wotsAcceptC at hacc; exact (Bool.and_eq_true _ _ |>.mp hacc).1
          have hdig5a : ∀ ch : Fin (htL l), s5a.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) =
              BitVec.ofNat 64 (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch) := fun ch => by
            have hL23 := htL_le_23 l; have := ch.isLt
            rw [hmemCtr _ (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; right
              simp only [ADDR_WOTS_DIG, ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hdig4 ch
          have htail := ht_top3_tail_spec skSeed l (Fin.ext hl3) lf hlf256 ta hta_lt
            (fun ch => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch)
            (fun ch => extractDigitC_le_max l _ _ hval ch) T s5a hs5c_pc
            ((hregCtr .x2 (by decide)).trans ((hreg34 .x2 (by decide)).trans ((hreg23 .x2 (by decide)).trans hs2_sp)))
            ((hregCtr .x8 (by decide)).trans hs4_8)
            hs5c_9
            ((hregCtr .x18 (by decide)).trans ((hreg34 .x18 (by decide)).trans ((hreg23 .x18 (by decide)).trans hs2_18)))
            ((hregCtr .x19 (by decide)).trans ((hreg34 .x19 (by decide)).trans ((hreg23 .x19 (by decide)).trans hs2_19)))
            hsk5a hro5a htbl5a hdig5a
          have h2N : 2 ≤ htN l := by fin_cases l <;> decide
          have hTS : wotsLeafSteps l + 300 ≤ htTreeSteps l := by
            unfold htTreeSteps; have := Nat.mul_le_mul h2N (le_refl (wotsLeafSteps l + 25)); omega
          have hWC : 300 ≤ wotsLeafCycles l := by unfold wotsLeafCycles; omega
          have hTC : 600 ≤ htTreeCycles l := by
            unfold htTreeCycles; have := Nat.mul_le_mul h2N (le_refl (wotsLeafCycles l + 25)); omega
          refine (SimRun.bind_pure (fun res : NodeM × (Fin (htL l) → NodeC) =>
              (wotsLeafBlocks l + gr.1, gr.1,
               some ({ wots := res.2, auth := topAuthOfL l T lf, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l)))
            (SimRun.steps_then hstCtr htail)).conseq
            (by simp only [hsSymCtrSt.res]; omega) ?_
          rintro t' out' c3 ⟨res, ⟨c3', ⟨ht_pc, ht_sp, ht_wots, ht_auth, hreg5t, hmem5t, hc3_st, hc3_cyc, hc3_blk, hc3_cal⟩, _, hc3_eq⟩, rfl⟩ _
          have hctr_bv : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt (htCtrCap_le_powBits l))]
          have hctr_mem_t : t'.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
            rw [hmem5t _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
                (simp only [ADDR_CTRS, ADDR_NARR, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; fin_cases l <;> simp <;> omega)),
              hctr_mem5a]
          rw [hc1_eq, hc2_eq, hc3_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
            hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, hsSymCtrSt.res,
            hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 hc3_st hc3_cyc ⊢
          refine ⟨ht_sp,
            (hreg5t .x8 (by decide)).trans ((hregCtr .x8 (by decide)).trans hs4_8),
            by omega, by omega, by omega, by omega,
            fun r hr => (hreg5t r hr).trans
                ((hregCtr r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg04 r hr)),
            fun a ha => by
              have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold hsLayerMemRanges; simp)
              have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)) (by unfold hsLayerMemRanges; simp)
              have hCT := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by unfold hsLayerMemRanges; simp)
              have hH := ha (0x1000, 0x1060) (by unfold hsLayerMemRanges; simp)
              have hW := ha (0x1500, 0x1780) (by unfold hsLayerMemRanges; simp)
              have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by unfold hsLayerMemRanges; simp)
              have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by unfold hsLayerMemRanges; simp)
              rw [hmem5t a (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl
                    · exact hNW
                    · exact hNA
                    · exact hH
                    · omega
                    · exact hS),
                hmemCtr a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hCT),
                hmem04 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; exact hA; exact hS])],
            ht_pc, ht_wots, ht_auth, by rw [hctr_bv]; exact hctr_mem_t, by rw [hctr_bv]; exact hctr_lt⟩)).conseq
        (by simp only [hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res, hsSymDigCp2.res,
              hsSymDigCp3.res, hsSymGrInit.res]; omega) (fun _ _ _ h _ => h))
  rw [hid]
  exact hstep.conseq (by simp only [hsSymLHdr.res, hsLayerMaxSteps]; omega) (fun _ _ _ h _ => h)

/-! ### Section 5: Top-Level `htSign_spec` (`SG_CODE_ht_sign`, all 4 layers) -/

def htSignClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def htSignMemRanges : List (Nat × Nat) :=
  [(ADDR_NARR.toNat + 32 * 49, ADDR_NARR.toNat + 32 * 135),
   (ADDR_NARR.toNat + 32 * 141, ADDR_NARR.toNat + 32 * 178),
   (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32),
   (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1500, 0x1780),
   (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
   (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * 10),
   (WL_SP_FRAME.toNat, DATA_BASE.toNat)]

abbrev HT_SIGN_MAX_STEPS : Nat := 8500000000
abbrev HT_SIGN_MAX_CYCLES : Nat := 28000000000

private theorem ht_layers_steps_le :
    hsLayerMaxSteps (0 : Fin 4) + hsLayerMaxSteps (1 : Fin 4) +
    hsLayerMaxSteps (2 : Fin 4) + hsLayerMaxSteps (3 : Fin 4) + 200 ≤ HT_SIGN_MAX_STEPS := by
  decide

private theorem ht_layers_cycles_le :
    hsLayerMaxCycles (0 : Fin 4) + hsLayerMaxCycles (1 : Fin 4) +
    hsLayerMaxCycles (2 : Fin 4) + hsLayerMaxCycles (3 : Fin 4) + 200 ≤ HT_SIGN_MAX_CYCLES := by
  decide

private theorem hsLayerMemRanges_sub (l : Fin 4) :
    ∀ a : Word, (∀ rng ∈ htSignMemRanges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
      ∀ rng ∈ hsLayerMemRanges l, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
  intro a ha rng hrng
  have hNW := ha (ADDR_NARR.toNat + 32 * 49, ADDR_NARR.toNat + 32 * 135) (by unfold htSignMemRanges; simp)
  have hNA := ha (ADDR_NARR.toNat + 32 * 141, ADDR_NARR.toNat + 32 * 178) (by unfold htSignMemRanges; simp)
  have hCT := ha (ADDR_CTRS.toNat, ADDR_CTRS.toNat + 32) (by unfold htSignMemRanges; simp)
  have hH := ha (0x1000, 0x1060) (by unfold htSignMemRanges; simp)
  have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by unfold htSignMemRanges; simp)
  have hW := ha (0x1500, 0x1780) (by unfold htSignMemRanges; simp)
  have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by unfold htSignMemRanges; simp)
  have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * 10) (by unfold htSignMemRanges; simp)
  have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
  unfold hsLayerMemRanges at hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ADDR_NARR, BitVec.toNat_ofNat] at hNW ⊢; fin_cases l <;> (simp only [htWotsBase, htL, htLLo, htLHi] at *; omega)
  · simp only [ADDR_NARR, BitVec.toNat_ofNat] at hNA ⊢; fin_cases l <;> (simp only [htAuthBase, htH] at *; omega)
  · simp only [ADDR_CTRS, BitVec.toNat_ofNat] at hCT ⊢; fin_cases l <;> omega
  · exact hH
  · exact hC
  · exact hW
  · exact hA
  · simp only [ADDR_MSTACK, BitVec.toNat_ofNat] at hM ⊢; fin_cases l <;> (simp only [htH] at *; omega)
  · simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega

private theorem hsLayerMemRanges_disj_prev (l l' : Fin 4) (hlt : l'.val < l.val) :
    (∀ ch : Fin (htL l'), ∀ rng ∈ hsLayerMemRanges l,
      rng.2 ≤ ADDR_NARR.toNat + 32 * (htWotsBase l' + ch.val) ∨
      ADDR_NARR.toNat + 32 * (htWotsBase l' + ch.val + 1) ≤ rng.1) ∧
    (∀ j : Fin (htH l'), ∀ rng ∈ hsLayerMemRanges l,
      rng.2 ≤ ADDR_NARR.toNat + 32 * (htAuthBase l' + j.val) ∨
      ADDR_NARR.toNat + 32 * (htAuthBase l' + j.val + 1) ≤ rng.1) ∧
    (∀ rng ∈ hsLayerMemRanges l,
      (ADDR_CTRS + BitVec.ofNat 64 (8 * l'.val)).toNat < rng.1 ∨
      rng.2 ≤ (ADDR_CTRS + BitVec.ofNat 64 (8 * l'.val)).toNat) := by
  refine ⟨fun ch rng hrng => ?_, fun j rng hrng => ?_, fun rng hrng => ?_⟩
  · have hch := ch.isLt
    unfold hsLayerMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat];
       fin_cases l <;> fin_cases l' <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH] at hlt hch ⊢ <;> omega)
  · have hj := j.isLt
    unfold hsLayerMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat];
       fin_cases l <;> fin_cases l' <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH] at hlt hj ⊢ <;> omega)
  · unfold hsLayerMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat];
       fin_cases l <;> fin_cases l' <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH] at hlt ⊢ <;> omega)

private theorem hsLayerMemRanges_disj_base (l : Fin 4) :
    ∀ rng ∈ hsLayerMemRanges l,
      16 ≤ rng.1 ∧ rng.2 ≤ HS_SP_FRAME.toNat ∧
      (ADDR_POS.toNat < rng.1 ∨ rng.2 ≤ ADDR_POS.toNat) := by
  intro rng hrng; unfold hsLayerMemRanges at hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, ADDR_POS, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat];
     fin_cases l <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH] <;> omega)

private theorem hs_narrC_pres {ranges : List (Nat × Nat)} {s t : MachineState} {idx : Nat} {v : NodeC}
    (h : NarrNodeC s idx v) (hm : MemEqOutside ranges s t) (hidx : idx < 256)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * idx ∨ ADDR_NARR.toNat + 32 * (idx + 1) ≤ rng.1) :
    NarrNodeC t idx v := by
  have hg : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) = s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hg 0 (by decide)).trans h.1, (hg 8 (by decide)).trans h.2.1, (hg 16 (by decide)).trans h.2.2⟩

private theorem hs_narrM_pres {ranges : List (Nat × Nat)} {s t : MachineState} {idx : Nat} {v : NodeM}
    (h : NarrNodeM s idx v) (hm : MemEqOutside ranges s t) (hidx : idx < 256)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_NARR.toNat + 32 * idx ∨ ADDR_NARR.toNat + 32 * (idx + 1) ≤ rng.1) :
    NarrNodeM t idx v := by
  have hg : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) = s.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_NARR + BitVec.ofNat 64 (32 * idx + off)).toNat = ADDR_NARR.toNat + 32 * idx + off := by
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hg 0 (by decide)).trans h.1, (hg 8 (by decide)).trans h.2.1, (hg 16 (by decide)).trans h.2.2⟩

/-- Full specification of `ht_sign` (`SG_CODE_ht_sign`, `0x2364#64`, 196 insns). -/
private theorem hsLayerMemRanges_disj_tbl (l : Fin 4) :
    ∀ rng ∈ hsLayerMemRanges l, rng.2 ≤ tblRange.1 ∨ tblRange.2 ≤ rng.1 := by
  intro rng hrng
  unfold hsLayerMemRanges at hrng
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (left; fin_cases l <;> decide) | (right; decide)

theorem htSign_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) (rBgs : BitVec 256)
    (T : Nat → NodeM) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimInMem s rBgs)
    (hsk : SkSeedInMem s skSeed)
    (hro : RodataAt s) (htbl : TblInMem s T) :
    SimRun signImage s
      (htSignIdealT skSeed pos rBgs T)
      HT_SIGN_MAX_STEPS
      (fun t out c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ HT_SIGN_MAX_STEPS ∧
        c.cycles ≤ HT_SIGN_MAX_CYCLES ∧
        RegsPreserved htSignClob s t ∧
        MemEqOutside htSignMemRanges s t ∧
        (∀ htFn, out.2.2 = some htFn →
          (∀ l ch, NarrNodeC t (htWotsBase l + ch.val) ((htFn l).wots ch)) ∧
          (∀ l j, NarrNodeM t (htAuthBase l + j.val) ((htFn l).auth j)) ∧
          (∀ l, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (htFn l).ctr.toNat) ∧
          (∀ l, (htFn l).ctr.toNat < htCtrCap l))) := by
  -- 1. Prologue `[0..14]` (`sp = DATA_BASE -> HS_SP_FRAME`, save `ra, s0..s11`, `s0 = 0`)
  have hstProl := symRun_reloc hsSymProl hsIndepProl (hsSub 0 15 hsBlkProl rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]; decide)
  set s0 := hsSymProl.res.st.toState s (hsSymProl.res.pc.eval s + (SG_HS_BASE - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15) := by rw [hs0, SymState.toState_pc]; simp only [hsSymProl.res, E.eval]; decide
  have hs0_sp : s0.getReg .x2 = HS_SP_FRAME := by rw [hs0, SymState.toState_getReg]; simp [hsSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, DATA_BASE, HS_SP_FRAME]
  have hs0_8 : s0.getReg .x8 = 0#64 := by rw [hs0, SymState.toState_getReg]; simp [hsSymProl.res, RegFile.get, E.eval]
  have hregProl : RegsPreserved [.x2, .x8] s s0 := SymState.regsPreserved (by decide) s _
  have hmemProl : MemEqOutside [(HS_SP_FRAME.toNat, DATA_BASE.toNat)] s s0 := by
    rw [hs0]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (HS_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [hsSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero] at heq; subst heq; simp [HS_SP_FRAME, DATA_BASE] at h0)
  have hsaved0 : ∀ (off : Nat) (reg : Reg),
      (off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨ (off = 24 ∧ reg = .x18) ∨
      (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨ (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨
      (off = 64 ∧ reg = .x23) ∨ (off = 72 ∧ reg = .x24) ∨ (off = 80 ∧ reg = .x25) ∨ (off = 88 ∧ reg = .x26) ∨
      (off = 96 ∧ reg = .x27) →
      s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := by
    intro off reg h; rw [hs0, SymState.toState_getMem]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hsSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, HS_SP_FRAME]
  -- Epilogue helper from `[181]` (`s_ep.getReg .x2 = HS_SP_FRAME`, `s_ep.getMem (HS_SP_FRAME + off) = s0.getMem ...`)
  have hepFrom : ∀ (u : MachineState),
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) →
      u.getReg .x2 = HS_SP_FRAME →
      (∀ off : Nat, off ≤ 96 → u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off)) →
      RegsPreserved (.x8 :: hsLayerClob) s0 u →
      ∃ t, Steps signImage u 15 15 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = u.getReg .x10 ∧
        RegsPreserved htSignClob s t ∧
        (∀ a, t.getMem a = u.getMem a) := fun u hupc husp husav hureg => by
    have hstEp := symRun_reloc hsSymEp hsIndepEp (hsSub 171 14 hsBlkEp rfl (by decide)) u hupc
      (by simp only [Result.obligs, hsSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, husp, BitVec.add_zero]; decide)
    set u1 := hsSymEp.res.st.toState u (hsSymEp.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 171)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 185) := by rw [hu1, SymState.toState_pc]; simp only [hsSymEp.res, E.eval]; decide
    have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u u1 :=
      SymState.regsPreserved (by decide) u _
    have hmemEp : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hsMemNilEp u _
    have hstR := Steps.of_ret codeAt_SG_ht_sign 185 rfl u1 hu1_pc
    set t := u1.setPC (u1.getReg .x1 &&& ~~~1#64) with ht
    have hgetSav : ∀ (off : Nat) (reg : Reg), off ≤ 96 →
        ((off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨ (off = 24 ∧ reg = .x18) ∨
         (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨ (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨
         (off = 64 ∧ reg = .x23) ∨ (off = 72 ∧ reg = .x24) ∨ (off = 80 ∧ reg = .x25) ∨ (off = 88 ∧ reg = .x26) ∨
         (off = 96 ∧ reg = .x27)) →
        u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := fun off reg hoff hc =>
      (husav off hoff).trans (hsaved0 off reg hc)
    have hu1_1 : u1.getReg .x1 = s.getReg .x1 := by
      rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp, BitVec.add_zero]
      have h0 := hgetSav 0 .x1 (by decide) (Or.inl ⟨rfl, rfl⟩); simpa using h0
    refine ⟨t, Steps.of_eq (hstEp.trans hstR) (by simp [hsSymEp.res]) (by simp [hsSymEp.res]),
      by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hu1_1],
      by rw [ht, MachineState.getReg_setPC, hu1, SymState.toState_getReg]; simp [hsSymEp.res, RegFile.get, E.eval, BinOp.eval, husp, HS_SP_FRAME, DATA_BASE],
      by rw [ht, MachineState.getReg_setPC, hregEp .x10 (by decide)],
      ?_, fun a => by rw [ht, MachineState.getMem_setPC, hmemEp]⟩
    intro reg hreg; rw [ht, MachineState.getReg_setPC]
    by_cases h1 : reg = .x1; · subst h1; exact hu1_1
    by_cases h2 : reg = .x2; · subst h2; rw [hu1, SymState.toState_getReg]; simp [hsSymEp.res, RegFile.get, E.eval, BinOp.eval, husp, HS_SP_FRAME, DATA_BASE, hsp]
    by_cases h8 : reg = .x8; · subst h8; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 8 .x8 (by decide) (by simp)
    by_cases h9 : reg = .x9; · subst h9; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 16 .x9 (by decide) (by simp)
    by_cases h18 : reg = .x18; · subst h18; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 24 .x18 (by decide) (by simp)
    by_cases h19 : reg = .x19; · subst h19; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 32 .x19 (by decide) (by simp)
    by_cases h20 : reg = .x20; · subst h20; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 40 .x20 (by decide) (by simp)
    by_cases h21 : reg = .x21; · subst h21; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 48 .x21 (by decide) (by simp)
    by_cases h22 : reg = .x22; · subst h22; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 56 .x22 (by decide) (by simp)
    by_cases h23 : reg = .x23; · subst h23; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 64 .x23 (by decide) (by simp)
    by_cases h24 : reg = .x24; · subst h24; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 72 .x24 (by decide) (by simp)
    by_cases h25 : reg = .x25; · subst h25; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 80 .x25 (by decide) (by simp)
    by_cases h26 : reg = .x26; · subst h26; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 88 .x26 (by decide) (by simp)
    by_cases h27 : reg = .x27; · subst h27; rw [hu1, SymState.toState_getReg]; simp only [hsSymEp.res, RegFile.get, E.eval, Addr.eval, husp]; exact hgetSav 96 .x27 (by decide) (by simp)
    have hnot : reg ∉ (.x1 :: .x2 :: .x8 :: hsLayerClob) := by
      intro hm; simp only [hsLayerClob, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl | exact h20 rfl | exact h21 rfl | exact h22 rfl | exact h23 rfl | exact h24 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl | exact hreg (by decide)
    rw [hregEp reg (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hureg reg (fun hm => hnot (reg_mem_of_subset rfl hm)),
      hregProl reg (fun hm => hnot (reg_mem_of_subset rfl hm))]
  -- Helper: `[177..179]` layer increment for `l < 3` -> `[15]` with `s0 = l + 1`
  have hnextLayer : ∀ (u : MachineState) (l : Fin 4), l.val < 3 →
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 167) → u.getReg .x8 = BitVec.ofNat 64 l.val →
      ∃ v, Steps signImage u 3 3 v ∧ v.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15) ∧
        v.getReg .x8 = BitVec.ofNat 64 (l.val + 1) ∧ RegsPreserved [.x5, .x8] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
    fun u l hlt hupc hu8 => by
      have hst := symRun_reloc hsSymLNext hsIndepLNext (hsSub 167 3 hsBlkLNext rfl (by decide)) u hupc
        (by simp [Result.obligs, hsSymLNext.res, Oblig.all])
      set v := hsSymLNext.res.st.toState u (hsSymLNext.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 167)) - 0x1000#64)) with hv
      refine ⟨v, Steps.of_eq hst (by simp [hsSymLNext.res]) (by simp [hsSymLNext.res]),
        by rw [hv, SymState.toState_pc]; simp only [hsSymLNext.res, E.eval, BinOp.eval, CmpOp.eval, hu8]; fin_cases l <;> (simp at hlt; try omega) <;> decide,
        by rw [hv, SymState.toState_getReg]; simp only [hsSymLNext.res, RegFile.get, E.eval, BinOp.eval, hu8]; rw [bv_ofNat_add],
        SymState.regsPreserved (by decide) u _, SymState.memEq_of_nil hsMemNilLNext u _⟩
  -- Saved-frame preservation helper across `hsLayerMemRanges l`
  have hsavPres : ∀ (u v : MachineState) (l : Fin 4), MemEqOutside (hsLayerMemRanges l) u v →
      ∀ off : Nat, off ≤ 96 → v.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) :=
    fun u v l hm off hoff => hm _ (fun rng hrng => by
      have h2 := (hsLayerMemRanges_disj_base l rng hrng).2.1
      right; simp only [HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat] at h2 ⊢; omega)
  have hpos0 : s0.getMem ADDR_POS = BitVec.ofNat 64 pos := by
    rw [hmemProl _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hpos_mem]
  have hclaim0 : ClaimInMem s0 rBgs :=
    have hc : ∀ off : Nat, off < 32 → s0.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
      hmemProl _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_CLAIM, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    ⟨(hc 0 (by decide)).trans hclaim.1, (hc 8 (by decide)).trans hclaim.2.1,
     (hc 16 (by decide)).trans hclaim.2.2.1, (hc 24 (by decide)).trans hclaim.2.2.2⟩
  have hsk0 : SkSeedInMem s0 skSeed := hsk.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hro0 : RodataAt s0 := hro.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have htbl0 : TblInMem s0 T := htbl.of_memEqOutside hmemProl (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; right; decide)
  have hL0 := ht_layer_spec skSeed pos hpos (0 : Fin 4) (by decide) rBgs s0 hs0_pc hs0_sp hs0_8 hpos0 hclaim0 hsk0 hro0
  have hsteps_lim := ht_layers_steps_le
  have hcycles_lim := ht_layers_cycles_le
  rw [htSignIdealT_eq]
  have hstep : SimRun signImage s
      (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs >>= fun o0 =>
      match o0.2.2 with
      | none => pure (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
      | some (ls0, r0) =>
        htSignLayerIdeal skSeed pos (1 : Fin 4) r0 >>= fun o1 =>
        match o1.2.2 with
        | none => pure (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some (ls1, r1) =>
          htSignLayerIdeal skSeed pos (2 : Fin 4) r1 >>= fun o2 =>
          match o2.2.2 with
          | none => pure (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
          | some (ls2, r2) =>
            htSignTopIdeal skSeed pos r2 T >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3)))
      ((hsSymProl.res.steps + hsLayerMaxSteps (0 : Fin 4)) +
        (3 + hsLayerMaxSteps (1 : Fin 4) + (3 + hsLayerMaxSteps (2 : Fin 4) + (3 + hsLayerMaxSteps (3 : Fin 4) + 25))))
      (fun t out c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ HT_SIGN_MAX_STEPS ∧
        c.cycles ≤ HT_SIGN_MAX_CYCLES ∧
        RegsPreserved htSignClob s t ∧
        MemEqOutside htSignMemRanges s t ∧
        (∀ htFn, out.2.2 = some htFn →
          (∀ l ch, NarrNodeC t (htWotsBase l + ch.val) ((htFn l).wots ch)) ∧
          (∀ l j, NarrNodeM t (htAuthBase l + j.val) ((htFn l).auth j)) ∧
          (∀ l, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (htFn l).ctr.toNat) ∧
          (∀ l, (htFn l).ctr.toNat < htCtrCap l))) :=
    SimRun.bind_flat (SimRun.steps_then hstProl hL0)
      (m₂ := 3 + hsLayerMaxSteps (1 : Fin 4) + (3 + hsLayerMaxSteps (2 : Fin 4) + (3 + hsLayerMaxSteps (3 : Fin 4) + 25)))
      (fun s1 o0 c0 hP0 _ => by
        obtain ⟨c0', ⟨hs1_sp, hs1_8, hc0_blk, hc0_cal, hc0_st, hc0_cyc, hreg01, hmem01, h0m⟩, _, hc0_eq⟩ := hP0
        have hreg01' : RegsPreserved (.x8 :: hsLayerClob) s0 s1 := fun r hr => hreg01 r (fun hm => hr (List.mem_cons_of_mem _ hm))
        have hsav1 : ∀ off ≤ 96, s1.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) :=
          hsavPres s0 s1 (0 : Fin 4) hmem01
        cases ho0 : o0.2.2 with
        | none =>
          rw [ho0] at h0m
          obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s1 h0m.1 hs1_sp hsav1 hreg01'
          refine (SimRun.of_steps_val (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
          rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
          rw [hc0_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc ⊢
          exact ⟨ht_pc, ht_sp, ht_10.trans h0m.2, by omega, by omega, by omega, by omega, hregE,
            fun a ha => (hmemE a).trans ((hmem01 a (hsLayerMemRanges_sub (0 : Fin 4) a ha)).trans
              (hmemProl a (fun rng hrng => by
                simp only [List.mem_singleton] at hrng; subst hrng
                have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
                simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega))),
            fun _ h => by cases h⟩
        | some p0 =>
          rcases p0 with ⟨ls0, r0⟩; rw [ho0] at h0m
          obtain ⟨hs1_pc, hs1_w0, hs1_a0, hs1_c0, hc0_lt, hs1_cl⟩ := h0m
          obtain ⟨s1n, hstN0, hs1n_pc, hs1n_8, hregN0, hmemN0⟩ := hnextLayer s1 (0 : Fin 4) (by decide) hs1_pc hs1_8
          have hpos1 : s1n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
            rw [hmemN0, hmem01 _ (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.2), hpos0]
          have hsk1 : SkSeedInMem s1n skSeed :=
            (hsk0.of_memEqOutside hmem01 (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).1)).of_memEqOutside
              (ranges := []) (fun a _ => hmemN0 a) (fun _ h => by cases h)
          have hro1 : RodataAt s1n :=
            (hro0.of_memEqOutside hmem01 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN0 a
          have htbl1 : TblInMem s1n T :=
            (htbl0.of_memEqOutside hmem01 (hsLayerMemRanges_disj_tbl (0 : Fin 4))).of_memEqOutside
              (ranges := []) (fun a _ => hmemN0 a) (fun _ h => by cases h)
          have hL1 := ht_layer_spec skSeed pos hpos (1 : Fin 4) (by decide) r0 s1n hs1n_pc ((hregN0 .x2 (by decide)).trans hs1_sp) hs1n_8
            hpos1 ⟨(hmemN0 _).trans hs1_cl.1, (hmemN0 _).trans hs1_cl.2.1, (hmemN0 _).trans hs1_cl.2.2.1, (hmemN0 _).trans hs1_cl.2.2.2⟩ hsk1 hro1
          exact SimRun.bind_flat (SimRun.steps_then hstN0 hL1)
            (m₂ := 3 + hsLayerMaxSteps (2 : Fin 4) + (3 + hsLayerMaxSteps (3 : Fin 4) + 25))
            (fun s2 o1 c1 hP1 _ => by
              obtain ⟨c1', ⟨hs2_sp, hs2_8, hc1_blk, hc1_cal, hc1_st, hc1_cyc, hreg12, hmem12, h1m⟩, _, hc1_eq⟩ := hP1
              have hreg02 : RegsPreserved (.x8 :: hsLayerClob) s0 s2 := fun r hr => by
                rw [hreg12 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                  hregN0 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg01' r hr]
              have hsav2 : ∀ off ≤ 96, s2.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                (hsavPres s1n s2 (1 : Fin 4) hmem12 off hoff).trans ((hmemN0 _).trans (hsav1 off hoff))
              have hmem02 : MemEqOutside htSignMemRanges s s2 := fun a ha =>
                (hmem12 a (hsLayerMemRanges_sub (1 : Fin 4) a ha)).trans ((hmemN0 a).trans
                  ((hmem01 a (hsLayerMemRanges_sub (0 : Fin 4) a ha)).trans
                    (hmemProl a (fun rng hrng => by
                      simp only [List.mem_singleton] at hrng; subst hrng
                      have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
                      simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega))))
              cases ho1 : o1.2.2 with
              | none =>
                rw [ho1] at h1m
                obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s2 h1m.1 hs2_sp hsav2 hreg02
                refine (SimRun.of_steps_val (o0.1 + o1.1, o0.2.1 + o1.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                rw [hc0_eq, hc1_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc ⊢
                exact ⟨ht_pc, ht_sp, ht_10.trans h1m.2, by omega, by omega, by omega, by omega, hregE,
                  fun a ha => (hmemE a).trans (hmem02 a ha), fun _ h => by cases h⟩
              | some p1 =>
                rcases p1 with ⟨ls1, r1⟩; rw [ho1] at h1m
                obtain ⟨hs2_pc, hs2_w1, hs2_a1, hs2_c1, hc1_lt, hs2_cl⟩ := h1m
                obtain ⟨s2n, hstN1, hs2n_pc, hs2n_8, hregN1, hmemN1⟩ := hnextLayer s2 (1 : Fin 4) (by decide) hs2_pc hs2_8
                have hpos2 : s2n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                  rw [hmemN1, hmem12 _ (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.2), hpos1]
                have hsk2 : SkSeedInMem s2n skSeed :=
                  (hsk1.of_memEqOutside hmem12 (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).1)).of_memEqOutside
                    (ranges := []) (fun a _ => hmemN1 a) (fun _ h => by cases h)
                have hro2 : RodataAt s2n :=
                  (hro1.of_memEqOutside hmem12 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN1 a
                have htbl2 : TblInMem s2n T :=
                  (htbl1.of_memEqOutside hmem12 (hsLayerMemRanges_disj_tbl (1 : Fin 4))).of_memEqOutside
                    (ranges := []) (fun a _ => hmemN1 a) (fun _ h => by cases h)
                have hL2 := ht_layer_spec skSeed pos hpos (2 : Fin 4) (by decide) r1 s2n hs2n_pc ((hregN1 .x2 (by decide)).trans hs2_sp) hs2n_8
                  hpos2 ⟨(hmemN1 _).trans hs2_cl.1, (hmemN1 _).trans hs2_cl.2.1, (hmemN1 _).trans hs2_cl.2.2.1, (hmemN1 _).trans hs2_cl.2.2.2⟩ hsk2 hro2
                exact SimRun.bind_flat (SimRun.steps_then hstN1 hL2)
                  (m₂ := 3 + hsLayerMaxSteps (3 : Fin 4) + 25)
                  (fun s3 o2 c2 hP2 _ => by
                    obtain ⟨c2', ⟨hs3_sp, hs3_8, hc2_blk, hc2_cal, hc2_st, hc2_cyc, hreg23, hmem23, h2m⟩, _, hc2_eq⟩ := hP2
                    have hreg03 : RegsPreserved (.x8 :: hsLayerClob) s0 s3 := fun r hr => by
                      rw [hreg23 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                        hregN1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg02 r hr]
                    have hsav3 : ∀ off ≤ 96, s3.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                      (hsavPres s2n s3 (2 : Fin 4) hmem23 off hoff).trans ((hmemN1 _).trans (hsav2 off hoff))
                    have hmem03 : MemEqOutside htSignMemRanges s s3 := fun a ha =>
                      (hmem23 a (hsLayerMemRanges_sub (2 : Fin 4) a ha)).trans ((hmemN1 a).trans (hmem02 a ha))
                    cases ho2 : o2.2.2 with
                    | none =>
                      rw [ho2] at h2m
                      obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s3 h2m.1 hs3_sp hsav3 hreg03
                      refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1, o0.2.1 + o1.2.1 + o2.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                      rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                      rw [hc0_eq, hc1_eq, hc2_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc ⊢
                      exact ⟨ht_pc, ht_sp, ht_10.trans h2m.2, by omega, by omega, by omega, by omega, hregE,
                        fun a ha => (hmemE a).trans (hmem03 a ha), fun _ h => by cases h⟩
                    | some p2 =>
                      rcases p2 with ⟨ls2, r2⟩; rw [ho2] at h2m
                      obtain ⟨hs3_pc, hs3_w2, hs3_a2, hs3_c2, hc2_lt, hs3_cl⟩ := h2m
                      obtain ⟨s3n, hstN2, hs3n_pc, hs3n_8, hregN2, hmemN2⟩ := hnextLayer s3 (2 : Fin 4) (by decide) hs3_pc hs3_8
                      have hpos3 : s3n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                        rw [hmemN2, hmem23 _ (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.2), hpos2]
                      have hsk3 : SkSeedInMem s3n skSeed :=
                        (hsk2.of_memEqOutside hmem23 (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).1)).of_memEqOutside
                          (ranges := []) (fun a _ => hmemN2 a) (fun _ h => by cases h)
                      have hro3 : RodataAt s3n :=
                        (hro2.of_memEqOutside hmem23 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN2 a
                      have htbl3 : TblInMem s3n T :=
                        (htbl2.of_memEqOutside hmem23 (hsLayerMemRanges_disj_tbl (2 : Fin 4))).of_memEqOutside
                          (ranges := []) (fun a _ => hmemN2 a) (fun _ h => by cases h)
                      have hL3 := ht_layer3_spec skSeed pos hpos (3 : Fin 4) rfl r2 T s3n hs3n_pc ((hregN2 .x2 (by decide)).trans hs3_sp) hs3n_8
                        hpos3 ⟨(hmemN2 _).trans hs3_cl.1, (hmemN2 _).trans hs3_cl.2.1, (hmemN2 _).trans hs3_cl.2.2.1, (hmemN2 _).trans hs3_cl.2.2.2⟩ hsk3 hro3 htbl3
                      exact SimRun.bind_flat (SimRun.steps_then hstN2 hL3) (m₂ := 25)
                        (fun s4 o3 c3 hP3 _ => by
                          obtain ⟨c3', ⟨hs4_sp, hs4_8, hc3_blk, hc3_cal, hc3_st, hc3_cyc, hreg34, hmem34, h3m⟩, _, hc3_eq⟩ := hP3
                          have hreg04 : RegsPreserved (.x8 :: hsLayerClob) s0 s4 := fun r hr => by
                            rw [hreg34 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                              hregN2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r hr]
                          have hsav4 : ∀ off ≤ 96, s4.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                            (hsavPres s3n s4 (3 : Fin 4) hmem34 off hoff).trans ((hmemN2 _).trans (hsav3 off hoff))
                          have hmem04 : MemEqOutside htSignMemRanges s s4 := fun a ha =>
                            (hmem34 a (hsLayerMemRanges_sub (3 : Fin 4) a ha)).trans ((hmemN2 a).trans (hmem03 a ha))
                          cases ho3 : o3.2.2 with
                          | none =>
                            rw [ho3] at h3m
                            obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s4 h3m.1 hs4_sp hsav4 hreg04
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc ⊢
                            exact ⟨ht_pc, ht_sp, ht_10.trans h3m.2, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmemE a).trans (hmem04 a ha), fun _ h => by cases h⟩
                          | some ls3 =>
                            rw [ho3] at h3m
                            obtain ⟨hs4_pc, hs4_w3, hs4_a3, hs4_c3, hc3_lt⟩ := h3m
                            -- `[177..179]` exit loop (`s0 = 3 -> 4`, `bltu 4 4` false) + `[180]` `a0 = 0` + epilogue `[181..195]`
                            have hstL3 := symRun_reloc hsSymLNext hsIndepLNext (hsSub 167 3 hsBlkLNext rfl (by decide)) s4 hs4_pc
                              (by simp [Result.obligs, hsSymLNext.res, Oblig.all])
                            set s4a := hsSymLNext.res.st.toState s4 (hsSymLNext.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 167)) - 0x1000#64)) with hs4a
                            have hs4a_pc : s4a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 170) := by
                              rw [hs4a, SymState.toState_pc]; simp only [hsSymLNext.res, E.eval, BinOp.eval, CmpOp.eval, hs4_8]; decide
                            have hregL3 : RegsPreserved [.x5, .x8] s4 s4a := SymState.regsPreserved (by decide) s4 _
                            have hmemL3 : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilLNext s4 _
                            have hstOk := symRun_reloc hsSymOk hsIndepOk (hsSub 170 1 hsBlkOk rfl (by decide)) s4a hs4a_pc
                              (by simp [Result.obligs, hsSymOk.res, Oblig.all])
                            set s4b := hsSymOk.res.st.toState s4a (hsSymOk.res.pc.eval s4a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with hs4b
                            have hs4b_pc : s4b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) := by rw [hs4b, SymState.toState_pc]; simp only [hsSymOk.res, E.eval]; decide
                            have hs4b_10 : s4b.getReg .x10 = 0#64 := by rw [hs4b, SymState.toState_getReg]; simp [hsSymOk.res, RegFile.get, E.eval]
                            have hregOk : RegsPreserved [.x10] s4a s4b := SymState.regsPreserved (by decide) s4a _
                            have hmemOk : ∀ a, s4b.getMem a = s4a.getMem a := SymState.memEq_of_nil hsMemNilOk s4a _
                            have hreg04b : RegsPreserved (.x8 :: hsLayerClob) s0 s4b := fun r hr => by
                              rw [hregOk r (fun hm => hr (reg_mem_of_subset rfl hm)),
                                hregL3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg04 r hr]
                            obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s4b hs4b_pc
                              ((hregOk .x2 (by decide)).trans ((hregL3 .x2 (by decide)).trans hs4_sp))
                              (fun off hoff => (hmemOk _).trans ((hmemL3 _).trans (hsav4 off hoff))) hreg04b
                            have hmem4t : ∀ a, t.getMem a = s4.getMem a := fun a => (hmemE a).trans ((hmemOk a).trans (hmemL3 a))
                            have hmem3t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩) s3 t := fun a ha =>
                              (hmem4t a).trans ((hmem34 a ha).trans (hmemN2 a))
                            have hmem2t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩) s2 t := fun a ha =>
                              (hmem3t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem23 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN1 a))
                            have hmem1t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩ ++ hsLayerMemRanges ⟨1, by decide⟩) s1 t := fun a ha =>
                              (hmem2t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem12 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN0 a))
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))
                              ((hstL3.trans hstOk).trans hstE)).conseq (by simp only [hsSymLNext.res, hsSymOk.res]; omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]
                            simp only [ExecCost.add, hsSymProl.res, hsSymLNext.res, hsSymOk.res, Option.isSome_some, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc ⊢
                            refine ⟨ht_pc, ht_sp, ht_10.trans hs4b_10, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmem4t a).trans (hmem04 a ha), fun htFn' hEq => ?_⟩
                            injection hEq with hEq; subst hEq
                            refine ⟨fun l ch => ?_, fun l j => ?_, fun l => ?_, fun l => ?_⟩
                            · fin_cases l
                              · exact hs_narrC_pres (hs1_w0 ch) hmem1t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).1 ch rng h1)
                              · exact hs_narrC_pres (hs2_w1 ch) hmem2t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).1 ch rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).1 ch rng h2)
                              · exact hs_narrC_pres (hs3_w2 ch) hmem3t (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega)
                                  ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).1 ch)
                              · exact ⟨(hmem4t _).trans (hs4_w3 ch).1, (hmem4t _).trans (hs4_w3 ch).2.1, (hmem4t _).trans (hs4_w3 ch).2.2⟩
                            · fin_cases l
                              · exact hs_narrM_pres (hs1_a0 j) hmem1t (by have := j.isLt; simp [htAuthBase, htH] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2.1 j rng h1)
                              · exact hs_narrM_pres (hs2_a1 j) hmem2t (by have := j.isLt; simp [htAuthBase, htH] at *; omega) (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).2.1 j rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).2.1 j rng h2)
                              · exact hs_narrM_pres (hs3_a2 j) hmem3t (by have := j.isLt; simp [htAuthBase, htH] at *; omega)
                                  ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).2.1 j)
                              · exact ⟨(hmem4t _).trans (hs4_a3 j).1, (hmem4t _).trans (hs4_a3 j).2.1, (hmem4t _).trans (hs4_a3 j).2.2⟩
                            · fin_cases l
                              · rw [hmem1t _ (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h32 | h1
                                  · rcases List.mem_append.mp h32 with h3 | h2
                                    · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h3
                                    · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2.2 rng h1)]; exact hs1_c0
                              · rw [hmem2t _ (fun rng hrng => by
                                  rcases List.mem_append.mp hrng with h3 | h2
                                  · exact (hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨1, by decide⟩ (by decide)).2.2 rng h3
                                  · exact (hsLayerMemRanges_disj_prev ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)).2.2 rng h2)]; exact hs2_c1
                              · rw [hmem3t _ ((hsLayerMemRanges_disj_prev ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide)).2.2)]; exact hs3_c2
                              · rw [hmem4t]; exact hs4_c3
                            · fin_cases l
                              · exact hc0_lt
                              · exact hc1_lt
                              · exact hc2_lt
                              · exact hc3_lt))))
  exact hstep.conseq (by simp only [hsSymProl.res]; omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
