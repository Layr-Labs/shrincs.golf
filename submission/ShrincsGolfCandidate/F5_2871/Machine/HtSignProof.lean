import ShrincsGolfCandidate.F5_2871.Machine.HtTreeSignProof

/-!
# F5_2871 RV64IM `ht_sign` Full Refinement Proof (`HtSignProof.lean`)

Composes `wotsLeafSign_spec`, `wotsEvalDigest_spec`, and `ht_tree_spec` across all 4 hypertree
layers `l = 0..3` on `SG_CODE_ht_sign` (`0x2664#64`, 244 insns), exporting:
- `htSignIdeal`: monadic oracle ideal returning `(totalBlocks, grindCalls, Option ((l : Fin 4) → HtLayerSig l))`
- `evalWithAnswerFn_htSignIdeal`: exact semantic equivalence with the 4 `signHtLayerF` calls,
  exact compression upper bound `≤ HT_DET_BLOCKS + w0 + w1 + w2 + w3` (`HT_DET_BLOCKS = 2,394,923`),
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

abbrev HT_DET_BLOCKS : Nat := 2394923

def htLayerDetBlocks (l : Fin 4) : Nat := wotsLeafBlocks l + htTreeBlocks l

theorem htLayerDetBlocks_sum :
    htLayerDetBlocks (0 : Fin 4) + htLayerDetBlocks (1 : Fin 4) +
    htLayerDetBlocks (2 : Fin 4) + wotsLeafBlocks (3 : Fin 4) = HT_DET_BLOCKS := by decide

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

/-- Cached layer-3 signing ideal: reads `auth0` and all 8 `auth` siblings from `l3Tbl`,
    grinding WOTS digest and running only a single WOTS leaf sign (`wotsLeafBlocks 3 = 1326`). -/
def htSignLayer3Ideal (skSeed : Node) (pos : Nat) (claim : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) :
    OracleComp HashSpec (Nat × Nat × Option (HtLayerSig (3 : Fin 4))) :=
  let l3 : Fin 4 := ⟨3, by decide⟩
  let lf := htLeafIdx pos l3
  let auth0 := l3Tbl 0 (lf ^^^ 1)
  let target := carryTarget l3 auth0
  htGrindIdeal l3 lf 0#64 claim target (htCtrCap l3) 0 0 >>= fun gr =>
  match gr.2 with
  | none => pure (gr.1, gr.1, none)
  | some (ctr, ans) =>
    let w := merkleWords ans
    let dig : Fin (htL l3) → Nat := fun c => extractDigitC l3 w.1 w.2 c
    wotsLeafSignIdeal skSeed l3 lf 0#64 true dig >>= fun wRes =>
    let auth : Fin (htH l3) → NodeM := fun k =>
      let raw := l3Tbl k.val ((lf / 2 ^ k.val) ^^^ 1)
      if k.val = 0 then carryClear l3 raw
      else if k.val = 7 then hmsgCarryClear raw
      else raw
    pure (wotsLeafBlocks l3 + gr.1, gr.1,
      some ({ wots := wRes.2, auth := auth, ctr := BitVec.ofNat (htCtrBits l3) ctr } : HtLayerSig l3))

def mkHtFn (ls0 : HtLayerSig (0 : Fin 4)) (ls1 : HtLayerSig (1 : Fin 4))
    (ls2 : HtLayerSig (2 : Fin 4)) (ls3 : HtLayerSig (3 : Fin 4)) :
    (l : Fin 4) → HtLayerSig l
  | ⟨0, _⟩ => ls0
  | ⟨1, _⟩ => ls1
  | ⟨2, _⟩ => ls2
  | ⟨3, _⟩ => ls3

def htSignIdeal (skSeed : Node) (pos : Nat) (rBgs : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) :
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
        htSignLayer3Ideal skSeed pos r2 l3Tbl >>= fun o3 =>
        match o3.2.2 with
        | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
        | some ls3 =>
          pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3))

attribute [irreducible] htSignIdeal

theorem htSignIdeal_eq (skSeed : Node) (pos : Nat) (rBgs : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) :
    htSignIdeal skSeed pos rBgs l3Tbl =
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
            htSignLayer3Ideal skSeed pos r2 l3Tbl >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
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
  | zero => intro ctr acc; simp [htGrindIdeal, findCtrSteps, findCtrAux]
  | succ m ih =>
    intro ctr acc; dsimp only [htGrindIdeal, findCtrSteps, findCtrAux]
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery]
    by_cases hp : wotsAcceptAns l (h (reqWotsDigest l.val lf ctr ta claim)) target = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (ctr + 1) (acc + 1); dsimp only at hrec
      rw [hrec]; apply Prod.ext <;> [omega; rfl]

private theorem htGrindIdeal_bounded (l : Fin 4) (lf : Nat) (ta : Word) (claim : BitVec 256)
    (target : Nat) :
    ∀ (rem ctr acc : Nat), AllQueriesBounded (htGrindIdeal l lf ta claim target rem ctr acc) := by
  intro rem; induction rem with
  | zero => intro ctr acc; exact trivial
  | succ m ih =>
    intro ctr acc; unfold htGrindIdeal
    refine allQueriesBounded_bind ?_ fun ans => ?_
    · exact ⟨by simp [reqWotsDigest, qBlock1, Query.blocks], fun _ => trivial⟩
    · split <;> [exact trivial; exact ih (ctr + 1) (acc + 1)]

private theorem htTargetF_eq_wotsLeaf (h : Hash) (skSeed : Node) (pos : Nat) (l : Fin 4) :
    carryTarget l (wotsLeafF h skSeed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1)) =
      htTargetF h skSeed pos l := by
  unfold htTargetF xmssAuthF authZero xmssNodeMF; simp

private theorem evalWithAnswerFn_htSignLayerIdeal (h : Hash) (skSeed : Node) (pos : Nat)
    (l : Fin 4) (hl3 : l.val < 3) (claim : BitVec 256) :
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
    have hne3 : l.val ≠ 3 := by omega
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
      simp [hne3]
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
      simp only [HtLayerSig.mk.injEq, and_true]; exact ⟨hw', ha'⟩
    · exact hr

private theorem evalWithAnswerFn_htSignLayer3Ideal (h : Hash) (skSeed : Node) (pos : Nat)
    (hpos : pos < BGS_POS) (claim : BitVec 256) (l3Tbl : Nat → Nat → NodeM)
    (hl3Tbl : ∀ lvl : Nat, lvl ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ lvl →
      l3Tbl lvl idx = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 lvl idx) :
    let l3 : Fin 4 := ⟨3, by decide⟩
    let lf := htLeafIdx pos l3
    let ta := htTreeAddr pos l3
    let target := htTargetF h skSeed pos l3
    let grSteps := findCtrSteps (fun c => wotsAcceptAns l3 (h (reqWotsDigest 3 lf c ta claim)) target) (htGm l3 + 1) 0
    let out := evalWithAnswerFn h (htSignLayer3Ideal skSeed pos claim l3Tbl)
    out.2.1 = grSteps ∧
    out.2.2 = (signHtLayerF h skSeed pos l3 claim).map Prod.fst ∧
    out.1 = (if (signHtLayerF h skSeed pos l3 claim).isSome then wotsLeafBlocks l3 else 0) + grSteps := by
  dsimp only
  have hta0 : htTreeAddr pos ⟨3, by decide⟩ = 0#64 := htTreeAddr_top_zero pos hpos
  have hlf_lt : htLeafIdx pos ⟨3, by decide⟩ < 256 := Nat.mod_lt _ (by decide)
  have hlf_xor : htLeafIdx pos ⟨3, by decide⟩ ^^^ 1 < 256 :=
    Nat.xor_lt_two_pow (n := 8) hlf_lt (by decide)
  have hauth0 : l3Tbl 0 (htLeafIdx pos ⟨3, by decide⟩ ^^^ 1) =
      wotsLeafF h skSeed ⟨3, by decide⟩ 0#64 (htLeafIdx pos ⟨3, by decide⟩ ^^^ 1) := by
    rw [hl3Tbl 0 (by decide) _ (by simpa using hlf_xor)]; rfl
  have htgt : carryTarget ⟨3, by decide⟩ (l3Tbl 0 (htLeafIdx pos ⟨3, by decide⟩ ^^^ 1)) =
      htTargetF h skSeed pos ⟨3, by decide⟩ := by
    rw [hauth0, ← hta0, htTargetF_eq_wotsLeaf]
  unfold htSignLayer3Ideal
  simp only [evalWithAnswerFn_bind]
  rw [htgt, htCtrCap_eq_gm_succ ⟨3, by decide⟩, evalWithAnswerFn_htGrindIdeal, ← hta0]
  simp only [Nat.zero_add]
  have hfc_def : findWotsCtrF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) (htTreeAddr pos ⟨3, by decide⟩)
      claim (htTargetF h skSeed pos ⟨3, by decide⟩) =
      findCtrAux (fun c => wotsAcceptAns ⟨3, by decide⟩
        (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) claim))
        (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0 := rfl
  cases hfc : findCtrAux (fun c => wotsAcceptAns ⟨3, by decide⟩
      (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) c (htTreeAddr pos ⟨3, by decide⟩) claim))
      (htTargetF h skSeed pos ⟨3, by decide⟩)) (htGm ⟨3, by decide⟩ + 1) 0 with
  | none =>
    have hsnone : signHtLayerF h skSeed pos ⟨3, by decide⟩ claim = none := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
    rw [hsnone]
    simp only [Option.map_none, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, and_self]
  | some ctr =>
    have hssome : signHtLayerF h skSeed pos ⟨3, by decide⟩ claim = some ({
        wots := fun c =>
          let w := merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))
          wotsChainF h ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) 0
            (loNodeC (h (reqPrfWots 3 (htLeafIdx pos ⟨3, by decide⟩) c.val (htTreeAddr pos ⟨3, by decide⟩) skSeed)))
            (extractDigitC ⟨3, by decide⟩ w.1 w.2 c)
        auth := fun k =>
          if k.val = 0 then carryClear ⟨3, by decide⟩ (xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) k)
          else if k.val = 7 then hmsgCarryClear (xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) k)
          else xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) k
        ctr := BitVec.ofNat (htCtrBits ⟨3, by decide⟩) ctr
      }, xmssRoot256F h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩)) := by
      unfold signHtLayerF; dsimp only [Bind.bind, Option.bind, Pure.pure]; rw [hfc_def, hfc]
      simp
    rw [hssome]
    simp only [Option.map_some, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte]
    have hspec := findCtrAux_spec _ (htGm ⟨3, by decide⟩ + 1) 0 ctr hfc
    have hacc : wotsAcceptAns ⟨3, by decide⟩
        (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))
        (htTargetF h skSeed pos ⟨3, by decide⟩) = true := hspec.2.2.1
    have hval : wotsValidC ⟨3, by decide⟩
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))).1
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))).2 = true := by
      unfold wotsAcceptAns wotsAcceptC at hacc
      exact (Bool.and_eq_true _ _ |>.mp hacc).1
    have hwl := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed ⟨3, by decide⟩ (htLeafIdx pos ⟨3, by decide⟩)
      (htTreeAddr pos ⟨3, by decide⟩) true (fun c => extractDigitC ⟨3, by decide⟩
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))).1
        (merkleWords (h (reqWotsDigest 3 (htLeafIdx pos ⟨3, by decide⟩) ctr (htTreeAddr pos ⟨3, by decide⟩) claim))).2 c)
      (fun _ c => extractDigitC_le_max ⟨3, by decide⟩ _ _ hval c)).2 rfl
    refine ⟨trivial, ?_, trivial⟩
    congr 1
    simp only [HtLayerSig.mk.injEq, and_true]
    refine ⟨funext fun c => ?_, funext fun k => ?_⟩
    · exact hwl c
    · have hk7 : k.val ≤ 7 := by have := k.isLt; simp [htH] at this; omega
      have hidx_lt : (htLeafIdx pos ⟨3, by decide⟩ / 2 ^ k.val) ^^^ 1 < 256 / 2 ^ k.val := by
        have hdiv : 256 / 2 ^ k.val = 2 ^ (8 - k.val) := by
          have := k.isLt; simp [htH] at this; interval_cases k.val <;> decide
        rw [hdiv]
        have hq : htLeafIdx pos ⟨3, by decide⟩ / 2 ^ k.val < 2 ^ (8 - k.val) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          exact hlf_lt
        have hpow1 : 1 < 2 ^ (8 - k.val) :=
          lt_of_lt_of_le (show 1 < 2 ^ 1 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.xor_lt_two_pow hq hpow1
      have heq : l3Tbl k.val ((htLeafIdx pos ⟨3, by decide⟩ / 2 ^ k.val) ^^^ 1) =
          xmssAuthF h skSeed ⟨3, by decide⟩ (htTreeAddr pos ⟨3, by decide⟩) (htLeafIdx pos ⟨3, by decide⟩) k := by
        rw [hl3Tbl k.val hk7 _ hidx_lt, hta0]; rfl
      rw [heq]

private theorem htSignLayerIdeal_bounded (skSeed : Node) (pos : Nat) (l : Fin 4) (claim : BitVec 256) :
    AllQueriesBounded (htSignLayerIdeal skSeed pos l claim) := by
  unfold htSignLayerIdeal
  refine allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun auth0Res => ?_
  refine allQueriesBounded_bind (htGrindIdeal_bounded ..) fun gr => ?_
  cases gr.2 with
  | none => exact trivial
  | some p => exact allQueriesBounded_bind (htTreeIdeal_bounded ..) fun _ => trivial

private theorem htSignLayer3Ideal_bounded (skSeed : Node) (pos : Nat) (claim : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) :
    AllQueriesBounded (htSignLayer3Ideal skSeed pos claim l3Tbl) := by
  unfold htSignLayer3Ideal
  refine allQueriesBounded_bind (htGrindIdeal_bounded ..) fun gr => ?_
  cases gr.2 with
  | none => exact trivial
  | some p => exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => trivial

theorem htSignIdeal_bounded (skSeed : Node) (pos : Nat) (rBgs : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) :
    AllQueriesBounded (htSignIdeal skSeed pos rBgs l3Tbl) := by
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
        refine allQueriesBounded_bind (htSignLayer3Ideal_bounded ..) fun o3 => ?_
        cases o3.2.2 <;> exact trivial

/-- Exact semantics, compression upper bound, and billed grind-call count of `htSignIdeal`. -/
theorem evalWithAnswerFn_htSignIdeal (h : Hash) (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS)
    (rBgs : BitVec 256) (l3Tbl : Nat → Nat → NodeM)
    (hl3Tbl : ∀ lvl : Nat, lvl ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ lvl →
      l3Tbl lvl idx = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 lvl idx) :
    let out := evalWithAnswerFn h (htSignIdeal skSeed pos rBgs l3Tbl)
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
  change (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs l3Tbl)).2.2 =
      (do
        let (ls0, r0') ← signHtLayerF h skSeed pos (0 : Fin 4) rBgs
        let (ls1, r1') ← signHtLayerF h skSeed pos (1 : Fin 4) r0'
        let (ls2, r2') ← signHtLayerF h skSeed pos (2 : Fin 4) r1'
        let (ls3, _r3') ← signHtLayerF h skSeed pos (3 : Fin 4) r2'
        pure (mkHtFn ls0 ls1 ls2 ls3)) ∧
    (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs l3Tbl)).1 ≤ HT_DET_BLOCKS +
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4) (h (reqWotsDigest 2 (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))) (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
      findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest 3 (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))))) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 ∧
    (evalWithAnswerFn h (htSignIdeal skSeed pos rBgs l3Tbl)).2.1 =
      (match findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) with
       | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0
       | some _ =>
         match findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))) (htTargetF h skSeed pos (1 : Fin 4)) with
         | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
                   findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0
         | some _ =>
           match findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))) (htTargetF h skSeed pos (2 : Fin 4)) with
           | none => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
                     findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
                     findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4) (h (reqWotsDigest 2 (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))) (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0
           | some _ => findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 +
                       findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 +
                       findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4) (h (reqWotsDigest 2 (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))) (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 +
                       findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest 3 (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))))) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0)
  have hopt_none : ∀ {α β : Type} (f : α → Option β), ((none : Option α) >>= f) = none := fun _ => rfl
  have hopt_some : ∀ {α β : Type} (a : α) (f : α → Option β), ((some a : Option α) >>= f) = f a := fun _ _ => rfl
  rw [htSignIdeal_eq, evalWithAnswerFn_bind]
  obtain ⟨hc0, hs0, hb0⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (0 : Fin 4) (by decide) rBgs
  change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs)).2.1 =
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 at hc0
  change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (0 : Fin 4) rBgs)).1 =
      (if (signHtLayerF h skSeed pos (0 : Fin 4) rBgs).isSome then htLayerDetBlocks (0 : Fin 4) else wotsLeafBlocks (0 : Fin 4)) +
      findCtrSteps (fun c => wotsAcceptAns (0 : Fin 4) (h (reqWotsDigest 0 (htLeafIdx pos (0 : Fin 4)) c (htTreeAddr pos (0 : Fin 4)) rBgs)) (htTargetF h skSeed pos (0 : Fin 4))) (htGm (0 : Fin 4) + 1) 0 at hb0
  cases hL0 : signHtLayerF h skSeed pos (0 : Fin 4) rBgs with
  | none =>
    have hf0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) = none :=
      (hsign_isNone _ _).mp hL0
    rw [hL0] at hs0 hb0
    rw [hs0]; simp only [evalWithAnswerFn_pure, hL0, hf0, hopt_none]
    have h0 := hle_wb (0 : Fin 4)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb0
    exact ⟨trivial, by omega, hc0⟩
  | some p0 =>
    rcases p0 with ⟨ls0, r0'⟩
    have hr0 : r0' = xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)) := hsign_root _ _ _ _ hL0
    subst hr0
    have hf0 : findWotsCtrF h (0 : Fin 4) (htLeafIdx pos (0 : Fin 4)) (htTreeAddr pos (0 : Fin 4)) rBgs (htTargetF h skSeed pos (0 : Fin 4)) ≠ none :=
      fun hn => by rw [(hsign_isNone _ _).mpr hn] at hL0; cases hL0
    obtain ⟨c0, hc0_some⟩ := Option.ne_none_iff_exists'.mp hf0
    rw [hL0] at hs0 hb0; simp only [Option.isSome_some, ↓reduceIte] at hb0
    rw [hs0]; simp only [hL0, hc0_some, hopt_some, evalWithAnswerFn_bind]
    obtain ⟨hc1, hs1, hb1⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (1 : Fin 4) (by decide)
      (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))
    change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (1 : Fin 4) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))).2.1 =
        findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 at hc1
    change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (1 : Fin 4) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))).1 =
        (if (signHtLayerF h skSeed pos (1 : Fin 4) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4)))).isSome then htLayerDetBlocks (1 : Fin 4) else wotsLeafBlocks (1 : Fin 4)) +
        findCtrSteps (fun c => wotsAcceptAns (1 : Fin 4) (h (reqWotsDigest 1 (htLeafIdx pos (1 : Fin 4)) c (htTreeAddr pos (1 : Fin 4)) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))))) (htTargetF h skSeed pos (1 : Fin 4))) (htGm (1 : Fin 4) + 1) 0 at hb1
    cases hL1 : signHtLayerF h skSeed pos (1 : Fin 4) (xmssRoot256F h skSeed (0 : Fin 4) (htTreeAddr pos (0 : Fin 4))) with
    | none =>
      have hf1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _ (htTargetF h skSeed pos (1 : Fin 4)) = none :=
        (hsign_isNone _ _).mp hL1
      rw [hL1] at hs1 hb1; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb1
      rw [hs1]; simp only [evalWithAnswerFn_pure, hL1, hf1, hopt_none]
      have h1 := hle_wb (1 : Fin 4)
      exact ⟨trivial, by omega, by rw [hc0, hc1]⟩
    | some p1 =>
      rcases p1 with ⟨ls1, r1'⟩
      have hr1 : r1' = xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)) := hsign_root _ _ _ _ hL1
      subst hr1
      have hf1 : findWotsCtrF h (1 : Fin 4) (htLeafIdx pos (1 : Fin 4)) (htTreeAddr pos (1 : Fin 4)) _ (htTargetF h skSeed pos (1 : Fin 4)) ≠ none :=
        fun hn => by rw [(hsign_isNone _ _).mpr hn] at hL1; cases hL1
      obtain ⟨c1, hc1_some⟩ := Option.ne_none_iff_exists'.mp hf1
      rw [hL1] at hs1 hb1; simp only [Option.isSome_some, ↓reduceIte] at hb1
      rw [hs1]; simp only [hL1, hc1_some, hopt_some, evalWithAnswerFn_bind]
      obtain ⟨hc2, hs2, hb2⟩ := evalWithAnswerFn_htSignLayerIdeal h skSeed pos (2 : Fin 4) (by decide)
        (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))
      change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (2 : Fin 4) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))).2.1 =
          findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4) (h (reqWotsDigest 2 (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))) (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 at hc2
      change (evalWithAnswerFn h (htSignLayerIdeal skSeed pos (2 : Fin 4) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))).1 =
          (if (signHtLayerF h skSeed pos (2 : Fin 4) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4)))).isSome then htLayerDetBlocks (2 : Fin 4) else wotsLeafBlocks (2 : Fin 4)) +
          findCtrSteps (fun c => wotsAcceptAns (2 : Fin 4) (h (reqWotsDigest 2 (htLeafIdx pos (2 : Fin 4)) c (htTreeAddr pos (2 : Fin 4)) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))))) (htTargetF h skSeed pos (2 : Fin 4))) (htGm (2 : Fin 4) + 1) 0 at hb2
      cases hL2 : signHtLayerF h skSeed pos (2 : Fin 4) (xmssRoot256F h skSeed (1 : Fin 4) (htTreeAddr pos (1 : Fin 4))) with
      | none =>
        have hf2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _ (htTargetF h skSeed pos (2 : Fin 4)) = none :=
          (hsign_isNone _ _).mp hL2
        rw [hL2] at hs2 hb2; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb2
        rw [hs2]; simp only [evalWithAnswerFn_pure, hL2, hf2, hopt_none]
        have h2 := hle_wb (2 : Fin 4)
        exact ⟨trivial, by omega, by rw [hc0, hc1, hc2]⟩
      | some p2 =>
        rcases p2 with ⟨ls2, r2'⟩
        have hr2 : r2' = xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)) := hsign_root _ _ _ _ hL2
        subst hr2
        have hf2 : findWotsCtrF h (2 : Fin 4) (htLeafIdx pos (2 : Fin 4)) (htTreeAddr pos (2 : Fin 4)) _ (htTargetF h skSeed pos (2 : Fin 4)) ≠ none :=
          fun hn => by rw [(hsign_isNone _ _).mpr hn] at hL2; cases hL2
        obtain ⟨c2, hc2_some⟩ := Option.ne_none_iff_exists'.mp hf2
        rw [hL2] at hs2 hb2; simp only [Option.isSome_some, ↓reduceIte] at hb2
        rw [hs2]; simp only [hL2, hc2_some, hopt_some, evalWithAnswerFn_bind]
        obtain ⟨hc3, hs3, hb3⟩ := evalWithAnswerFn_htSignLayer3Ideal h skSeed pos hpos
          (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))) l3Tbl hl3Tbl
        change (evalWithAnswerFn h (htSignLayer3Ideal skSeed pos (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))) l3Tbl)).2.1 =
            findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest 3 (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))))) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 at hc3
        change (evalWithAnswerFn h (htSignLayer3Ideal skSeed pos (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))) l3Tbl)).2.2 =
            (signHtLayerF h skSeed pos (3 : Fin 4) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))).map Prod.fst at hs3
        change (evalWithAnswerFn h (htSignLayer3Ideal skSeed pos (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))) l3Tbl)).1 =
            (if (signHtLayerF h skSeed pos (3 : Fin 4) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4)))).isSome then wotsLeafBlocks (3 : Fin 4) else 0) +
            findCtrSteps (fun c => wotsAcceptAns (3 : Fin 4) (h (reqWotsDigest 3 (htLeafIdx pos (3 : Fin 4)) c (htTreeAddr pos (3 : Fin 4)) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))))) (htTargetF h skSeed pos (3 : Fin 4))) (htGm (3 : Fin 4) + 1) 0 at hb3
        cases hL3 : signHtLayerF h skSeed pos (3 : Fin 4) (xmssRoot256F h skSeed (2 : Fin 4) (htTreeAddr pos (2 : Fin 4))) with
        | none =>
          rw [hL3] at hs3 hb3; simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hs3 hb3
          rw [hs3]; simp only [evalWithAnswerFn_pure, hL3, hopt_none]
          exact ⟨trivial, by omega, by rw [hc0, hc1, hc2, hc3]⟩
        | some p3 =>
          rcases p3 with ⟨ls3, r3'⟩
          rw [hL3] at hs3 hb3; simp only [Option.map_some, Option.isSome_some, ↓reduceIte] at hs3 hb3
          rw [hs3]; simp only [evalWithAnswerFn_pure, hL3, hopt_some]
          exact ⟨rfl, by omega, by rw [hc0, hc1, hc2, hc3]⟩

/-! ### Section 2: Symbolic Basic Blocks for `SG_CODE_ht_sign[0..104]` & `[190..243]` -/

private def hsBlkProl : List (BitVec 32) := (SG_CODE_ht_sign.drop 0).take 15
private def hsBlkLHdr : List (BitVec 32) := (SG_CODE_ht_sign.drop 15).take 18
private def hsBlkL02AuthCall : List (BitVec 32) := (SG_CODE_ht_sign.drop 33).take 4
private def hsBlkL02AuthJmp : List (BitVec 32) := (SG_CODE_ht_sign.drop 38).take 1
private def hsBlkL3Auth0 : List (BitVec 32) := (SG_CODE_ht_sign.drop 39).take 8
private def hsBlkAuth0St : List (BitVec 32) := (SG_CODE_ht_sign.drop 47).take 5
private def hsBlkTgt : List (BitVec 32) := (SG_CODE_ht_sign.drop 52).take 9
private def hsBlkDigCp0 : List (BitVec 32) := (SG_CODE_ht_sign.drop 61).take 2
private def hsBlkDigCp1 : List (BitVec 32) := (SG_CODE_ht_sign.drop 63).take 2
private def hsBlkDigCp2 : List (BitVec 32) := (SG_CODE_ht_sign.drop 65).take 2
private def hsBlkDigCp3 : List (BitVec 32) := (SG_CODE_ht_sign.drop 67).take 9
private def hsBlkGrInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 76).take 1
private def hsBlkGrPre : List (BitVec 32) := (SG_CODE_ht_sign.drop 77).take 9
private def hsBlkGrWed : List (BitVec 32) := (SG_CODE_ht_sign.drop 87).take 3
private def hsBlkGrBr : List (BitVec 32) := (SG_CODE_ht_sign.drop 91).take 1
private def hsBlkGrInc : List (BitVec 32) := (SG_CODE_ht_sign.drop 92).take 2
private def hsBlkGrFail : List (BitVec 32) := (SG_CODE_ht_sign.drop 94).take 2
private def hsBlkCtrSt : List (BitVec 32) := (SG_CODE_ht_sign.drop 96).take 5
private def hsBlkL3Br : List (BitVec 32) := (SG_CODE_ht_sign.drop 101).take 2
private def hsBlkTreeInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 103).take 2
private def hsBlkLNext : List (BitVec 32) := (SG_CODE_ht_sign.drop 190).take 2
private def hsBlkL3Call : List (BitVec 32) := (SG_CODE_ht_sign.drop 192).take 4
private def hsBlkL3AInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 197).take 2
private def hsBlkL3ALoad : List (BitVec 32) := (SG_CODE_ht_sign.drop 199).take 12
private def hsBlkL3AClr0 : List (BitVec 32) := (SG_CODE_ht_sign.drop 211).take 3
private def hsBlkL3AChk7 : List (BitVec 32) := (SG_CODE_ht_sign.drop 214).take 2
private def hsBlkL3ADiv7 : List (BitVec 32) := (SG_CODE_ht_sign.drop 216).take 3
private def hsBlkL3AStore : List (BitVec 32) := (SG_CODE_ht_sign.drop 219).take 9
private def hsBlkOk : List (BitVec 32) := (SG_CODE_ht_sign.drop 228).take 1
private def hsBlkEp : List (BitVec 32) := (SG_CODE_ht_sign.drop 229).take 14

shrincs_block hsSymProl := symRun {} hsBlkProl 0x1000#64 20
shrincs_block hsSymLHdr := symRun {} hsBlkLHdr 0x1000#64 25
shrincs_block hsSymL02AuthCall := symRun {} hsBlkL02AuthCall 0x1000#64 8
shrincs_block hsSymL02AuthJmp := symRun {} hsBlkL02AuthJmp 0x1000#64 4
shrincs_block hsSymL3Auth0 := symRun {} hsBlkL3Auth0 0x1000#64 12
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
shrincs_block hsSymCtrSt := symRun {} hsBlkCtrSt 0x1000#64 8
shrincs_block hsSymL3Br := symRun {} hsBlkL3Br 0x1000#64 4
shrincs_block hsSymTreeInit := symRun {} hsBlkTreeInit 0x1000#64 4
shrincs_block hsSymLNext := symRun {} hsBlkLNext 0x1000#64 4
shrincs_block hsSymL3Call := symRun {} hsBlkL3Call 0x1000#64 8
shrincs_block hsSymL3AInit := symRun {} hsBlkL3AInit 0x1000#64 4
shrincs_block hsSymL3ALoad := symRun {} hsBlkL3ALoad 0x1000#64 16
shrincs_block hsSymL3AClr0 := symRun {} hsBlkL3AClr0 0x1000#64 6
shrincs_block hsSymL3AChk7 := symRun {} hsBlkL3AChk7 0x1000#64 4
shrincs_block hsSymL3ADiv7 := symRun {} hsBlkL3ADiv7 0x1000#64 6
shrincs_block hsSymL3AStore := symRun {} hsBlkL3AStore 0x1000#64 12
shrincs_block hsSymOk := symRun {} hsBlkOk 0x1000#64 4
shrincs_block hsSymEp := symRun {} hsBlkEp 0x1000#64 20

private theorem hsIndepProl : allPcIndep hsBlkProl = true := rfl
private theorem hsIndepLHdr : allPcIndep hsBlkLHdr = true := rfl
private theorem hsIndepL02AuthCall : allPcIndep hsBlkL02AuthCall = true := rfl
private theorem hsIndepL02AuthJmp : allPcIndep hsBlkL02AuthJmp = true := rfl
private theorem hsIndepL3Auth0 : allPcIndep hsBlkL3Auth0 = true := rfl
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
private theorem hsIndepL3Br : allPcIndep hsBlkL3Br = true := rfl
private theorem hsIndepTreeInit : allPcIndep hsBlkTreeInit = true := rfl
private theorem hsIndepLNext : allPcIndep hsBlkLNext = true := rfl
private theorem hsIndepL3Call : allPcIndep hsBlkL3Call = true := rfl
private theorem hsIndepL3AInit : allPcIndep hsBlkL3AInit = true := rfl
private theorem hsIndepL3ALoad : allPcIndep hsBlkL3ALoad = true := rfl
private theorem hsIndepL3AClr0 : allPcIndep hsBlkL3AClr0 = true := rfl
private theorem hsIndepL3AChk7 : allPcIndep hsBlkL3AChk7 = true := rfl
private theorem hsIndepL3ADiv7 : allPcIndep hsBlkL3ADiv7 = true := rfl
private theorem hsIndepL3AStore : allPcIndep hsBlkL3AStore = true := rfl
private theorem hsIndepOk : allPcIndep hsBlkOk = true := rfl
private theorem hsIndepEp : allPcIndep hsBlkEp = true := rfl

private theorem hsMemNilLHdr : hsSymLHdr.res.st.mem = [] := rfl
private theorem hsMemNilL02AuthCall : hsSymL02AuthCall.res.st.mem = [] := rfl
private theorem hsMemNilL02AuthJmp : hsSymL02AuthJmp.res.st.mem = [] := rfl
private theorem hsMemNilL3Auth0 : hsSymL3Auth0.res.st.mem = [] := rfl
private theorem hsMemNilGrInit : hsSymGrInit.res.st.mem = [] := rfl
private theorem hsMemNilGrWed : hsSymGrWed.res.st.mem = [] := rfl
private theorem hsMemNilGrBr : hsSymGrBr.res.st.mem = [] := rfl
private theorem hsMemNilGrInc : hsSymGrInc.res.st.mem = [] := rfl
private theorem hsMemNilGrFail : hsSymGrFail.res.st.mem = [] := rfl
private theorem hsMemNilL3Br : hsSymL3Br.res.st.mem = [] := rfl
private theorem hsMemNilTreeInit : hsSymTreeInit.res.st.mem = [] := rfl
private theorem hsMemNilLNext : hsSymLNext.res.st.mem = [] := rfl
private theorem hsMemNilL3Call : hsSymL3Call.res.st.mem = [] := rfl
private theorem hsMemNilL3AInit : hsSymL3AInit.res.st.mem = [] := rfl
private theorem hsMemNilL3ALoad : hsSymL3ALoad.res.st.mem = [] := rfl
private theorem hsMemNilL3AClr0 : hsSymL3AClr0.res.st.mem = [] := rfl
private theorem hsMemNilL3AChk7 : hsSymL3AChk7.res.st.mem = [] := rfl
private theorem hsMemNilL3ADiv7 : hsSymL3ADiv7.res.st.mem = [] := rfl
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
    x &&& ((1#64 <<< htP l) + 0xffffffffffffffff#64) = BitVec.ofNat 64 (carryTarget l (x, 0#59, ⟨0, by decide⟩)) := by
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
      s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 77) →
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
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 96) ∧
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
    have hstPre := symRun_reloc hsSymGrPre hsIndepGrPre (hsSub 77 9 hsBlkGrPre rfl (by decide)) s hpc
      (by simp [Result.obligs, hsSymGrPre.res, Oblig.all])
    set s1 := hsSymGrPre.res.st.toState s (hsSymGrPre.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 77)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 86) := by rw [hs1, SymState.toState_pc]; simp only [hsSymGrPre.res, E.eval]; decide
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
      rw [CodeAt.fetch_at codeAt_SG_ht_sign 86 0x00000073#32 rfl s1 hs1_pc, decode_ecall]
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
          | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧ t.getReg .x10 = 1#64
          | some (cFound, ans) =>
              t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 96) ∧
              t.getReg .x20 = BitVec.ofNat 64 cFound ∧
              cFound < htCtrCap l ∧
              wotsAcceptAns l ans target = true ∧
              WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2) :=
      SimRun.bind_flat hsimQ (m₂ := 220 + 230 * m) (fun s2 ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hs2_eq, hc1'_eq⟩, _, hc1_eq⟩ := hP1
        subst hs2_eq hc1'_eq
        have hs2_pc : (writeHash s1 ans).pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 87) := by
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
        have hstWed := symRun_reloc hsSymGrWed hsIndepGrWed (hsSub 87 3 hsBlkGrWed rfl (by decide)) (writeHash s1 ans) hs2_pc
          (by simp [Result.obligs, hsSymGrWed.res, Oblig.all])
        set s3 := hsSymGrWed.res.st.toState (writeHash s1 ans)
          (hsSymGrWed.res.pc.eval (writeHash s1 ans) + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 87)) - 0x1000#64)) with hs3
        have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 90) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrWed.res, E.eval]; decide
        have hregWed : RegsPreserved [.x10, .x11, .x12] (writeHash s1 ans) s3 := SymState.regsPreserved (by decide) _ _
        have hmemWed : ∀ a, s3.getMem a = (writeHash s1 ans).getMem a := SymState.memEq_of_nil hsMemNilGrWed _ _
        have hfjW : fetch signImage s3 = some (.base (.JAL .x1 (-4720#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_ht_sign 90 0xd91fe0ef#32 rfl s3 hs3_pc]; rfl
        have hstJW := Steps.of_jal_ra hfjW
        set s3a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 (-4720#21)) with hs3a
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
        have hs4_pc' : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 91) := by rw [hs4_pc, hs3a, jal_getReg_x1, hs3_pc]; decide
        have hstBr := symRun_reloc hsSymGrBr hsIndepGrBr (hsSub 91 1 hsBlkGrBr rfl (by decide)) s4 hs4_pc'
          (by simp [Result.obligs, hsSymGrBr.res, Oblig.all])
        set s5 := hsSymGrBr.res.st.toState s4 (hsSymGrBr.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 91)) - 0x1000#64)) with hs5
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
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 96) := by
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
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 92) := by
            rw [hs5, SymState.toState_pc]; simp only [hsSymGrBr.res, E.eval, CmpOp.eval, hs4_10']; decide
          have hstInc := symRun_reloc hsSymGrInc hsIndepGrInc (hsSub 92 2 hsBlkGrInc rfl (by decide)) s5 hs5_pc
            (by simp [Result.obligs, hsSymGrInc.res, Oblig.all])
          set s6 := hsSymGrInc.res.st.toState s5 (hsSymGrInc.res.pc.eval s5 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 92)) - 0x1000#64)) with hs6
          have hregInc : RegsPreserved [.x20] s5 s6 := SymState.regsPreserved (by decide) s5 _
          have hmemInc : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil hsMemNilGrInc s5 _
          have hadd1 : BitVec.ofNat 64 ctr + 1#64 = BitVec.ofNat 64 (ctr + 1) := bv_ofNat_add ctr 1
          have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 (htCtrCap l) := (hreg05 .x21 (by decide)).trans h21
          have hult_eq : (BitVec.ofNat 64 (ctr + 1)).ult (BitVec.ofNat 64 (htCtrCap l)) = decide (ctr + 1 < htCtrCap l) := by
            rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          cases m with
          | zero =>
            have hcmpF : decide (ctr + 1 < htCtrCap l) = false := decide_eq_false (by omega)
            have hs6_pc : s6.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 94) := by
              rw [hs6, SymState.toState_pc]
              simp only [hsSymGrInc.res, E.eval, BinOp.eval, CmpOp.eval, hs5_20, hs5_21, hadd1, hult_eq, hcmpF, Bool.false_eq_true, ↓reduceIte]; decide
            have hstFail := symRun_reloc hsSymGrFail hsIndepGrFail (hsSub 94 2 hsBlkGrFail rfl (by decide)) s6 hs6_pc
              (by simp [Result.obligs, hsSymGrFail.res, Oblig.all])
            set s7 := hsSymGrFail.res.st.toState s6 (hsSymGrFail.res.pc.eval s6 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 94)) - 0x1000#64)) with hs7
            have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) := by rw [hs7, SymState.toState_pc]; simp only [hsSymGrFail.res, E.eval]; decide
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
            have hs6_pc : s6.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 77) := by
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

private def hsGrindCtrClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x20, .x21, .x22, .x23, .x28, .x29, .x30, .x31]

/-- Shared `[47..102]` pipeline: store `auth0`, compute `target`, prepare `HBUF[1..7]`,
    grind WOTS digest counter, store `ctr` to `ADDR_CTRS[l]`, and branch to `[192]` (`l = 3`)
    or `[103]` (`l < 3`). -/
private theorem ht_grind_and_ctr_spec (l : Fin 4) (lf : Nat) (hlf : lf < 1024)
    (ta : Word) (claim : BitVec 256) (auth0 : NodeM) (s2 : MachineState)
    (hpc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 47))
    (h8 : s2.getReg .x8 = BitVec.ofNat 64 l.val)
    (h9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (h18 : s2.getReg .x18 = BitVec.ofNat 64 lf)
    (h19 : s2.getReg .x19 = ta)
    (h10 : s2.getReg .x10 = auth0.1)
    (h11 : s2.getReg .x11 = auth0.2.1.zeroExtend 64)
    (h12 : s2.getReg .x12 = quint64 auth0.2.2)
    (hclaim : ClaimAt s2 claim)
    (hro : RodataAt s2) :
    SimRun signImage s2
      (htGrindIdeal l lf ta claim (carryTarget l auth0) (htCtrCap l) 0 0)
      (45 + 230 * htCtrCap l)
      (fun t gr c =>
        0 < gr.1 ∧ gr.1 ≤ htCtrCap l ∧
        c.blocks = gr.1 ∧
        c.calls = gr.1 ∧
        c.steps ≤ 45 + 230 * gr.1 ∧
        c.cycles ≤ 45 + 830 * gr.1 ∧
        RegsPreserved hsGrindCtrClob s2 t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600),
          (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
          (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1))] s2 t ∧
        match gr.2 with
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧ t.getReg .x10 = 1#64
        | some (ctr, ans) =>
            t.pc = (if l.val = 3 then SG_HS_BASE + BitVec.ofNat 64 (4 * 192)
                    else SG_HS_BASE + BitVec.ofNat 64 (4 * 103)) ∧
            t.getReg .x20 = BitVec.ofNat 64 ctr ∧
            ctr < htCtrCap l ∧
            wotsAcceptAns l ans (carryTarget l auth0) = true ∧
            WotsDigInMem t l (merkleWords ans).1 (merkleWords ans).2 ∧
            Auth0InMem t auth0 ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr) := by
  have hht88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hht104 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 104#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 13) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  -- `[47..51]` store `auth0` into `ADDR_AUTH0`
  have hstA0 := symRun_reloc hsSymAuth0St hsIndepAuth0St (hsSub 47 5 hsBlkAuth0St rfl (by decide)) s2 hpc
    (by simp [Result.obligs, hsSymAuth0St.res, Oblig.all])
  set s3a := hsSymAuth0St.res.st.toState s2 (hsSymAuth0St.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs3a
  have hs3a_pc : s3a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 52) := by rw [hs3a, SymState.toState_pc]; simp only [hsSymAuth0St.res, E.eval]; decide
  have hregA0 : RegsPreserved [.x5] s2 s3a := SymState.regsPreserved (by decide) s2 _
  have hmemA0 : MemEqOutside [(ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3a := by
    rw [hs3a]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h0 := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
    simp only [hsSymAuth0St.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp [ADDR_AUTH0] at h0)
  have hauth0_3a : Auth0InMem s3a auth0 := ⟨
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, h10],
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, h11],
    by rw [hs3a, SymState.toState_getMem]; simp [hsSymAuth0St.res, memEval, Addr.eval, E.eval, ADDR_AUTH0, h12]⟩
  have hs3a_9 : s3a.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregA0 .x9 (by decide)).trans h9
  -- `[52..60]` compute `target` + `HBUF[1] = ta`
  have hstTgt := symRun_reloc hsSymTgt hsIndepTgt (hsSub 52 9 hsBlkTgt rfl (by decide)) s3a hs3a_pc
    (by simp only [Result.obligs, hsSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3a_9, hht88]
        fin_cases l <;> decide)
  set s3b := hsSymTgt.res.st.toState s3a (hsSymTgt.res.pc.eval s3a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 52)) - 0x1000#64)) with hs3b
  have hs3b_pc : s3b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hs3b, SymState.toState_pc]; simp only [hsSymTgt.res, E.eval]; decide
  have hregTgt : RegsPreserved [.x5, .x6, .x7, .x22] s3a s3b := SymState.regsPreserved (by decide) s3a _
  have hmemTgt : MemEqOutside [(0x1008, 0x1010)] s3a s3b := by
    rw [hs3b]; apply SymState.memEqOutside s3a _
    intro kv hkv a ha; have h0 := ha (0x1008, 0x1010) (by simp)
    simp only [hsSymTgt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; simp at h0
  have hs3b_5 : s3b.getReg .x5 = ADDR_HBUF := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3b_6 : s3b.getReg .x6 = ADDR_CLAIM := by rw [hs3b, SymState.toState_getReg]; simp [hsSymTgt.res, RegFile.get, E.eval, ADDR_CLAIM]
  have hs3b_22 : s3b.getReg .x22 = BitVec.ofNat 64 (carryTarget l auth0) := by
    rw [hs3b, SymState.toState_getReg]
    have hP_3a : s3a.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
      rw [hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; fin_cases l <;> decide)]
      simpa [htParamField] using hro.htParam l ⟨11, by decide⟩
    have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
    simp only [hsSymTgt.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3a_9, hht88, hP_3a, hsh_P,
      (hregA0 .x10 (by decide)).trans h10]
    simpa [carryTarget] using carryTarget_rv64 l auth0.1
  -- `[61..75]` copy `claim` + zero `HBUF[6..7]` + init `s4, s7`
  have hstCp0 := symRun_reloc hsSymDigCp0 hsIndepDigCp0 (hsSub 61 2 hsBlkDigCp0 rfl (by decide)) s3b hs3b_pc
    (by simp [Result.obligs, hsSymDigCp0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3b_5, hs3b_6]; decide)
  set s3c := hsSymDigCp0.res.st.toState s3b (hsSymDigCp0.res.pc.eval s3b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 61)) - 0x1000#64)) with hs3c
  have hs3c_pc : s3c.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hs3c, SymState.toState_pc]; simp only [hsSymDigCp0.res, E.eval]; decide
  have hregCp0 : RegsPreserved [.x7] s3b s3c := SymState.regsPreserved (by decide) s3b _
  have hmemCp0 : MemEqOutside [(0x1010, 0x1018)] s3b s3c := by
    rw [hs3c]; apply SymState.memEqOutside s3b _
    intro kv hkv a ha; have h0 := ha (0x1010, 0x1018) (by simp)
    simp only [hsSymDigCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3b_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3c_5 : s3c.getReg .x5 = ADDR_HBUF := (hregCp0 .x5 (by decide)).trans hs3b_5
  have hs3c_6 : s3c.getReg .x6 = ADDR_CLAIM := (hregCp0 .x6 (by decide)).trans hs3b_6
  have hstCp1 := symRun_reloc hsSymDigCp1 hsIndepDigCp1 (hsSub 63 2 hsBlkDigCp1 rfl (by decide)) s3c hs3c_pc
    (by simp [Result.obligs, hsSymDigCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3c_5, hs3c_6]; decide)
  set s3d := hsSymDigCp1.res.st.toState s3c (hsSymDigCp1.res.pc.eval s3c + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hs3d
  have hs3d_pc : s3d.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hs3d, SymState.toState_pc]; simp only [hsSymDigCp1.res, E.eval]; decide
  have hregCp1 : RegsPreserved [.x7] s3c s3d := SymState.regsPreserved (by decide) s3c _
  have hmemCp1 : MemEqOutside [(0x1018, 0x1020)] s3c s3d := by
    rw [hs3d]; apply SymState.memEqOutside s3c _
    intro kv hkv a ha; have h0 := ha (0x1018, 0x1020) (by simp)
    simp only [hsSymDigCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3c_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3d_5 : s3d.getReg .x5 = ADDR_HBUF := (hregCp1 .x5 (by decide)).trans hs3c_5
  have hs3d_6 : s3d.getReg .x6 = ADDR_CLAIM := (hregCp1 .x6 (by decide)).trans hs3c_6
  have hstCp2 := symRun_reloc hsSymDigCp2 hsIndepDigCp2 (hsSub 65 2 hsBlkDigCp2 rfl (by decide)) s3d hs3d_pc
    (by simp [Result.obligs, hsSymDigCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3d_5, hs3d_6]; decide)
  set s3e := hsSymDigCp2.res.st.toState s3d (hsSymDigCp2.res.pc.eval s3d + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 65)) - 0x1000#64)) with hs3e
  have hs3e_pc : s3e.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 67) := by rw [hs3e, SymState.toState_pc]; simp only [hsSymDigCp2.res, E.eval]; decide
  have hregCp2 : RegsPreserved [.x7] s3d s3e := SymState.regsPreserved (by decide) s3d _
  have hmemCp2 : MemEqOutside [(0x1020, 0x1028)] s3d s3e := by
    rw [hs3e]; apply SymState.memEqOutside s3d _
    intro kv hkv a ha; have h0 := ha (0x1020, 0x1028) (by simp)
    simp only [hsSymDigCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    intro heq; simp only [Addr.eval, E.eval, hs3d_5] at heq; subst heq; simp [ADDR_HBUF] at h0
  have hs3e_5 : s3e.getReg .x5 = ADDR_HBUF := (hregCp2 .x5 (by decide)).trans hs3d_5
  have hs3e_6 : s3e.getReg .x6 = ADDR_CLAIM := (hregCp2 .x6 (by decide)).trans hs3d_6
  have hstCp3 := symRun_reloc hsSymDigCp3 hsIndepDigCp3 (hsSub 67 9 hsBlkDigCp3 rfl (by decide)) s3e hs3e_pc
    (by simp [Result.obligs, hsSymDigCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3e_5, hs3e_6]; decide)
  set s3f := hsSymDigCp3.res.st.toState s3e (hsSymDigCp3.res.pc.eval s3e + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hs3f
  have hs3f_pc : s3f.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 76) := by rw [hs3f, SymState.toState_pc]; simp only [hsSymDigCp3.res, E.eval]; decide
  have hregCp3 : RegsPreserved [.x5, .x7, .x20, .x23] s3e s3f := SymState.regsPreserved (by decide) s3e _
  have hmemCp3 : MemEqOutside [(0x1028, 0x1040)] s3e s3f := by
    rw [hs3f]; apply SymState.memEqOutside s3e _
    intro kv hkv a ha; have h0 := ha (0x1028, 0x1040) (by simp)
    simp only [hsSymDigCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hs3e_5] at heq; subst heq; simp [ADDR_HBUF] at h0)
  have hmem23f : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3f := fun a ha => by
    have hH := ha (0x1000, 0x1060) (by simp)
    have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
    rw [hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemTgt a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
      hmemA0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hA)]
  have hs3f_9 : s3f.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [hregCp3 .x9 (by decide), hregCp2 .x9 (by decide), hregCp1 .x9 (by decide),
      hregCp0 .x9 (by decide), hregTgt .x9 (by decide), hs3a_9]
  -- `[76]` load `s5 = htCtrCap l`
  have hstGrI := symRun_reloc hsSymGrInit hsIndepGrInit (hsSub 76 1 hsBlkGrInit rfl (by decide)) s3f hs3f_pc
    (by simp only [Result.obligs, hsSymGrInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3f_9, hht104]
        fin_cases l <;> decide)
  set s3 := hsSymGrInit.res.st.toState s3f (hsSymGrInit.res.pc.eval s3f + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 76)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 77) := by rw [hs3, SymState.toState_pc]; simp only [hsSymGrInit.res, E.eval]; decide
  have hregGrI : RegsPreserved [.x21] s3f s3 := SymState.regsPreserved (by decide) s3f _
  have hmemGrI : ∀ a, s3.getMem a = s3f.getMem a := SymState.memEq_of_nil hsMemNilGrInit s3f _
  have hstPrep23 := (((((hstA0.trans hstTgt).trans hstCp0).trans hstCp1).trans hstCp2).trans hstCp3).trans hstGrI
  have hro3f : RodataAt s3f := hro.of_memEqOutside hmem23f (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> decide)
  have hro3 : RodataAt s3 := hro3f.of_getMem_eq fun a _ => hmemGrI a
  have hcl_pres : ∀ (off : Nat), off < 32 →
      s3b.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s2.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff => by
    have hto : (ADDR_CLAIM + BitVec.ofNat 64 off).toNat = 0x1080 + off := by
      simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; omega),
      hmemA0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega)]
  have hhbuf3 : HBufWotsDigReady s3 ta claim := by
    have hta_3b : s3b.getMem (ADDR_HBUF + 8#64) = ta := by
      rw [hs3b, SymState.toState_getMem]
      simp [hsSymTgt.res, memEval, Addr.eval, E.eval, ADDR_HBUF, (hregA0 .x19 (by decide)).trans h19]
    have hc0_3c : s3c.getMem (ADDR_HBUF + 16#64) = claim.extractLsb' 0 64 := by
      rw [hs3c, SymState.toState_getMem]
      simp only [hsSymDigCp0.res, memEval, Addr.eval, E.eval, hs3b_5, hs3b_6, BitVec.add_zero, ↓reduceIte]
      have h0 := hcl_pres 0 (by decide); simpa using h0.trans hclaim.1
    have hc1_3d : s3d.getMem (ADDR_HBUF + 24#64) = claim.extractLsb' 64 64 := by
      rw [hs3d, SymState.toState_getMem]
      simp only [hsSymDigCp1.res, memEval, Addr.eval, E.eval, hs3c_5, hs3c_6, ↓reduceIte]
      rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide)]
      exact (hcl_pres 8 (by decide)).trans hclaim.2.1
    have hc2_3e : s3e.getMem (ADDR_HBUF + 32#64) = claim.extractLsb' 128 64 := by
      rw [hs3e, SymState.toState_getMem]
      simp only [hsSymDigCp2.res, memEval, Addr.eval, E.eval, hs3d_5, hs3d_6, ↓reduceIte]
      rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide)]
      exact (hcl_pres 16 (by decide)).trans hclaim.2.2.1
    have hc3_3f : s3f.getMem (ADDR_HBUF + 40#64) = claim.extractLsb' 192 64 := by
      rw [hs3f, SymState.toState_getMem]
      simp only [hsSymDigCp3.res, memEval, Addr.eval, E.eval, hs3e_5, hs3e_6, ADDR_HBUF]
      have hne1 : (0x1028#64 : Word) ≠ 0x1038#64 := by decide
      have hne2 : (0x1028#64 : Word) ≠ 0x1030#64 := by decide
      simp only [hne1, hne2, ↓reduceIte]
      rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide),
        hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide)]
      exact (hcl_pres 24 (by decide)).trans hclaim.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmemGrI, hmemCp3 _ (by simp [ADDR_HBUF]), hmemCp2 _ (by simp [ADDR_HBUF]),
        hmemCp1 _ (by simp [ADDR_HBUF]), hmemCp0 _ (by simp [ADDR_HBUF]), hta_3b]
    · rw [hmemGrI, hmemCp3 _ (by simp [ADDR_HBUF]), hmemCp2 _ (by simp [ADDR_HBUF]),
        hmemCp1 _ (by simp [ADDR_HBUF]), hc0_3c]
    · rw [hmemGrI, hmemCp3 _ (by simp [ADDR_HBUF]), hmemCp2 _ (by simp [ADDR_HBUF]), hc1_3d]
    · rw [hmemGrI, hmemCp3 _ (by simp [ADDR_HBUF]), hc2_3e]
    · rw [hmemGrI, hc3_3f]
    · rw [hmemGrI, hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, hs3e_5, ADDR_HBUF]
    · rw [hmemGrI, hs3f, SymState.toState_getMem]; simp [hsSymDigCp3.res, memEval, Addr.eval, E.eval, hs3e_5, ADDR_HBUF]
  have hreg23 : RegsPreserved [.x5, .x6, .x7, .x20, .x21, .x22, .x23] s2 s3 := fun r hr => by
    rw [hregGrI r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCp3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCp2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCp1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregCp0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregTgt r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregA0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  have hmem23 : MemEqOutside [(0x1000, 0x1060), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s3 := fun a ha =>
    (hmemGrI a).trans (hmem23f a ha)
  have hauth0_3 : Auth0InMem s3 auth0 :=
    have ha0 : ∀ off : Nat, off < 24 → s3.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) = s3a.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) := fun off hoff => by
      have hto : (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = ADDR_AUTH0.toNat + off := by
        simp only [ADDR_AUTH0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hmemGrI,
        hmemCp3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega),
        hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega),
        hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega),
        hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega),
        hmemTgt _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0]; omega)]
    ⟨(ha0 0 (by decide)).trans hauth0_3a.1, (ha0 8 (by decide)).trans hauth0_3a.2.1, (ha0 16 (by decide)).trans hauth0_3a.2.2⟩
  -- `[77..95]` WOTS digest grind
  have hcap_pos : 0 < htCtrCap l := by fin_cases l <;> decide
  have htgt_lt64 : carryTarget l auth0 < 2 ^ 64 := lt_trans (carryTarget_lt l auth0) (by fin_cases l <;> decide)
  have hgr := ht_grind_spec l lf hlf ta claim (carryTarget l auth0) htgt_lt64 (htCtrCap l) 0 0 (by omega) hcap_pos s3 hs3_pc
    ((hreg23 .x8 (by decide)).trans h8)
    (by rw [hregGrI .x20 (by decide), hs3f, SymState.toState_getReg]; simp [hsSymDigCp3.res, RegFile.get, E.eval])
    (by rw [hs3, SymState.toState_getReg]; simp only [hsSymGrInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs3f_9, hht104]
        simpa [htParamField] using hro3f.htParam l ⟨13, by decide⟩)
    (by rw [hregGrI .x22 (by decide), hregCp3 .x22 (by decide), hregCp2 .x22 (by decide), hregCp1 .x22 (by decide),
          hregCp0 .x22 (by decide), hs3b_22])
    (by rw [hregGrI .x23 (by decide), hs3f, SymState.toState_getReg]
        have h3e8 : s3e.getReg .x8 = BitVec.ofNat 64 l.val := by
          rw [hregCp2 .x8 (by decide), hregCp1 .x8 (by decide), hregCp0 .x8 (by decide),
            hregTgt .x8 (by decide), hregA0 .x8 (by decide), h8]
        have h3e18 : s3e.getReg .x18 = BitVec.ofNat 64 lf := by
          rw [hregCp2 .x18 (by decide), hregCp1 .x18 (by decide), hregCp0 .x18 (by decide),
            hregTgt .x18 (by decide), hregA0 .x18 (by decide), h18]
        simp only [hsSymDigCp3.res, RegFile.get, E.eval, BinOp.eval, h3e8, h3e18,
          show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl])
    hhbuf3 hro3
  have hsim := SimRun.steps_then hstPrep23 hgr
  rw [← bind_pure (htGrindIdeal l lf ta claim (carryTarget l auth0) (htCtrCap l) 0 0)]
  refine (SimRun.bind_flat (ideal₂ := pure) hsim (m₂ := 10) (fun s4 gr c2 hP2 _ => by
    obtain ⟨c2', ⟨hgr_pos, hgr_le, hblk2, hcal2, hst2, hcyc2, hreg34, hmem34, hgr_match⟩, _, hc2_eq⟩ := hP2
    have hreg24 : RegsPreserved hsGrindCtrClob s2 s4 := fun r hr => by
      rw [hreg34 r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hreg23 r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem24 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600),
        (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32)] s2 s4 := fun a ha => by
      have hH := ha (0x1000, 0x1060) (by simp)
      have hW := ha (0x1500, 0x1600) (by simp)
      have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
      rw [hmem34 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hW]),
        hmem23 a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hA])]
    cases hgr2 : gr.2 with
    | none =>
      rw [hgr2] at hgr_match
      refine (SimRun.of_steps_val gr (Steps.refl s4)).conseq (Nat.zero_le _) ?_
      rintro t' gr' c3 ⟨rfl, rfl, rfl⟩ _
      rw [hc2_eq]
      simp only [ExecCost.add, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
        hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res] at hst2 hcyc2 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, hreg24,
        hmem24.mono (fun a ha rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> exact ha _ (by simp)),
        by rw [hgr2]; exact hgr_match⟩
    | some pair =>
      rcases pair with ⟨ctr, ans⟩
      rw [hgr2] at hgr_match
      obtain ⟨hs4_pc, hs4_20, hctr_lt, hacc, hdig4⟩ := hgr_match
      -- `[96..100]` store `ctr` to `ADDR_CTRS[l]` + `[101..102]` branch `beq s0, 3, [192]`
      have hctr_addr : (BitVec.ofNat 64 l.val <<< 3) + 0x10c0#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) := by
        fin_cases l <;> decide
      have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 l.val := (hreg24 .x8 (by decide)).trans h8
      have hstCtr := symRun_reloc hsSymCtrSt hsIndepCtrSt (hsSub 96 5 hsBlkCtrSt rfl (by decide)) s4 hs4_pc
        (by simp only [Result.obligs, hsSymCtrSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs4_8, show (3#64 : Word).toNat % 64 = 3 from rfl, hctr_addr, BitVec.add_zero]
            fin_cases l <;> decide)
      set s5a := hsSymCtrSt.res.st.toState s4 (hsSymCtrSt.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 96)) - 0x1000#64)) with hs5a
      have hs5a_pc : s5a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 101) := by rw [hs5a, SymState.toState_pc]; simp only [hsSymCtrSt.res, E.eval]; decide
      have hregCtr : RegsPreserved [.x5, .x6] s4 s5a := SymState.regsPreserved (by decide) s4 _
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
      have hs5a_8 : s5a.getReg .x8 = BitVec.ofNat 64 l.val := (hregCtr .x8 (by decide)).trans hs4_8
      have hstBr := symRun_reloc hsSymL3Br hsIndepL3Br (hsSub 101 2 hsBlkL3Br rfl (by decide)) s5a hs5a_pc
        (by simp [Result.obligs, hsSymL3Br.res, Oblig.all])
      set s5 := hsSymL3Br.res.st.toState s5a (hsSymL3Br.res.pc.eval s5a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 101)) - 0x1000#64)) with hs5
      have hs5_pc : s5.pc = (if l.val = 3 then SG_HS_BASE + BitVec.ofNat 64 (4 * 192)
                             else SG_HS_BASE + BitVec.ofNat 64 (4 * 103)) := by
        rw [hs5, SymState.toState_pc]
        simp only [hsSymL3Br.res, E.eval, BinOp.eval, CmpOp.eval, hs5a_8]
        fin_cases l <;> decide
      have hregBr : RegsPreserved [.x5] s5a s5 := SymState.regsPreserved (by decide) s5a _
      have hmemBr : ∀ a, s5.getMem a = s5a.getMem a := SymState.memEq_of_nil hsMemNilL3Br s5a _
      have hauth0_5 : Auth0InMem s5 auth0 :=
        have ha0 : ∀ off : Nat, off < 24 → s5.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) = s3.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) := fun off hoff => by
          have hto : (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = ADDR_AUTH0.toNat + off := by
            simp only [ADDR_AUTH0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hmemBr,
            hmemCtr _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]; simp [ADDR_AUTH0, ADDR_CTRS]; fin_cases l <;> omega),
            hmem34 _ (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rw [hto]; rcases hrng with rfl | rfl <;> (simp [ADDR_AUTH0]; omega))]
        ⟨(ha0 0 (by decide)).trans hauth0_3.1, (ha0 8 (by decide)).trans hauth0_3.2.1, (ha0 16 (by decide)).trans hauth0_3.2.2⟩
      have hdig5 : WotsDigInMem s5 l (merkleWords ans).1 (merkleWords ans).2 := fun ch => by
        have hto : (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)).toNat = ADDR_WOTS_DIG.toNat + 8 * ch.val := by
          have := ch.isLt; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; fin_cases l <;> (simp [htL, htLLo, htLHi] at this; omega)
        rw [hmemBr, hmemCtr _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; rw [hto]
          simp [ADDR_WOTS_DIG, ADDR_CTRS]; fin_cases l <;> omega)]
        exact hdig4 ch
      refine (SimRun.of_steps_val gr (hstCtr.trans hstBr)).conseq
        (by simp only [hsSymCtrSt.res, hsSymL3Br.res]; omega) ?_
      rintro t' gr' c3 ⟨rfl, rfl, rfl⟩ _
      rw [hc2_eq]
      simp only [ExecCost.add, hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
        hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res, hsSymCtrSt.res, hsSymL3Br.res] at hst2 hcyc2 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        fun r hr => (hregBr r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
          ((hregCtr r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg24 r hr)),
        fun a ha => by
          rw [hmemBr,
            hmemCtr a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha _ (by simp)),
            hmem24 a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> exact ha _ (by simp))],
        ?_⟩
      rw [hgr2]
      exact ⟨hs5_pc, (hregBr .x20 (by decide)).trans ((hregCtr .x20 (by decide)).trans hs4_20),
        hctr_lt, hacc, hdig5, hauth0_5, (hmemBr _).trans hctr_mem5a⟩)).conseq
    (by simp only [hsSymAuth0St.res, hsSymTgt.res, hsSymDigCp0.res, hsSymDigCp1.res,
          hsSymDigCp2.res, hsSymDigCp3.res, hsSymGrInit.res]; omega)
    (fun _ _ _ h _ => h)

private theorem carryClear_l3_rv64 (x : Word) :
    (x >>> 12) <<< 12 = (carryClear (3 : Fin 4) (x, 0#59, ⟨0, by decide⟩)).1 := by
  unfold carryClear; dsimp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
    BitVec.getLsbD_not, htP]
  by_cases h12 : i < 12
  · have hmask : (BitVec.ofNat 64 (2 ^ 12 - 1)).getLsbD i = true := by interval_cases i <;> decide
    simp only [hi, h12, hmask, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
  · have hmask : (BitVec.ofNat 64 (2 ^ 12 - 1)).getLsbD i = false := by
      have : i < 64 := hi; interval_cases i <;> decide
    simp only [hi, h12, hmask, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and,
      show 12 + (i - 12) = i by omega]

private theorem hs_l3_auth_loop_spec (lf : Nat) (hlf : lf < 256) (l3Tbl : Nat → Nat → NodeM) :
    ∀ (rem k : Nat), k + rem = 8 → 0 < rem →
    ∀ (s : MachineState),
      s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 199) →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x25 = BitVec.ofNat 64 k →
      s.getReg .x26 = 8#64 →
      L3CacheInMem s l3Tbl →
      ∃ t st cyc, Steps signImage s st cyc t ∧
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 228) ∧
        st ≤ 30 * rem ∧ cyc ≤ 60 * rem ∧
        RegsPreserved [.x5, .x6, .x7, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * 178)] s t ∧
        (∀ j : Fin (htH (3 : Fin 4)), k ≤ j.val →
          let raw := l3Tbl j.val ((lf / 2 ^ j.val) ^^^ 1)
          let nd : NodeM := if j.val = 0 then carryClear (3 : Fin 4) raw
                            else if j.val = 7 then hmsgCarryClear raw
                            else raw
          NarrNodeM t (htAuthBase (3 : Fin 4) + j.val) nd) := by
  intro rem; induction rem with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro k hkr _ s hpc h18 h25 h26 hl3
    have hk8 : k < 8 := by omega
    have hk7 : k ≤ 7 := by omega
    have hsh_k : (BitVec.ofNat 64 k).toNat % 64 = k := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have hpow_div : (256#64 : Word) >>> k = BitVec.ofNat 64 (256 / 2 ^ k) := by
      interval_cases k <;> decide
    have hlf_div : BitVec.ofNat 64 lf >>> k = BitVec.ofNat 64 (lf / 2 ^ k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) (by omega)), Nat.shiftRight_eq_div_pow]
    have hlf_q_lt : lf / 2 ^ k < 256 / 2 ^ k := by
      have h256 : 256 / 2 ^ k = 2 ^ (8 - k) := by interval_cases k <;> decide
      rw [h256, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hlf
    have hidx_lt : (lf / 2 ^ k) ^^^ 1 < 256 / 2 ^ k := by
      have h256 : 256 / 2 ^ k = 2 ^ (8 - k) := by interval_cases k <;> decide
      rw [h256] at hlf_q_lt ⊢
      exact Nat.xor_lt_two_pow hlf_q_lt (by
        have h1 : 1 ≤ 8 - k := by omega
        exact lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h1))
    have hxor_eq : BitVec.ofNat 64 (lf / 2 ^ k) ^^^ 1#64 = BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1) := by
      apply BitVec.eq_of_toNat_eq
      have hqlt : lf / 2 ^ k < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
      have hxlt : (lf / 2 ^ k) ^^^ 1 < 2 ^ 64 := lt_trans hidx_lt (lt_of_le_of_lt (Nat.div_le_self ..) (by decide))
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hqlt, show (1#64 : Word).toNat = 1 from rfl,
        bv_ofNat_toNat_of_lt hxlt]
    set slot := 256 / 2 ^ k + ((lf / 2 ^ k) ^^^ 1) with hslot_def
    have hslot_lt : slot < 512 := by
      have : 256 / 2 ^ k ≤ 256 := Nat.div_le_self ..
      omega
    have haddr_l3 : ∀ off : Nat, off < 24 →
        ((BitVec.ofNat 64 (256 / 2 ^ k) + BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) <<< 5) +
          BitVec.ofNat 64 (0xc000 + off) = ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot + off) := fun off hoff => by
      apply BitVec.eq_of_toNat_eq
      rw [bv_ofNat_add, ← hslot_def]
      have hs5 : (BitVec.ofNat 64 slot <<< 5).toNat = 32 * slot := by
        rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]; omega
      simp only [ADDR_L3_TREE, BitVec.toNat_add, hs5, BitVec.toNat_ofNat]; omega
    have haddr_l3_0 : ((BitVec.ofNat 64 (256 / 2 ^ k) + BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) <<< 5) + 0xc000#64 =
        ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot) := by simpa using haddr_l3 0 (by decide)
    have haddr_l3_8 : ((BitVec.ofNat 64 (256 / 2 ^ k) + BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) <<< 5) + 49160#64 =
        ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot + 8) := by simpa using haddr_l3 8 (by decide)
    have haddr_l3_16 : ((BitVec.ofNat 64 (256 / 2 ^ k) + BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) <<< 5) + 49168#64 =
        ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot + 16) := by simpa using haddr_l3 16 (by decide)
    have hl3_node := hl3 k hk7 ((lf / 2 ^ k) ^^^ 1) hidx_lt
    set raw := l3Tbl k ((lf / 2 ^ k) ^^^ 1) with hraw_def
    -- 1. `[199..210]` load `raw` from `ADDR_L3_TREE[slot]` into `(t3, t4, t5)`
    have hstLd := symRun_reloc hsSymL3ALoad hsIndepL3ALoad (hsSub 199 12 hsBlkL3ALoad rfl (by decide)) s hpc
      (by simp only [Result.obligs, hsSymL3ALoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            h18, h25, hsh_k, hpow_div, hlf_div, hxor_eq,
            show (5#64 : Word).toNat % 64 = 5 from rfl, haddr_l3_0, haddr_l3_8, haddr_l3_16, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_L3_TREE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set s1 := hsSymL3ALoad.res.st.toState s (hsSymL3ALoad.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 199)) - 0x1000#64)) with hs1
    have hregLd : RegsPreserved [.x5, .x6, .x28, .x29, .x30] s s1 := SymState.regsPreserved (by decide) s _
    have hmemLd : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilL3ALoad s _
    have hs1_28 : s1.getReg .x28 = raw.1 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hsSymL3ALoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h25, hsh_k,
        hpow_div, hlf_div, hxor_eq, show (5#64 : Word).toNat % 64 = 5 from rfl, haddr_l3_0, BitVec.add_zero]
      exact hl3_node.1
    have hs1_29 : s1.getReg .x29 = raw.2.1.zeroExtend 64 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hsSymL3ALoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h25, hsh_k,
        hpow_div, hlf_div, hxor_eq, show (5#64 : Word).toNat % 64 = 5 from rfl, haddr_l3_8]
      exact hl3_node.2.1
    have hs1_30 : s1.getReg .x30 = quint64 raw.2.2 := by
      rw [hs1, SymState.toState_getReg]
      simp only [hsSymL3ALoad.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h18, h25, hsh_k,
        hpow_div, hlf_div, hxor_eq, show (5#64 : Word).toNat % 64 = 5 from rfl, haddr_l3_16]
      exact hl3_node.2.2
    -- 2. Transform `t3` for `k = 0` (`carryClear`) or `k = 7` (`hmsgCarryClear`) -> arrive at `[219]`
    set nd : NodeM := if k = 0 then carryClear (3 : Fin 4) raw
                      else if k = 7 then hmsgCarryClear raw
                      else raw with hnd_def
    have htrans : ∃ s2 stT cycT, Steps signImage s1 stT cycT s2 ∧
        s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 219) ∧
        stT ≤ 6 ∧ cycT ≤ 35 ∧
        s2.getReg .x28 = nd.1 ∧ s2.getReg .x29 = nd.2.1.zeroExtend 64 ∧ s2.getReg .x30 = quint64 nd.2.2 ∧
        RegsPreserved [.x7, .x28] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 211) := by
          rw [hs1, SymState.toState_pc]; simp only [hsSymL3ALoad.res, E.eval, CmpOp.eval, h25]; decide
        have hstC0 := symRun_reloc hsSymL3AClr0 hsIndepL3AClr0 (hsSub 211 3 hsBlkL3AClr0 rfl (by decide)) s1 hs1_pc
          (by simp [Result.obligs, hsSymL3AClr0.res, Oblig.all])
        set s2 := hsSymL3AClr0.res.st.toState s1 (hsSymL3AClr0.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 211)) - 0x1000#64)) with hs2
        have hregC0 : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
        have hcc : (raw.1 >>> 12) <<< 12 = (carryClear (3 : Fin 4) raw).1 := by
          simpa [carryClear] using carryClear_l3_rv64 raw.1
        refine ⟨s2, _, _, hstC0,
          by rw [hs2, SymState.toState_pc]; simp only [hsSymL3AClr0.res, E.eval]; decide,
          by simp [hsSymL3AClr0.res], by simp [hsSymL3AClr0.res],
          by rw [hs2, SymState.toState_getReg]
             simp only [hsSymL3AClr0.res, RegFile.get, E.eval, BinOp.eval, hs1_28,
               show (12#64 : Word).toNat % 64 = 12 from rfl, hnd_def, ↓reduceIte]
             exact hcc,
          by rw [hregC0 .x29 (by decide), hs1_29]; simp [hnd_def, carryClear],
          by rw [hregC0 .x30 (by decide), hs1_30]; simp [hnd_def, carryClear],
          fun r hr => hregC0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
          SymState.memEq_of_nil hsMemNilL3AClr0 s1 _⟩
      · have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 214) := by
          rw [hs1, SymState.toState_pc]
          simp only [hsSymL3ALoad.res, E.eval, CmpOp.eval, h25]
          interval_cases k <;> (try contradiction) <;> decide
        have hstC7 := symRun_reloc hsSymL3AChk7 hsIndepL3AChk7 (hsSub 214 2 hsBlkL3AChk7 rfl (by decide)) s1 hs1_pc
          (by simp [Result.obligs, hsSymL3AChk7.res, Oblig.all])
        set s1b := hsSymL3AChk7.res.st.toState s1 (hsSymL3AChk7.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 214)) - 0x1000#64)) with hs1b
        have hregC7 : RegsPreserved [.x7] s1 s1b := SymState.regsPreserved (by decide) s1 _
        have hmemC7 : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilL3AChk7 s1 _
        by_cases hk7eq : k = 7
        · subst hk7eq
          have hs1b_pc : s1b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 216) := by
            rw [hs1b, SymState.toState_pc]
            simp only [hsSymL3AChk7.res, E.eval, CmpOp.eval, (hregLd .x25 (by decide)).trans h25]; decide
          have hstD7 := symRun_reloc hsSymL3ADiv7 hsIndepL3ADiv7 (hsSub 216 3 hsBlkL3ADiv7 rfl (by decide)) s1b hs1b_pc
            (by simp [Result.obligs, hsSymL3ADiv7.res, Oblig.all])
          set s2 := hsSymL3ADiv7.res.st.toState s1b (hsSymL3ADiv7.res.pc.eval s1b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 216)) - 0x1000#64)) with hs2
          have hregD7 : RegsPreserved [.x7, .x28] s1b s2 := SymState.regsPreserved (by decide) s1b _
          have hmemD7 : ∀ a, s2.getMem a = s1b.getMem a := SymState.memEq_of_nil hsMemNilL3ADiv7 s1b _
          have hdiv_eq : rv64_divu raw.1 122238#64 = BitVec.ofNat 64 (raw.1.toNat / HMSG_T_MSG) := by
            apply BitVec.eq_of_toNat_eq
            rw [rv64_divu_toNat raw.1 122238#64 (by decide)]
            have hlt : raw.1.toNat / HMSG_T_MSG < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self ..) raw.1.isLt
            rw [bv_ofNat_toNat_of_lt hlt]; rfl
          refine ⟨s2, _, _, hstC7.trans hstD7,
            by rw [hs2, SymState.toState_pc]; simp only [hsSymL3ADiv7.res, E.eval]; decide,
            by simp [hsSymL3AChk7.res, hsSymL3ADiv7.res], by simp [hsSymL3AChk7.res, hsSymL3ADiv7.res],
            by rw [hs2, SymState.toState_getReg]
               simp only [hsSymL3ADiv7.res, RegFile.get, E.eval, BinOp.eval, (hregC7 .x28 (by decide)).trans hs1_28,
                 hnd_def, hmsgCarryClear]
               simpa using hdiv_eq,
            by rw [hregD7 .x29 (by decide), hregC7 .x29 (by decide), hs1_29]; simp [hnd_def, hmsgCarryClear],
            by rw [hregD7 .x30 (by decide), hregC7 .x30 (by decide), hs1_30]; simp [hnd_def, hmsgCarryClear],
            fun r hr => (hregD7 r hr).trans (hregC7 r (fun hm => hr (reg_mem_of_subset rfl hm))),
            fun a => (hmemD7 a).trans (hmemC7 a)⟩
        · have hs1b_pc : s1b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 219) := by
            rw [hs1b, SymState.toState_pc]
            simp only [hsSymL3AChk7.res, E.eval, CmpOp.eval, (hregLd .x25 (by decide)).trans h25]
            interval_cases k <;> (try contradiction) <;> decide
          refine ⟨s1b, _, _, hstC7, hs1b_pc,
            by simp [hsSymL3AChk7.res], by simp [hsSymL3AChk7.res],
            by rw [hregC7 .x28 (by decide), hs1_28]; simp [hnd_def, hk0, hk7eq],
            by rw [hregC7 .x29 (by decide), hs1_29]; simp [hnd_def, hk0, hk7eq],
            by rw [hregC7 .x30 (by decide), hs1_30]; simp [hnd_def, hk0, hk7eq],
            fun r hr => hregC7 r (fun hm => hr (reg_mem_of_subset rfl hm)), hmemC7⟩
    obtain ⟨s2, stT, cycT, hstT, hs2_pc, hstT_le, hcycT_le, hs2_28, hs2_29, hs2_30, hregT, hmemT⟩ := htrans
    have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 k := (hregT .x25 (by decide)).trans ((hregLd .x25 (by decide)).trans h25)
    have hs2_26 : s2.getReg .x26 = 8#64 := (hregT .x26 (by decide)).trans ((hregLd .x26 (by decide)).trans h26)
    have hnarr_addr_0 : ((BitVec.ofNat 64 k + 170#64) <<< 5) + 0x2000#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k)) := by interval_cases k <;> decide
    have hnarr_addr_8 : ((BitVec.ofNat 64 k + 170#64) <<< 5) + 8200#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 8) := by interval_cases k <;> decide
    have hnarr_addr_16 : ((BitVec.ofNat 64 k + 170#64) <<< 5) + 8208#64 =
        ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 16) := by interval_cases k <;> decide
    -- 3. `[219..227]` store `nd` to `NARR[170 + k]`, increment `s9`, loop
    have hstSt := symRun_reloc hsSymL3AStore hsIndepL3AStore (hsSub 219 9 hsBlkL3AStore rfl (by decide)) s2 hs2_pc
      (by simp only [Result.obligs, hsSymL3AStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs2_25, show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr_0, hnarr_addr_8, hnarr_addr_16, BitVec.add_zero]
          interval_cases k <;> decide)
    set s3 := hsSymL3AStore.res.st.toState s2 (hsSymL3AStore.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 219)) - 0x1000#64)) with hs3
    have hregSt : RegsPreserved [.x5, .x6, .x25] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hmemSt : MemEqOutside [(ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * (170 + k + 1))] s2 s3 := by
      rw [hs3]; apply SymState.memEqOutside s2 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * (170 + k + 1)) (by simp)
      simp only [hsSymL3AStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        intro heq
        simp only [Addr.eval, E.eval, BinOp.eval, hs2_25, show (5#64 : Word).toNat % 64 = 5 from rfl,
          hnarr_addr_0, hnarr_addr_8, hnarr_addr_16, BitVec.add_zero] at heq
        have hto := congrArg BitVec.toNat heq
        simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
    have hs3_narr : NarrNodeM s3 (170 + k) nd := by
      have hne1 : ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 16) := by
        interval_cases k <;> decide
      have hne2 : ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 8) := by
        interval_cases k <;> decide
      have hne3 : ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (170 + k) + 16) := by
        interval_cases k <;> decide
      refine ⟨?_, ?_, ?_⟩
      · rw [hs3, SymState.toState_getMem]
        simp only [hsSymL3AStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr_0, hnarr_addr_8, hnarr_addr_16, BitVec.add_zero,
          hne1, hne2, ↓reduceIte, hs2_28]
      · rw [hs3, SymState.toState_getMem]
        simp only [hsSymL3AStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr_0, hnarr_addr_8, hnarr_addr_16,
          hne3, ↓reduceIte, hs2_29]
      · rw [hs3, SymState.toState_getMem]
        simp only [hsSymL3AStore.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2_25,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnarr_addr_0, hnarr_addr_8, hnarr_addr_16,
          ↓reduceIte, hs2_30]
    have hreg03 : RegsPreserved [.x5, .x6, .x7, .x25, .x28, .x29, .x30] s s3 := fun r hr => by
      rw [hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregT r (fun hm => hr (reg_mem_of_subset rfl hm)),
        hregLd r (fun hm => hr (reg_mem_of_subset rfl hm))]
    have hmem03 : MemEqOutside [(ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * (170 + k + 1))] s s3 := fun a ha =>
      (hmemSt a ha).trans ((hmemT a).trans (hmemLd a))
    cases m with
    | zero =>
      have hk7eq : k = 7 := by omega
      have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 228) := by
        rw [hs3, SymState.toState_pc]
        simp only [hsSymL3AStore.res, E.eval, BinOp.eval, CmpOp.eval, hs2_25, hs2_26, hk7eq]; decide
      refine ⟨s3, _, _, (hstLd.trans hstT).trans hstSt, hs3_pc,
        by simp only [hsSymL3ALoad.res, hsSymL3AStore.res]; omega,
        by simp only [hsSymL3ALoad.res, hsSymL3AStore.res]; omega,
        hreg03,
        hmem03.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * 178) (by simp)
          omega),
        fun j hj => by
          have hj7 : j.val = k := by have := j.isLt; simp [htH] at this; omega
          simpa [htAuthBase, hj7, hnd_def, hraw_def] using hs3_narr⟩
    | succ m' =>
      have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 199) := by
        rw [hs3, SymState.toState_pc]
        simp only [hsSymL3AStore.res, E.eval, BinOp.eval, CmpOp.eval, hs2_25, hs2_26]
        have hklt7 : k < 7 := by omega
        interval_cases k <;> decide
      have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 (k + 1) := by
        rw [hs3, SymState.toState_getReg]
        simp only [hsSymL3AStore.res, RegFile.get, E.eval, BinOp.eval, hs2_25]
        rw [bv_ofNat_add]
      have hl3_3 : L3CacheInMem s3 l3Tbl := hl3.of_memEqOutside hmem03 (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
      obtain ⟨t, stR, cycR, hstR, ht_pc, hstR_le, hcycR_le, hregR, hmemR, ht_narr⟩ :=
        ih (k + 1) (by omega) (by omega) s3 hs3_pc ((hreg03 .x18 (by decide)).trans h18) hs3_25
          ((hreg03 .x26 (by decide)).trans h26) hl3_3
      refine ⟨t, _, _, ((hstLd.trans hstT).trans hstSt).trans hstR, ht_pc,
        by simp only [hsSymL3ALoad.res, hsSymL3AStore.res]; omega,
        by simp only [hsSymL3ALoad.res, hsSymL3AStore.res]; omega,
        fun r hr => (hregR r hr).trans (hreg03 r hr),
        fun a ha => by
          have h0 := ha (ADDR_NARR.toNat + 32 * (170 + k), ADDR_NARR.toNat + 32 * 178) (by simp)
          rw [hmemR a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
            hmem03 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega)],
        fun j hj => by
          by_cases hjk : j.val = k
          · have hpres := hs_narrM_pres (idx := 170 + k) (v := nd) hs3_narr hmemR (by omega) (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng; right; omega)
            simpa [htAuthBase, hjk, hnd_def, hraw_def] using hpres
          · exact ht_narr j (by omega)⟩

/-! ### Section 4: Single-Layer Specs `ht_layer_spec` (`l < 3`) & `ht_layer3_spec` (`l = 3`) -/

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

private def hsLayer3MaxSteps : Nat :=
  230 * htCtrCap (3 : Fin 4) + wotsLeafSteps (3 : Fin 4) + 500

private def hsLayer3MaxCycles : Nat :=
  830 * htCtrCap (3 : Fin 4) + wotsLeafCycles (3 : Fin 4) + 1000

private theorem ht_layer_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) (l : Fin 4)
    (hl3 : l.val < 3) (claim : BitVec 256) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15))
    (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimAt s claim)
    (hsk : SkSeedAt s skSeed)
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
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧ t.getReg .x10 = 1#64
        | some (ls, rt) =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l ∧
            ClaimAt t rt) := by
  set lf := htLeafIdx pos l with hlf_def
  set ta := htTreeAddr pos l with hta_def
  have hh_le10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hlf_pow : lf < 2 ^ htH l := Nat.mod_lt _ (by positivity)
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf_pow (Nat.pow_le_pow_right (by decide) hh_le10)
  have hlf_xor : lf ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) hlf1024 (by decide)
  have hta_lt : ta.toNat < 2 ^ 40 := htTreeAddr_toNat_lt pos hpos l
  have hhtBase : (BitVec.ofNat 64 l.val <<< 7) + 0xfffcb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    fin_cases l <;> decide
  have hhtBase' : 0xfffcb0#64 + (BitVec.ofNat 64 l.val <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
    rw [BitVec.add_comm]; exact hhtBase
  have hht96 : (BitVec.ofNat 64 l.val <<< 7) + 0xfffd10#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12) := by
    fin_cases l <;> decide
  have hht8 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 8#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hmem_h : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val)) = BitVec.ofNat 64 (htH l) := by
    simpa [htParamField] using hro.htParam l ⟨0, by decide⟩
  have hmem_sh : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 12)) = BitVec.ofNat 64 (htShift l) := by
    simpa [htParamField] using hro.htParam l ⟨12, by decide⟩
  -- 1. `[15..32]` layer header (`s0 ≠ 3` -> `[33]`) + `[33..36]` args + `[37]` JAL `wots_leaf_sign` + `[38]` `j [47]`
  have hstHdr := symRun_reloc hsSymLHdr hsIndepLHdr (hsSub 15 18 hsBlkLHdr rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase', hht96, BitVec.add_zero]
        fin_cases l <;> decide)
  set s1 := hsSymLHdr.res.st.toState s (hsSymLHdr.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 33) := by
    rw [hs1, SymState.toState_pc]; simp only [hsSymLHdr.res, E.eval, CmpOp.eval, h8]
    fin_cases l <;> (try simp at hl3; try omega) <;> decide
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x19, .x27, .x28, .x29] s s1 :=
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
  have hstArgs := symRun_reloc hsSymL02AuthCall hsIndepL02AuthCall (hsSub 33 4 hsBlkL02AuthCall rfl (by decide)) s1 hs1_pc
    (by simp [Result.obligs, hsSymL02AuthCall.res, Oblig.all])
  set s1b := hsSymL02AuthCall.res.st.toState s1 (hsSymL02AuthCall.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs1b
  have hs1b_pc : s1b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 37) := by rw [hs1b, SymState.toState_pc]; simp only [hsSymL02AuthCall.res, E.eval]; decide
  have hregArgs : RegsPreserved [.x10, .x11, .x12, .x13] s1 s1b := SymState.regsPreserved (by decide) s1 _
  have hmemArgs : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilL02AuthCall s1 _
  have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  have hfjWL : fetch signImage s1b = some (.base (.JAL .x1 (-1092#21))) := by
    rw [CodeAt.fetch_at codeAt_SG_ht_sign 37 0xbbdff0ef#32 rfl s1b hs1b_pc]; rfl
  have hstJWL := Steps.of_jal_ra hfjWL
  set s1a := (s1b.setReg .x1 (s1b.pc + 4#64)).setPC (s1b.pc + signExtend21 (-1092#21)) with hs1a
  have hwl := wotsLeafSign_spec skSeed l (lf ^^^ 1) hlf_xor ta hta_lt false (fun _ => 0) (fun h => by cases h) s1a
    (by change s1b.pc + _ = _; rw [hs1b_pc]; decide)
    (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hregArgs .x2 (by decide), hregHdr .x2 (by decide), hsp])
    (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1b, SymState.toState_getReg]
        simp [hsSymL02AuthCall.res, RegFile.get, E.eval, (hregHdr .x8 (by decide)).trans h8])
    (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1b, SymState.toState_getReg]
        simp only [hsSymL02AuthCall.res, RegFile.get, E.eval, BinOp.eval, hs1_18, hxor1])
    (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1b, SymState.toState_getReg]
        simp [hsSymL02AuthCall.res, RegFile.get, E.eval, hs1_19])
    (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1b, SymState.toState_getReg]
        simp [hsSymL02AuthCall.res, RegFile.get, E.eval])
    (hsk.of_memEqOutside (ranges := []) (fun a _ => by rw [hs1a, jal_getMem, hmemArgs, hmemHdr]) (fun _ h => by cases h))
    (hro.of_getMem_eq fun a _ => by rw [hs1a, jal_getMem, hmemArgs, hmemHdr])
    (fun h => by cases h)
  unfold htSignLayerIdeal
  have hstep : SimRun signImage s
      (wotsLeafSignIdeal skSeed l (lf ^^^ 1) ta false (fun _ => 0) >>= fun auth0Res =>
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
            some (({ wots := tr.1, auth := tr.2.1, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l), tr.2.2)))
      (((hsSymLHdr.res.steps + hsSymL02AuthCall.res.steps + 1) + wotsLeafSteps l) +
        (55 + 230 * htCtrCap l + (5 + htTreeSteps l)))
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
        | none => t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧ t.getReg .x10 = 1#64
        | some (ls, rt) =>
            t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) ∧
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap l ∧
            ClaimAt t rt) :=
    SimRun.bind_flat (SimRun.steps_then ((hstHdr.trans hstArgs).trans hstJWL) hwl)
      (m₂ := 55 + 230 * htCtrCap l + (5 + htTreeSteps l)) (fun s2a auth0Res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2a_pc, hs2a_sp, hs2a_10, hs2a_11, hs2a_12, _, hregWL, hmemWL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      set auth0 := auth0Res.1 with hauth0_def
      have hs2a_pc' : s2a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 38) := by rw [hs2a_pc, hs1a, jal_getReg_x1, hs1b_pc]; decide
      have hstJ47 := symRun_reloc hsSymL02AuthJmp hsIndepL02AuthJmp (hsSub 38 1 hsBlkL02AuthJmp rfl (by decide)) s2a hs2a_pc'
        (by simp [Result.obligs, hsSymL02AuthJmp.res, Oblig.all])
      set s2 := hsSymL02AuthJmp.res.st.toState s2a (hsSymL02AuthJmp.res.pc.eval s2a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 38)) - 0x1000#64)) with hs2
      have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 47) := by rw [hs2, SymState.toState_pc]; simp only [hsSymL02AuthJmp.res, E.eval]; decide
      have hregJ47 : RegsPreserved [] s2a s2 := SymState.regsPreserved (by decide) s2a _
      have hmemJ47 : ∀ a, s2.getMem a = s2a.getMem a := SymState.memEq_of_nil hsMemNilL02AuthJmp s2a _
      have hreg02 : RegsPreserved hsLayerClob s s2 := fun r hr => by
        rw [hregJ47 r (by simp), hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hs1a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregArgs r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm))]
      have hmem02 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s2 := fun a ha => by
        rw [hmemJ47, hmemWL a (fun rng hrng => by unfold wotsLeafSignMemRanges wotsLeafSignMemRangesAt at hrng; simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrng; exact ha rng hrng),
          hs1a, jal_getMem, hmemArgs, hmemHdr]
      have hro2 : RodataAt s2 := hro.of_memEqOutside hmem02 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have hclaim2 : ClaimAt s2 claim :=
        have hcl : ∀ off : Nat, off < 32 → s2.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
          hmem02 _ (fun rng hrng => by
            have hto : (ADDR_CLAIM + BitVec.ofNat 64 off).toNat = 0x1080 + off := by
              simp only [ADDR_CLAIM, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> (simp only [WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
        ⟨(hcl 0 (by decide)).trans hclaim.1, (hcl 8 (by decide)).trans hclaim.2.1,
         (hcl 16 (by decide)).trans hclaim.2.2.1, (hcl 24 (by decide)).trans hclaim.2.2.2⟩
      have hs2_sp : s2.getReg .x2 = HS_SP_FRAME := (hregJ47 .x2 (by simp)).trans hs2a_sp
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 l.val := (hreg02 .x8 (by decide)).trans h8
      have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := by
        rw [hregJ47 .x9 (by simp), hregWL .x9 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregArgs .x9 (by decide), hs1_9]
      have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 lf := by
        rw [hregJ47 .x18 (by simp), hregWL .x18 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregArgs .x18 (by decide), hs1_18]
      have hs2_19 : s2.getReg .x19 = ta := by
        rw [hregJ47 .x19 (by simp), hregWL .x19 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregArgs .x19 (by decide), hs1_19]
      have hs2_27 : s2.getReg .x27 = BitVec.ofNat 64 (htH l) := by
        rw [hregJ47 .x27 (by simp), hregWL .x27 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregArgs .x27 (by decide), hs1_27]
      -- 2. `[47..102]` shared grind + store `ctr` + branch (`l < 3` -> `[103]`)
      have hgc := ht_grind_and_ctr_spec l lf hlf1024 ta claim auth0 s2 hs2_pc hs2_8 hs2_9 hs2_18 hs2_19
        ((hregJ47 .x10 (by simp)).trans hs2a_10) ((hregJ47 .x11 (by simp)).trans hs2a_11)
        ((hregJ47 .x12 (by simp)).trans hs2a_12) hclaim2 hro2
      refine (SimRun.bind_flat (SimRun.steps_then hstJ47 hgc) (m₂ := 5 + htTreeSteps l) (fun s4 gr c2 hP2 _ => by
        obtain ⟨c2', ⟨hgr_pos, hgr_le, hblk2, hcal2, hst2, hcyc2, hreg24, hmem24, hgr_match⟩, _, hc2_eq⟩ := hP2
        have hreg04 : RegsPreserved hsLayerClob s s4 := fun r hr =>
          (hreg24 r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg02 r hr)
        have hmem04 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1780),
            (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
            (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)),
            (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s4 := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hW := ha (0x1500, 0x1780) (by simp)
          have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
          have hCT := ha (ADDR_CTRS.toNat + 8 * l.val, ADDR_CTRS.toNat + 8 * (l.val + 1)) (by simp)
          have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
          rw [hmem24 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl; exact hH; omega; exact hA; exact hCT),
            hmem02 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl; exact hH; omega; exact hS)]
        cases hgr2 : gr.2 with
        | none =>
          rw [hgr2] at hgr_match
          refine (SimRun.of_steps_val (wotsLeafBlocks l + gr.1, gr.1, none) (Steps.refl s4)).conseq (Nat.zero_le _) ?_
          rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq, hc2_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymL02AuthCall.res, hsSymL02AuthJmp.res,
            hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 ⊢
          refine ⟨(hreg24 .x2 (by decide)).trans hs2_sp, (hreg24 .x8 (by decide)).trans hs2_8,
            by omega, by omega, by omega, by omega, hreg04,
            hmem04.mono (fun a ha rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl <;> exact ha _ (by unfold hsLayerMemRanges; simp)),
            hgr_match⟩
        | some pair =>
          rcases pair with ⟨ctr, ans⟩
          rw [hgr2] at hgr_match
          obtain ⟨hs4_pc, _, hctr_lt, hacc, hdig4, hauth0_4, hctr_mem4⟩ := hgr_match
          have hs4_pc' : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 103) := by
            rw [hs4_pc, if_neg (by omega)]
          have hs4_9 : s4.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) :=
            (hreg24 .x9 (by decide)).trans hs2_9
          -- 3. `[103..104]` `s4 = 0; s5 = htN l` + `[105..189]` `ht_tree_spec` -> `[190]`
          have hstTrI := symRun_reloc hsSymTreeInit hsIndepTreeInit (hsSub 103 2 hsBlkTreeInit rfl (by decide)) s4 hs4_pc'
            (by simp only [Result.obligs, hsSymTreeInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs4_9, hht8]
                fin_cases l <;> decide)
          set s5 := hsSymTreeInit.res.st.toState s4 (hsSymTreeInit.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 103)) - 0x1000#64)) with hs5
          have hs5_pc : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 105) := by rw [hs5, SymState.toState_pc]; simp only [hsSymTreeInit.res, E.eval]; decide
          have hregTrI : RegsPreserved [.x20, .x21] s4 s5 := SymState.regsPreserved (by decide) s4 _
          have hmemTrI : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilTreeInit s4 _
          have hro4 : RodataAt s4 := hro2.of_memEqOutside hmem24 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> (fin_cases l <;> decide))
          have hro5 : RodataAt s5 := hro4.of_getMem_eq fun a _ => hmemTrI a
          have hsk5 : SkSeedAt s5 skSeed :=
            (hsk.of_memEqOutside hmem04 (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (fin_cases l <;> decide))).of_memEqOutside
              (ranges := []) (fun a _ => hmemTrI a) (fun _ h => by cases h)
          have hauth0_5 : Auth0InMem s5 auth0 :=
            ⟨(hmemTrI _).trans hauth0_4.1, (hmemTrI _).trans hauth0_4.2.1, (hmemTrI _).trans hauth0_4.2.2⟩
          have hdig5 : ∀ ch : Fin (htL l), s5.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) =
              BitVec.ofNat 64 (extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch) := fun ch =>
            (hmemTrI _).trans (hdig4 ch)
          have hval : wotsValidC l (merkleWords ans).1 (merkleWords ans).2 = true := by
            unfold wotsAcceptAns wotsAcceptC at hacc; exact (Bool.and_eq_true _ _ |>.mp hacc).1
          have htr := ht_tree_spec skSeed l lf hlf_pow ta hta_lt auth0
            (fun ch => extractDigitC l (merkleWords ans).1 (merkleWords ans).2 ch)
            (fun ch => extractDigitC_le_max l _ _ hval ch) s5 hs5_pc
            ((hregTrI .x2 (by decide)).trans ((hreg24 .x2 (by decide)).trans hs2_sp))
            ((hregTrI .x8 (by decide)).trans ((hreg24 .x8 (by decide)).trans hs2_8))
            ((hregTrI .x9 (by decide)).trans hs4_9)
            ((hregTrI .x18 (by decide)).trans ((hreg24 .x18 (by decide)).trans hs2_18))
            ((hregTrI .x19 (by decide)).trans ((hreg24 .x19 (by decide)).trans hs2_19))
            (by rw [hs5, SymState.toState_getReg]; simp [hsSymTreeInit.res, RegFile.get, E.eval])
            (by rw [hs5, SymState.toState_getReg]; simp only [hsSymTreeInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs4_9, hht8]
                simpa [htParamField] using hro4.htParam l ⟨1, by decide⟩)
            ((hregTrI .x27 (by decide)).trans ((hreg24 .x27 (by decide)).trans hs2_27))
            hsk5 hro5 hauth0_5 hdig5
          refine (SimRun.bind_pure (fun tr : (Fin (htL l) → NodeC) × (Fin (htH l) → NodeM) × BitVec 256 =>
              (htLayerDetBlocks l + gr.1, gr.1,
               some (({ wots := tr.1, auth := tr.2.1, ctr := BitVec.ofNat (htCtrBits l) ctr } : HtLayerSig l), tr.2.2)))
            (SimRun.steps_then hstTrI htr)).conseq
            (by simp only [hsSymTreeInit.res]; omega) ?_
          rintro t' out' c3 ⟨tr, ⟨c3', ⟨ht_pc, ht_sp, ht_wots, ht_auth, ht_claim, hreg5t, hmem5t, hc3_st, hc3_cyc, hc3_blk, hc3_cal⟩, _, hc3_eq⟩, rfl⟩ _
          have hctr_bv : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt (htCtrCap_le_powBits l))]
          have hctr_mem_t : t'.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 ctr := by
            rw [hmem5t _ (fun rng hrng => by
              unfold htTreeMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (simp only [ADDR_CTRS, ADDR_NARR, ADDR_CLAIM, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; fin_cases l <;> omega)),
              hmemTrI, hctr_mem4]
          rw [hc1_eq, hc2_eq, hc3_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymL02AuthCall.res, hsSymL02AuthJmp.res,
            hsSymTreeInit.res, htLayerDetBlocks, hsLayerMaxSteps, hsLayerMaxCycles] at hc1_st hc1_cyc hst2 hcyc2 hc3_st hc3_cyc ⊢
          refine ⟨ht_sp,
            (hreg5t .x8 (by decide)).trans ((hregTrI .x8 (by decide)).trans ((hreg24 .x8 (by decide)).trans hs2_8)),
            by omega, by omega, by omega, by omega,
            fun r hr => (hreg5t r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
              ((hregTrI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg04 r hr)),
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
                hmem04 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> assumption)],
            ht_pc, ht_wots, ht_auth, by rw [hctr_bv]; exact hctr_mem_t, by rw [hctr_bv]; exact hctr_lt, ht_claim⟩)).conseq
        (by simp only [hsSymL02AuthJmp.res]; omega) (fun _ _ _ h _ => h))
  exact hstep.conseq (by simp only [hsSymLHdr.res, hsSymL02AuthCall.res, hsLayerMaxSteps]; omega) (fun _ _ _ h _ => h)

/-- Layer-3 cached signing (`[15..32]` -> `[39..102]` -> `[192..228]` -> `[229]`). -/
private theorem ht_layer3_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS)
    (claim : BitVec 256) (l3Tbl : Nat → Nat → NodeM) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15))
    (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = 3#64)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimAt s claim)
    (hsk : SkSeedAt s skSeed)
    (hro : RodataAt s)
    (hl3 : L3CacheInMem s l3Tbl) :
    SimRun signImage s
      (htSignLayer3Ideal skSeed pos claim l3Tbl)
      hsLayer3MaxSteps
      (fun t out c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayer3MaxSteps ∧
        c.cycles ≤ hsLayer3MaxCycles ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges (3 : Fin 4)) s t ∧
        match out.2.2 with
        | none => True
        | some ls =>
            (∀ ch : Fin (htL (3 : Fin 4)), NarrNodeC t (htWotsBase (3 : Fin 4) + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH (3 : Fin 4)), NarrNodeM t (htAuthBase (3 : Fin 4) + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap (3 : Fin 4) ∧
            (ls.auth authTop7).1.toNat < HMSG_Q_MSG_CAP) := by
  set lf := htLeafIdx pos (3 : Fin 4) with hlf_def
  have hlf256 : lf < 256 := Nat.mod_lt _ (by decide)
  have hlf1024 : lf < 1024 := by omega
  have hlf_xor : lf ^^^ 1 < 256 := Nat.xor_lt_two_pow (n := 8) hlf256 (by decide)
  have hta0 : htTreeAddr pos (3 : Fin 4) = 0#64 := htTreeAddr_top_zero pos hpos
  have hhtBase : ((3#64 : Word) <<< 7) + 0xfffcb0#64 = DATA_BASE + BitVec.ofNat 64 (128 * 3) := by decide
  have hhtBase' : 0xfffcb0#64 + ((3#64 : Word) <<< 7) = DATA_BASE + BitVec.ofNat 64 (128 * 3) := by decide
  have hht96 : ((3#64 : Word) <<< 7) + 0xfffd10#64 = DATA_BASE + BitVec.ofNat 64 (128 * 3 + 8 * 12) := by decide
  have hmem_h : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * 3)) = BitVec.ofNat 64 (htH (3 : Fin 4)) := by
    simpa [htParamField] using hro.htParam (3 : Fin 4) ⟨0, by decide⟩
  have hmem_sh : s.getMem (DATA_BASE + BitVec.ofNat 64 (128 * 3 + 8 * 12)) = BitVec.ofNat 64 (htShift (3 : Fin 4)) := by
    simpa [htParamField] using hro.htParam (3 : Fin 4) ⟨12, by decide⟩
  -- 1. `[15..32]` layer header (`s0 = 3` -> `[39]`)
  have hstHdr := symRun_reloc hsSymLHdr hsIndepLHdr (hsSub 15 18 hsBlkLHdr rfl (by decide)) s hpc
    (by simp only [Result.obligs, hsSymLHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase', hht96, BitVec.add_zero]; decide)
  set s1 := hsSymLHdr.res.st.toState s (hsSymLHdr.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 15)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 39) := by
    rw [hs1, SymState.toState_pc]; simp only [hsSymLHdr.res, E.eval, CmpOp.eval, h8]; decide
  have hregHdr : RegsPreserved [.x5, .x6, .x7, .x9, .x18, .x19, .x27, .x28, .x29] s s1 :=
    SymState.regsPreserved (by decide) s _
  have hmemHdr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilLHdr s _
  have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * 3) := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl, hhtBase, hhtBase']
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      show (BitVec.ofNat 64 (htShift (3 : Fin 4))).toNat % 64 = htShift (3 : Fin 4) from rfl,
      show (BitVec.ofNat 64 (htH (3 : Fin 4))).toNat % 64 = htH (3 : Fin 4) from rfl]
    exact htLeafIdx_rv64 pos hpos (3 : Fin 4)
  have hs1_19 : s1.getReg .x19 = 0#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [hsSymLHdr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h8, show (7#64 : Word).toNat % 64 = 7 from rfl,
      hhtBase, hhtBase', hht96, BitVec.add_zero, hmem_h, hmem_sh, show (0x1100#64 : Word) = ADDR_POS from rfl, hpos_mem,
      show (BitVec.ofNat 64 (htShift (3 : Fin 4)) + BitVec.ofNat 64 (htH (3 : Fin 4))).toNat % 64 = htShift (3 : Fin 4) + htH (3 : Fin 4) from rfl]
    rw [← hta0]; exact htTreeAddr_rv64 pos hpos (3 : Fin 4)
  -- 2. `[39..46]` load `auth0 = l3Tbl 0 (lf ^^^ 1)` from `ADDR_L3_TREE[256 + (lf ^^^ 1)]`
  have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  set slot0 := 256 + (lf ^^^ 1) with hslot0_def
  have hslot0_lt : slot0 < 512 := by omega
  have ha0_addr_off : ∀ off : Nat, off < 24 →
      (((BitVec.ofNat 64 (lf ^^^ 1) + 256#64) <<< 5) + BitVec.ofNat 64 (0xc000 + off)) =
        ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot0 + off) := fun off hoff => by
    apply BitVec.eq_of_toNat_eq
    have hadd : BitVec.ofNat 64 (lf ^^^ 1) + 256#64 = BitVec.ofNat 64 slot0 := by
      rw [bv_ofNat_add, Nat.add_comm]
    rw [hadd]
    have hs5 : (BitVec.ofNat 64 slot0 <<< 5).toNat = 32 * slot0 := by
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]; omega
    simp only [ADDR_L3_TREE, BitVec.toNat_add, hs5, BitVec.toNat_ofNat]; omega
  have ha0_addr_0 : (((BitVec.ofNat 64 (lf ^^^ 1) + 256#64) <<< 5) + 0xc000#64) =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot0) := by simpa using ha0_addr_off 0 (by decide)
  have ha0_addr_8 : (((BitVec.ofNat 64 (lf ^^^ 1) + 256#64) <<< 5) + 49160#64) =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot0 + 8) := by simpa using ha0_addr_off 8 (by decide)
  have ha0_addr_16 : (((BitVec.ofNat 64 (lf ^^^ 1) + 256#64) <<< 5) + 49168#64) =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot0 + 16) := by simpa using ha0_addr_off 16 (by decide)
  have hl3_0 := hl3 0 (by decide) (lf ^^^ 1) (by simpa using hlf_xor)
  have hstL3A0 := symRun_reloc hsSymL3Auth0 hsIndepL3Auth0 (hsSub 39 8 hsBlkL3Auth0 rfl (by decide)) s1 hs1_pc
    (by simp only [Result.obligs, hsSymL3Auth0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs1_18, hxor1, show (5#64 : Word).toNat % 64 = 5 from rfl, ha0_addr_0, ha0_addr_8, ha0_addr_16, BitVec.add_zero]
        refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_L3_TREE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
  set s2 := hsSymL3Auth0.res.st.toState s1 (hsSymL3Auth0.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs2
  have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 47) := by rw [hs2, SymState.toState_pc]; simp only [hsSymL3Auth0.res, E.eval]; decide
  have hregL3A0 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmemL3A0 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilL3Auth0 s1 _
  have hmem02 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmemL3A0 a).trans (hmemHdr a)
  have hreg02 : RegsPreserved hsLayerClob s s2 := fun r hr =>
    (hregL3A0 r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
      (hregHdr r (fun hm => hr (reg_mem_of_subset rfl hm)))
  set auth0 := l3Tbl 0 (lf ^^^ 1) with hauth0_def
  have hs2_10 : s2.getReg .x10 = auth0.1 := by
    rw [hs2, SymState.toState_getReg]
    simp only [hsSymL3Auth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_18, hxor1,
      show (5#64 : Word).toNat % 64 = 5 from rfl, ha0_addr_0, BitVec.add_zero, hmemHdr]
    simpa [hslot0_def] using hl3_0.1
  have hs2_11 : s2.getReg .x11 = auth0.2.1.zeroExtend 64 := by
    rw [hs2, SymState.toState_getReg]
    simp only [hsSymL3Auth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_18, hxor1,
      show (5#64 : Word).toNat % 64 = 5 from rfl, ha0_addr_8, hmemHdr]
    simpa [hslot0_def] using hl3_0.2.1
  have hs2_12 : s2.getReg .x12 = quint64 auth0.2.2 := by
    rw [hs2, SymState.toState_getReg]
    simp only [hsSymL3Auth0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_18, hxor1,
      show (5#64 : Word).toNat % 64 = 5 from rfl, ha0_addr_16, hmemHdr]
    simpa [hslot0_def] using hl3_0.2.2
  -- 3. `[47..102]` shared grind + store `ctr` + branch (`l = 3` -> `[192]`)
  have hgc := ht_grind_and_ctr_spec (3 : Fin 4) lf hlf1024 0#64 claim auth0 s2 hs2_pc
    ((hreg02 .x8 (by decide)).trans h8)
    ((hregL3A0 .x9 (by decide)).trans hs1_9)
    ((hregL3A0 .x18 (by decide)).trans hs1_18)
    ((hregL3A0 .x19 (by decide)).trans hs1_19)
    hs2_10 hs2_11 hs2_12
    ⟨(hmem02 _).trans hclaim.1, (hmem02 _).trans hclaim.2.1, (hmem02 _).trans hclaim.2.2.1, (hmem02 _).trans hclaim.2.2.2⟩
    (hro.of_getMem_eq fun a _ => hmem02 a)
  unfold htSignLayer3Ideal
  have hstep : SimRun signImage s
      (htGrindIdeal (3 : Fin 4) lf 0#64 claim (carryTarget (3 : Fin 4) auth0) (htCtrCap (3 : Fin 4)) 0 0 >>= fun gr =>
        match gr.2 with
        | none => pure (gr.1, gr.1, none)
        | some (ctr, ans) =>
          let w := merkleWords ans
          let dig : Fin (htL (3 : Fin 4)) → Nat := fun c => extractDigitC (3 : Fin 4) w.1 w.2 c
          wotsLeafSignIdeal skSeed (3 : Fin 4) lf 0#64 true dig >>= fun wRes =>
          let auth : Fin (htH (3 : Fin 4)) → NodeM := fun k =>
            let raw := l3Tbl k.val ((lf / 2 ^ k.val) ^^^ 1)
            if k.val = 0 then carryClear (3 : Fin 4) raw
            else if k.val = 7 then hmsgCarryClear raw
            else raw
          pure (wotsLeafBlocks (3 : Fin 4) + gr.1, gr.1,
            some ({ wots := wRes.2, auth := auth, ctr := BitVec.ofNat (htCtrBits (3 : Fin 4)) ctr } : HtLayerSig (3 : Fin 4))))
      (((hsSymLHdr.res.steps + hsSymL3Auth0.res.steps) + (45 + 230 * htCtrCap (3 : Fin 4))) +
        (wotsLeafSteps (3 : Fin 4) + 260))
      (fun t out c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        t.getReg .x10 = (if out.2.2.isSome then 0#64 else 1#64) ∧
        c.blocks = out.1 ∧
        out.2.1 ≤ c.calls ∧
        c.steps ≤ hsLayer3MaxSteps ∧
        c.cycles ≤ hsLayer3MaxCycles ∧
        RegsPreserved hsLayerClob s t ∧
        MemEqOutside (hsLayerMemRanges (3 : Fin 4)) s t ∧
        match out.2.2 with
        | none => True
        | some ls =>
            (∀ ch : Fin (htL (3 : Fin 4)), NarrNodeC t (htWotsBase (3 : Fin 4) + ch.val) (ls.wots ch)) ∧
            (∀ j : Fin (htH (3 : Fin 4)), NarrNodeM t (htAuthBase (3 : Fin 4) + j.val) (ls.auth j)) ∧
            t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 ls.ctr.toNat ∧
            ls.ctr.toNat < htCtrCap (3 : Fin 4) ∧
            (ls.auth authTop7).1.toNat < HMSG_Q_MSG_CAP) :=
    SimRun.bind_flat (SimRun.steps_then (hstHdr.trans hstL3A0) hgc) (m₂ := wotsLeafSteps (3 : Fin 4) + 260) (fun s4 gr c1 hP1 _ => by
      obtain ⟨c1', ⟨hgr_pos, hgr_le, hblk1, hcal1, hst1, hcyc1, hreg24, hmem24, hgr_match⟩, _, hc1_eq⟩ := hP1
      have hreg04 : RegsPreserved hsLayerClob s s4 := fun r hr =>
        (hreg24 r (fun hm => hr (reg_mem_of_subset rfl hm))).trans (hreg02 r hr)
      have hmem04 : MemEqOutside [(0x1000, 0x1060), (0x1500, 0x1600),
          (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
          (ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 4)] s s4 := fun a ha =>
        (hmem24 a ha).trans (hmem02 a)
      cases hgr2 : gr.2 with
      | none =>
        rw [hgr2] at hgr_match
        refine (SimRun.of_steps_val (gr.1, gr.1, none) (Steps.refl s4)).conseq (Nat.zero_le _) ?_
        rintro t' out' c2 ⟨rfl, rfl, rfl⟩ _
        rw [hc1_eq]
        simp only [ExecCost.add, hsSymLHdr.res, hsSymL3Auth0.res, hsLayer3MaxSteps, hsLayer3MaxCycles,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hst1 hcyc1 ⊢
        refine ⟨hgr_match.1, (hreg04 .x2 (by decide)).trans hsp, hgr_match.2,
          by omega, by omega, by omega, by omega, hreg04,
          hmem04.mono (fun a ha rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl
            · exact ha _ (by unfold hsLayerMemRanges; simp)
            · have hW := ha (0x1500, 0x1780) (by unfold hsLayerMemRanges; simp); omega
            · exact ha _ (by unfold hsLayerMemRanges; simp)
            · exact ha _ (by unfold hsLayerMemRanges; simp)),
          trivial⟩
      | some pair =>
        rcases pair with ⟨ctr, ans⟩
        rw [hgr2] at hgr_match
        obtain ⟨hs4_pc, _, hctr_lt, hacc, hdig4, _, hctr_mem4⟩ := hgr_match
        have hs4_pc' : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 192) := by
          simpa using hs4_pc
        -- 4. `[192..195]` args + `[196]` JAL `wots_leaf_sign(3, lf, 0, true)` -> `[197]`
        have hstC3 := symRun_reloc hsSymL3Call hsIndepL3Call (hsSub 192 4 hsBlkL3Call rfl (by decide)) s4 hs4_pc'
          (by simp [Result.obligs, hsSymL3Call.res, Oblig.all])
        set s4a := hsSymL3Call.res.st.toState s4 (hsSymL3Call.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 192)) - 0x1000#64)) with hs4a
        have hs4a_pc : s4a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 196) := by rw [hs4a, SymState.toState_pc]; simp only [hsSymL3Call.res, E.eval]; decide
        have hregC3 : RegsPreserved [.x10, .x11, .x12, .x13] s4 s4a := SymState.regsPreserved (by decide) s4 _
        have hmemC3 : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilL3Call s4 _
        have hfjWL : fetch signImage s4a = some (.base (.JAL .x1 (-1728#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_ht_sign 196 0x941ff0ef#32 rfl s4a hs4a_pc]; rfl
        have hstJWL := Steps.of_jal_ra hfjWL
        set s4b := (s4a.setReg .x1 (s4a.pc + 4#64)).setPC (s4a.pc + signExtend21 (-1728#21)) with hs4b
        have hval : wotsValidC (3 : Fin 4) (merkleWords ans).1 (merkleWords ans).2 = true := by
          unfold wotsAcceptAns wotsAcceptC at hacc; exact (Bool.and_eq_true _ _ |>.mp hacc).1
        have hsk4b : SkSeedAt s4b skSeed :=
          (hsk.of_memEqOutside hmem04 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> decide)).of_memEqOutside
            (ranges := []) (fun a _ => by rw [hs4b, jal_getMem, hmemC3]) (fun _ h => by cases h)
        have hro4b : RodataAt s4b :=
          (hro.of_memEqOutside hmem04 (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> decide)).of_getMem_eq fun a _ => by rw [hs4b, jal_getMem, hmemC3]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 lf := (hreg24 .x18 (by decide)).trans ((hregL3A0 .x18 (by decide)).trans hs1_18)
        have hwl := wotsLeafSign_spec skSeed (3 : Fin 4) lf hlf1024 0#64 (by decide) true
          (fun c => extractDigitC (3 : Fin 4) (merkleWords ans).1 (merkleWords ans).2 c)
          (fun _ c => extractDigitC_le_max (3 : Fin 4) _ _ hval c) s4b
          (by change s4a.pc + _ = _; rw [hs4a_pc]; decide)
          (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hregC3 .x2 (by decide), hreg04 .x2 (by decide), hsp])
          (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]; simp [hsSymL3Call.res, RegFile.get, E.eval])
          (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]; simp [hsSymL3Call.res, RegFile.get, E.eval, hs4_18])
          (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]; simp [hsSymL3Call.res, RegFile.get, E.eval])
          (by rw [hs4b, jal_getReg_ne _ _ _ (by decide), hs4a, SymState.toState_getReg]; simp [hsSymL3Call.res, RegFile.get, E.eval])
          hsk4b hro4b
          (fun _ ch => by rw [hs4b, jal_getMem, hmemC3]; exact hdig4 ch)
        set auth : Fin (htH (3 : Fin 4)) → NodeM := fun k =>
          let raw := l3Tbl k.val ((lf / 2 ^ k.val) ^^^ 1)
          if k.val = 0 then carryClear (3 : Fin 4) raw
          else if k.val = 7 then hmsgCarryClear raw
          else raw
        refine (SimRun.bind_flat (SimRun.steps_then (hstC3.trans hstJWL) hwl) (m₂ := 250) (fun s5 wRes c2 hP2 _ => by
          obtain ⟨c2', ⟨hs5_pc, hs5_sp, _, _, _, hs5_wots, hregWL, hmemWL, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
          have hs5_pc' : s5.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 197) := by rw [hs5_pc, hs4b, jal_getReg_x1, hs4a_pc]; decide
          -- 5. `[197..198]` `s9 = 0, s10 = 8` + `[199..227]` `hs_l3_auth_loop_spec` + `[228]` `a0 = 0` -> `[229]`
          have hstAI := symRun_reloc hsSymL3AInit hsIndepL3AInit (hsSub 197 2 hsBlkL3AInit rfl (by decide)) s5 hs5_pc'
            (by simp [Result.obligs, hsSymL3AInit.res, Oblig.all])
          set s5a := hsSymL3AInit.res.st.toState s5 (hsSymL3AInit.res.pc.eval s5 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 197)) - 0x1000#64)) with hs5a
          have hs5a_pc : s5a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 199) := by rw [hs5a, SymState.toState_pc]; simp only [hsSymL3AInit.res, E.eval]; decide
          have hregAI : RegsPreserved [.x25, .x26] s5 s5a := SymState.regsPreserved (by decide) s5 _
          have hmemAI : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil hsMemNilL3AInit s5 _
          have hmem05a : MemEqOutside [(ADDR_NARR.toNat + 32 * htWotsBase (3 : Fin 4), ADDR_NARR.toNat + 32 * (htWotsBase (3 : Fin 4) + htL (3 : Fin 4))),
              (0x1000, 0x1060), (0x1500, 0x1780), (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32),
              (ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 4), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s s5a := fun a ha => by
            have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase (3 : Fin 4), ADDR_NARR.toNat + 32 * (htWotsBase (3 : Fin 4) + htL (3 : Fin 4))) (by simp)
            have hH := ha (0x1000, 0x1060) (by simp)
            have hW := ha (0x1500, 0x1780) (by simp)
            have hA := ha (ADDR_AUTH0.toNat, ADDR_AUTH0.toNat + 32) (by simp)
            have hCT := ha (ADDR_CTRS.toNat + 8 * 3, ADDR_CTRS.toNat + 8 * 4) (by simp)
            have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
            rw [hmemAI,
              hmemWL a (fun rng hrng => by
                unfold wotsLeafSignMemRanges wotsLeafSignMemRangesAt at hrng
                simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl; exact hNW; exact hH; omega; exact hS),
              hs4b, jal_getMem, hmemC3,
              hmem04 a (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl; exact hH; omega; exact hA; exact hCT)]
          have hl3_5a : L3CacheInMem s5a l3Tbl := hl3.of_memEqOutside hmem05a (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          have hs5a_18 : s5a.getReg .x18 = BitVec.ofNat 64 lf := by
            rw [hregAI .x18 (by decide), hregWL .x18 (by decide), hs4b, jal_getReg_ne _ _ _ (by decide), hregC3 .x18 (by decide), hs4_18]
          obtain ⟨s6, stA, cycA, hstA, hs6_pc, hstA_le, hcycA_le, hregA, hmemA, hs6_auth⟩ :=
            hs_l3_auth_loop_spec lf hlf256 l3Tbl 8 0 (by decide) (by decide) s5a hs5a_pc hs5a_18
              (by rw [hs5a, SymState.toState_getReg]; simp [hsSymL3AInit.res, RegFile.get, E.eval])
              (by rw [hs5a, SymState.toState_getReg]; simp [hsSymL3AInit.res, RegFile.get, E.eval])
              hl3_5a
          have hstOk := symRun_reloc hsSymOk hsIndepOk (hsSub 228 1 hsBlkOk rfl (by decide)) s6 hs6_pc
            (by simp [Result.obligs, hsSymOk.res, Oblig.all])
          set s7 := hsSymOk.res.st.toState s6 (hsSymOk.res.pc.eval s6 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 228)) - 0x1000#64)) with hs7
          have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) := by rw [hs7, SymState.toState_pc]; simp only [hsSymOk.res, E.eval]; decide
          have hs7_10 : s7.getReg .x10 = 0#64 := by rw [hs7, SymState.toState_getReg]; simp [hsSymOk.res, RegFile.get, E.eval]
          have hregOk : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved (by decide) s6 _
          have hmemOk : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil hsMemNilOk s6 _
          have hctr_bv : (BitVec.ofNat (htCtrBits (3 : Fin 4)) ctr).toNat = ctr := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt (htCtrCap_le_powBits (3 : Fin 4)))]
          have hctr_mem7 : s7.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * 3)) = BitVec.ofNat 64 ctr := by
            rw [hmemOk,
              hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
              hmemAI,
              hmemWL _ (fun rng hrng => by
                unfold wotsLeafSignMemRanges wotsLeafSignMemRangesAt at hrng
                simp only [↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl <;> decide),
              hs4b, jal_getMem, hmemC3]
            simpa using hctr_mem4
          have hs7_wots : ∀ ch : Fin (htL (3 : Fin 4)), NarrNodeC s7 (htWotsBase (3 : Fin 4) + ch.val) (wRes.2 ch) := fun ch => by
            have h6 : NarrNodeC s6 (htWotsBase (3 : Fin 4) + ch.val) (wRes.2 ch) :=
              hs_narrC_pres (hs5_wots rfl ch) (fun a ha => (hmemA a ha).trans (hmemAI a))
                (by have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega)
                (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng; right
                  have := ch.isLt; simp [htWotsBase, htL, htLLo, htLHi] at *; omega)
            exact ⟨(hmemOk _).trans h6.1, (hmemOk _).trans h6.2.1, (hmemOk _).trans h6.2.2⟩
          have hs7_auth : ∀ j : Fin (htH (3 : Fin 4)), NarrNodeM s7 (htAuthBase (3 : Fin 4) + j.val) (auth j) := fun j =>
            have h6 := hs6_auth j (Nat.zero_le _)
            ⟨(hmemOk _).trans h6.1, (hmemOk _).trans h6.2.1, (hmemOk _).trans h6.2.2⟩
          refine (SimRun.of_steps_val (wotsLeafBlocks (3 : Fin 4) + gr.1, gr.1,
              some ({ wots := wRes.2, auth := auth, ctr := BitVec.ofNat (htCtrBits (3 : Fin 4)) ctr } : HtLayerSig (3 : Fin 4)))
            ((hstAI.trans hstA).trans hstOk)).conseq
            (by simp only [hsSymL3AInit.res, hsSymOk.res]; omega) ?_
          rintro t' out' c3 ⟨rfl, rfl, rfl⟩ _
          rw [hc1_eq, hc2_eq]
          simp only [ExecCost.add, hsSymLHdr.res, hsSymL3Auth0.res, hsSymL3Call.res, hsSymL3AInit.res,
            hsSymOk.res, hsLayer3MaxSteps, hsLayer3MaxCycles, Option.isSome_some, ↓reduceIte] at hst1 hcyc1 hc2_st hc2_cyc ⊢
          refine ⟨hs7_pc, (hregOk .x2 (by decide)).trans ((hregA .x2 (by decide)).trans ((hregAI .x2 (by decide)).trans hs5_sp)),
            hs7_10, by omega, by omega, by omega, by omega,
            fun r hr => (hregOk r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
              ((hregA r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
                ((hregAI r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
                  ((hregWL r (fun hm => hr (reg_mem_of_subset rfl hm))).trans
                    (by rw [hs4b, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
                            hregC3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg04 r hr])))),
            fun a ha => by
              rw [hmemOk,
                hmemA a (fun rng hrng => by
                  simp only [List.mem_singleton] at hrng; subst hrng
                  simpa [htAuthBase, htH] using ha (ADDR_NARR.toNat + 32 * htAuthBase (3 : Fin 4), ADDR_NARR.toNat + 32 * (htAuthBase (3 : Fin 4) + htH (3 : Fin 4))) (by unfold hsLayerMemRanges; simp)),
                hmem05a a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ha _ (by unfold hsLayerMemRanges; simp))],
            hs7_wots, hs7_auth, by rw [hctr_bv]; exact hctr_mem7, by rw [hctr_bv]; exact hctr_lt, by dsimp only [auth, authTop7]; exact hmsgCarryClear_lt _⟩)).conseq
          (by simp only [hsSymL3Call.res]; omega) (fun _ _ _ h _ => h))
  exact hstep.conseq (by simp only [hsSymLHdr.res, hsSymL3Auth0.res, hsLayer3MaxSteps]; omega) (fun _ _ _ h _ => h)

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
    hsLayerMaxSteps (2 : Fin 4) + hsLayer3MaxSteps + 200 ≤ HT_SIGN_MAX_STEPS := by
  decide

private theorem ht_layers_cycles_le :
    hsLayerMaxCycles (0 : Fin 4) + hsLayerMaxCycles (1 : Fin 4) +
    hsLayerMaxCycles (2 : Fin 4) + hsLayer3MaxCycles + 200 ≤ HT_SIGN_MAX_CYCLES := by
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
       fin_cases l <;> fin_cases l' <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH] at hlt ⊢)

private theorem hsLayerMemRanges_disj_base (l : Fin 4) :
    ∀ rng ∈ hsLayerMemRanges l,
      16 ≤ rng.1 ∧
      rng.2 ≤ HS_SP_FRAME.toNat ∧
      (ADDR_POS.toNat < rng.1 ∨ rng.2 ≤ ADDR_POS.toNat) ∧
      (rng.2 ≤ 0xc000 ∨ 0x10000 ≤ rng.1) := by
  intro rng hrng
  unfold hsLayerMemRanges at hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ADDR_NARR, ADDR_CTRS, ADDR_CLAIM, ADDR_AUTH0, ADDR_MSTACK, ADDR_POS, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat];
     fin_cases l <;> simp [htWotsBase, htAuthBase, htL, htLLo, htLHi, htH])

/-- Full specification of `ht_sign` (`SG_CODE_ht_sign`, `0x2664#64`, 244 insns). -/
theorem htSign_spec (skSeed : Node) (pos : Nat) (hpos : pos < BGS_POS) (rBgs : BitVec 256)
    (l3Tbl : Nat → Nat → NodeM) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE)
    (hsp : s.getReg .x2 = DATA_BASE)
    (hpos_mem : s.getMem ADDR_POS = BitVec.ofNat 64 pos)
    (hclaim : ClaimAt s rBgs)
    (hsk : SkSeedAt s skSeed)
    (hro : RodataAt s)
    (hl3 : L3CacheInMem s l3Tbl) :
    SimRun signImage s
      (htSignIdeal skSeed pos rBgs l3Tbl)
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
          (∀ l, (htFn l).ctr.toNat < htCtrCap l) ∧
          ((htFn ⟨3, by decide⟩).auth authTop7).1.toNat < HMSG_Q_MSG_CAP)) := by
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
  -- Epilogue helper from `[229]` (`[229..242]` + `[243]` `ret`)
  have hepFrom : ∀ (u : MachineState),
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 229) →
      u.getReg .x2 = HS_SP_FRAME →
      (∀ off : Nat, off ≤ 96 → u.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off)) →
      RegsPreserved (.x8 :: hsLayerClob) s0 u →
      ∃ t, Steps signImage u 15 15 t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        t.getReg .x10 = u.getReg .x10 ∧
        RegsPreserved htSignClob s t ∧
        (∀ a, t.getMem a = u.getMem a) := fun u hupc husp husav hureg => by
    have hstEp := symRun_reloc hsSymEp hsIndepEp (hsSub 229 14 hsBlkEp rfl (by decide)) u hupc
      (by simp only [Result.obligs, hsSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, husp, BitVec.add_zero]; decide)
    set u1 := hsSymEp.res.st.toState u (hsSymEp.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 229)) - 0x1000#64)) with hu1
    have hu1_pc : u1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 243) := by rw [hu1, SymState.toState_pc]; simp only [hsSymEp.res, E.eval]; decide
    have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u u1 :=
      SymState.regsPreserved (by decide) u _
    have hmemEp : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil hsMemNilEp u _
    have hstR := Steps.of_ret codeAt_SG_ht_sign 243 rfl u1 hu1_pc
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
    have hnot : reg ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) := by
      simp [h1, h2, h8, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]
    have hnot_all : reg ∉ (.x8 :: hsLayerClob) := by
      intro hm; cases reg <;> simp_all [htSignClob, hsLayerClob]
    rw [hregEp reg hnot, hureg reg hnot_all, hregProl reg (fun hm => hnot (reg_mem_of_subset rfl hm))]
  -- Helper: `[190..191]` layer increment for `l < 3` -> `[15]` with `s0 = l + 1`
  have hnextLayer : ∀ (u : MachineState) (l : Fin 4),
      u.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) → u.getReg .x8 = BitVec.ofNat 64 l.val →
      ∃ v, Steps signImage u 2 2 v ∧ v.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 15) ∧
        v.getReg .x8 = BitVec.ofNat 64 (l.val + 1) ∧ RegsPreserved [.x8] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
    fun u l hupc hu8 => by
      have hst := symRun_reloc hsSymLNext hsIndepLNext (hsSub 190 2 hsBlkLNext rfl (by decide)) u hupc
        (by simp [Result.obligs, hsSymLNext.res, Oblig.all])
      set v := hsSymLNext.res.st.toState u (hsSymLNext.res.pc.eval u + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 190)) - 0x1000#64)) with hv
      refine ⟨v, Steps.of_eq hst (by simp [hsSymLNext.res]) (by simp [hsSymLNext.res]),
        by rw [hv, SymState.toState_pc]; simp only [hsSymLNext.res, E.eval]; decide,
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
  have hclaim0 : ClaimAt s0 rBgs :=
    have hc : ∀ off : Nat, off < 32 → s0.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) = s.getMem (ADDR_CLAIM + BitVec.ofNat 64 off) := fun off hoff =>
      hmemProl _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left
        simp only [ADDR_CLAIM, HS_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    ⟨(hc 0 (by decide)).trans hclaim.1, (hc 8 (by decide)).trans hclaim.2.1,
     (hc 16 (by decide)).trans hclaim.2.2.1, (hc 24 (by decide)).trans hclaim.2.2.2⟩
  have hsk0 : SkSeedAt s0 skSeed := hsk.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hro0 : RodataAt s0 := hro.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hl3_0 : L3CacheInMem s0 l3Tbl := hl3.of_memEqOutside hmemProl (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; right; decide)
  have hL0 := ht_layer_spec skSeed pos hpos (0 : Fin 4) (by decide) rBgs s0 hs0_pc hs0_sp hs0_8 hpos0 hclaim0 hsk0 hro0
  have hsteps_lim := ht_layers_steps_le
  have hcycles_lim := ht_layers_cycles_le
  rw [htSignIdeal_eq]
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
            htSignLayer3Ideal skSeed pos r2 l3Tbl >>= fun o3 =>
            match o3.2.2 with
            | none => pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l)))
            | some ls3 =>
              pure (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3)))
      ((hsSymProl.res.steps + hsLayerMaxSteps (0 : Fin 4)) +
        (2 + hsLayerMaxSteps (1 : Fin 4) + (2 + hsLayerMaxSteps (2 : Fin 4) + (2 + hsLayer3MaxSteps + 20))))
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
          (∀ l, (htFn l).ctr.toNat < htCtrCap l) ∧
          ((htFn ⟨3, by decide⟩).auth authTop7).1.toNat < HMSG_Q_MSG_CAP)) :=
    SimRun.bind_flat (SimRun.steps_then hstProl hL0)
      (m₂ := 2 + hsLayerMaxSteps (1 : Fin 4) + (2 + hsLayerMaxSteps (2 : Fin 4) + (2 + hsLayer3MaxSteps + 20)))
      (fun s1 o0 c0 hP0 _ => by
        obtain ⟨c0', ⟨hs1_sp, hs1_8, hc0_blk, hc0_cal, hc0_st, hc0_cyc, hreg01, hmem01, h0m⟩, _, hc0_eq⟩ := hP0
        have hreg01' : RegsPreserved (.x8 :: hsLayerClob) s0 s1 := fun r hr => hreg01 r (fun hm => hr (List.mem_cons_of_mem _ hm))
        have hsav1 : ∀ off ≤ 96, s1.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) :=
          hsavPres s0 s1 (0 : Fin 4) hmem01
        have hmem01_all : MemEqOutside htSignMemRanges s s1 := fun a ha =>
          (hmem01 a (hsLayerMemRanges_sub (0 : Fin 4) a ha)).trans
            (hmemProl a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng
              have hS := ha (WL_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold htSignMemRanges; simp)
              simp only [WL_SP_FRAME, HS_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega))
        cases ho0 : o0.2.2 with
        | none =>
          rw [ho0] at h0m
          obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s1 h0m.1 hs1_sp hsav1 hreg01'
          refine (SimRun.of_steps_val (o0.1, o0.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
          rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
          rw [hc0_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc ⊢
          exact ⟨ht_pc, ht_sp, ht_10.trans h0m.2, by omega, by omega, by omega, by omega, hregE,
            fun a ha => (hmemE a).trans (hmem01_all a ha), fun _ h => by cases h⟩
        | some p0 =>
          rcases p0 with ⟨ls0, r0⟩; rw [ho0] at h0m
          obtain ⟨hs1_pc, hs1_w0, hs1_a0, hs1_c0, hc0_lt, hs1_cl⟩ := h0m
          obtain ⟨s1n, hstN0, hs1n_pc, hs1n_8, hregN0, hmemN0⟩ := hnextLayer s1 (0 : Fin 4) hs1_pc hs1_8
          have hpos1 : s1n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
            rw [hmemN0, hmem01 _ (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.2.1), hpos0]
          have hsk1 : SkSeedAt s1n skSeed :=
            (hsk0.of_memEqOutside hmem01 (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).1)).of_memEqOutside
              (ranges := []) (fun a _ => hmemN0 a) (fun _ h => by cases h)
          have hro1 : RodataAt s1n :=
            (hro0.of_memEqOutside hmem01 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN0 a
          have hl3_1 : L3CacheInMem s1n l3Tbl :=
            (hl3_0.of_memEqOutside hmem01 (fun rng hrng => (hsLayerMemRanges_disj_base (0 : Fin 4) rng hrng).2.2.2)).of_memEqOutside
              (ranges := []) (fun a _ => hmemN0 a) (fun _ h => by cases h)
          have hL1 := ht_layer_spec skSeed pos hpos (1 : Fin 4) (by decide) r0 s1n hs1n_pc ((hregN0 .x2 (by decide)).trans hs1_sp) hs1n_8
            hpos1 ⟨(hmemN0 _).trans hs1_cl.1, (hmemN0 _).trans hs1_cl.2.1, (hmemN0 _).trans hs1_cl.2.2.1, (hmemN0 _).trans hs1_cl.2.2.2⟩ hsk1 hro1
          exact SimRun.bind_flat (SimRun.steps_then hstN0 hL1)
            (m₂ := 2 + hsLayerMaxSteps (2 : Fin 4) + (2 + hsLayer3MaxSteps + 20))
            (fun s2 o1 c1 hP1 _ => by
              obtain ⟨c1', ⟨hs2_sp, hs2_8, hc1_blk, hc1_cal, hc1_st, hc1_cyc, hreg12, hmem12, h1m⟩, _, hc1_eq⟩ := hP1
              have hreg02 : RegsPreserved (.x8 :: hsLayerClob) s0 s2 := fun r hr => by
                rw [hreg12 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                  hregN0 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg01' r hr]
              have hsav2 : ∀ off ≤ 96, s2.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                (hsavPres s1n s2 (1 : Fin 4) hmem12 off hoff).trans ((hmemN0 _).trans (hsav1 off hoff))
              have hmem02 : MemEqOutside htSignMemRanges s s2 := fun a ha =>
                (hmem12 a (hsLayerMemRanges_sub (1 : Fin 4) a ha)).trans ((hmemN0 a).trans (hmem01_all a ha))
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
                obtain ⟨s2n, hstN1, hs2n_pc, hs2n_8, hregN1, hmemN1⟩ := hnextLayer s2 (1 : Fin 4) hs2_pc hs2_8
                have hpos2 : s2n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                  rw [hmemN1, hmem12 _ (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.2.1), hpos1]
                have hsk2 : SkSeedAt s2n skSeed :=
                  (hsk1.of_memEqOutside hmem12 (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).1)).of_memEqOutside
                    (ranges := []) (fun a _ => hmemN1 a) (fun _ h => by cases h)
                have hro2 : RodataAt s2n :=
                  (hro1.of_memEqOutside hmem12 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN1 a
                have hl3_2 : L3CacheInMem s2n l3Tbl :=
                  (hl3_1.of_memEqOutside hmem12 (fun rng hrng => (hsLayerMemRanges_disj_base (1 : Fin 4) rng hrng).2.2.2)).of_memEqOutside
                    (ranges := []) (fun a _ => hmemN1 a) (fun _ h => by cases h)
                have hL2 := ht_layer_spec skSeed pos hpos (2 : Fin 4) (by decide) r1 s2n hs2n_pc ((hregN1 .x2 (by decide)).trans hs2_sp) hs2n_8
                  hpos2 ⟨(hmemN1 _).trans hs2_cl.1, (hmemN1 _).trans hs2_cl.2.1, (hmemN1 _).trans hs2_cl.2.2.1, (hmemN1 _).trans hs2_cl.2.2.2⟩ hsk2 hro2
                exact SimRun.bind_flat (SimRun.steps_then hstN1 hL2) (m₂ := 2 + hsLayer3MaxSteps + 20)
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
                      obtain ⟨s3n, hstN2, hs3n_pc, hs3n_8, hregN2, hmemN2⟩ := hnextLayer s3 (2 : Fin 4) hs3_pc hs3_8
                      have hpos3 : s3n.getMem ADDR_POS = BitVec.ofNat 64 pos := by
                        rw [hmemN2, hmem23 _ (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.2.1), hpos2]
                      have hsk3 : SkSeedAt s3n skSeed :=
                        (hsk2.of_memEqOutside hmem23 (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).1)).of_memEqOutside
                          (ranges := []) (fun a _ => hmemN2 a) (fun _ h => by cases h)
                      have hro3 : RodataAt s3n :=
                        (hro2.of_memEqOutside hmem23 (fun rng hrng => le_trans (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.1 (by decide))).of_getMem_eq fun a _ => hmemN2 a
                      have hl3_3 : L3CacheInMem s3n l3Tbl :=
                        (hl3_2.of_memEqOutside hmem23 (fun rng hrng => (hsLayerMemRanges_disj_base (2 : Fin 4) rng hrng).2.2.2)).of_memEqOutside
                          (ranges := []) (fun a _ => hmemN2 a) (fun _ h => by cases h)
                      have hL3 := ht_layer3_spec skSeed pos hpos r2 l3Tbl s3n hs3n_pc ((hregN2 .x2 (by decide)).trans hs3_sp) hs3n_8
                        hpos3 ⟨(hmemN2 _).trans hs3_cl.1, (hmemN2 _).trans hs3_cl.2.1, (hmemN2 _).trans hs3_cl.2.2.1, (hmemN2 _).trans hs3_cl.2.2.2⟩
                        hsk3 hro3 hl3_3
                      exact SimRun.bind_flat (SimRun.steps_then hstN2 hL3) (m₂ := 20)
                        (fun s4 o3 c3 hP3 _ => by
                          obtain ⟨c3', ⟨hs4_pc, hs4_sp, hs4_10, hc3_blk, hc3_cal, hc3_st, hc3_cyc, hreg34, hmem34, h3m⟩, _, hc3_eq⟩ := hP3
                          have hreg04 : RegsPreserved (.x8 :: hsLayerClob) s0 s4 := fun r hr => by
                            rw [hreg34 r (fun hm => hr (List.mem_cons_of_mem _ hm)),
                              hregN2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg03 r hr]
                          have hsav4 : ∀ off ≤ 96, s4.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) = s0.getMem (HS_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff =>
                            (hsavPres s3n s4 (3 : Fin 4) hmem34 off hoff).trans ((hmemN2 _).trans (hsav3 off hoff))
                          have hmem04 : MemEqOutside htSignMemRanges s s4 := fun a ha =>
                            (hmem34 a (hsLayerMemRanges_sub (3 : Fin 4) a ha)).trans ((hmemN2 a).trans (hmem03 a ha))
                          obtain ⟨t, hstE, ht_pc, ht_sp, ht_10, hregE, hmemE⟩ := hepFrom s4 hs4_pc hs4_sp hsav4 hreg04
                          cases ho3 : o3.2.2 with
                          | none =>
                            rw [ho3] at hs4_10
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, (none : Option ((l : Fin 4) → HtLayerSig l))) hstE).conseq (by omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymProl.res, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc hs4_10 ⊢
                            exact ⟨ht_pc, ht_sp, ht_10.trans hs4_10, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmemE a).trans (hmem04 a ha), fun _ h => by cases h⟩
                          | some ls3 =>
                            rw [ho3] at h3m hs4_10
                            obtain ⟨hs4_w3, hs4_a3, hs4_c3, hc3_lt, hq3_lt⟩ := h3m
                            have hmem3t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩) s3 t := fun a ha =>
                              (hmemE a).trans ((hmem34 a ha).trans (hmemN2 a))
                            have hmem2t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩) s2 t := fun a ha =>
                              (hmem3t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem23 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN1 a))
                            have hmem1t : MemEqOutside (hsLayerMemRanges ⟨3, by decide⟩ ++ hsLayerMemRanges ⟨2, by decide⟩ ++ hsLayerMemRanges ⟨1, by decide⟩) s1 t := fun a ha =>
                              (hmem2t a (fun rng hrng => ha rng (List.mem_append_left _ hrng))).trans
                                ((hmem12 a (fun rng hrng => ha rng (List.mem_append_right _ hrng))).trans (hmemN0 a))
                            refine (SimRun.of_steps_val (o0.1 + o1.1 + o2.1 + o3.1, o0.2.1 + o1.2.1 + o2.2.1 + o3.2.1, some (mkHtFn ls0 ls1 ls2 ls3)) hstE).conseq (by omega) ?_
                            rintro t' out' cE ⟨rfl, rfl, rfl⟩ _
                            rw [hc0_eq, hc1_eq, hc2_eq, hc3_eq]
                            simp only [ExecCost.add, hsSymProl.res, Option.isSome_some, ↓reduceIte] at hc0_st hc0_cyc hc1_st hc1_cyc hc2_st hc2_cyc hc3_st hc3_cyc hs4_10 ⊢
                            refine ⟨ht_pc, ht_sp, ht_10.trans hs4_10, by omega, by omega, by omega, by omega, hregE,
                              fun a ha => (hmemE a).trans (hmem04 a ha), ?_⟩
                            intro htFn hfn; injection hfn with hfn; subst hfn
                            refine ⟨fun l ch => ?_, fun l j => ?_, fun l => ?_, fun l => ?_, hq3_lt⟩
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
                              · exact ⟨(hmemE _).trans (hs4_w3 ch).1, (hmemE _).trans (hs4_w3 ch).2.1, (hmemE _).trans (hs4_w3 ch).2.2⟩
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
                              · exact ⟨(hmemE _).trans (hs4_a3 j).1, (hmemE _).trans (hs4_a3 j).2.1, (hmemE _).trans (hs4_a3 j).2.2⟩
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
                              · rw [hmemE]; exact hs4_c3
                            · fin_cases l
                              · exact hc0_lt
                              · exact hc1_lt
                              · exact hc2_lt
                              · exact hc3_lt))))
  exact hstep.conseq (by simp only [hsSymProl.res]; omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
