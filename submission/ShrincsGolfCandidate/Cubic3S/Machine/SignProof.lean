import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof
import ShrincsGolfCandidate.Cubic3S.Machine.SigPack
import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
import ShrincsGolfCandidate.Cubic3S.Machine.FtsSign
import ShrincsGolfCandidate.Cubic3S.Machine.SignTree

/-!
# `Cubic3S` Sign End-to-End Machine Refinement (`SignProof.lean`)

Connects `SG_CODE_start` (`224` insns at `0x1000#64` in `signImage`) to `Scheme.signIdeal`:
1. Exact `OracleComp` bridges (`ftsSignLocal_eq_ftsSignM`, `sgSubtree_eq_htLayerSignM`).
2. `sgCtrLoop_spec`: inductive `SimRun` refinement of `sg_ctr_loop` against `searchLoop`.
3. `sgHtLoop_spec`: inductive `SimRun` refinement of the 4-layer `sg_ht_loop` against `signHtLoopE`.
4. `sgBadChk_spec` & `sgTryLoop_spec`: inductive `SimRun` refinement of `sg_hmsg_loop` + `BAD_LIST`
   memoization (`REJ_CAP = 11`, `M_FTS = 2^26`) against `Scheme.signTryLoopMemo`, carrying exact
   adversarial cycle budget `200 * fuel + (REJ_CAP + 1 - rejCnt) * ATTEMPT_MAX_CYCLES < CYCLE_LIMIT`.
5. `sgStart_spec`, `sign_execSim`, and `sign_cycles_lt` (`< CYCLE_LIMIT = 2^36`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Lib.BudgetsInfra
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Lib.FiniteTable (hQuery)
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf (SkSeedAt kgNodesHiMask)
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.SigPack
open ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
open ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
open ShrincsGolfCandidate.Cubic3S.Machine.FtsSign
open ShrincsGolfCandidate.Cubic3S.Machine.SignLeaf
open ShrincsGolfCandidate.Cubic3S.Machine.SignTree
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof

/-! ============================================================================
    SECTION 1: `OracleComp` Bridges & Arithmetic Helpers
    ============================================================================ -/

private abbrev symRun_steps := @symRun_sound

private theorem readBuffer_eq_of_memEq (s t : MachineState) (base n : Nat)
    (h : ∀ a : Word, base ≤ a.toNat → a.toNat < base + n → t.getMem a = s.getMem a)
    (hb : base % 8 = 0 := by unfold LAYOUT_SIG; decide)
    (hlt : base + n < 2 ^ 64 := by unfold LAYOUT_SIG S_BYTES; decide) :
    readBuffer t base n = readBuffer s base n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t base n i hi, readBuffer_getLsbD s base n i hi]
  unfold MachineState.getByte
  have hj : i / 8 < n := by omega
  have hba : (BitVec.ofNat 64 (base + i / 8)).toNat = base + i / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hge : base ≤ (alignToDword (BitVec.ofNat 64 (base + i / 8))).toNat := by
    rw [alignToDword_toNat, hba]; omega
  have hlt2 : (alignToDword (BitVec.ofNat 64 (base + i / 8))).toNat < base + n := by
    rw [alignToDword_toNat, hba]; omega
  rw [h _ hge hlt2]

private def memOutsideConst (rs : List (Nat × Nat)) (m : List (Addr × E)) : Bool :=
  m.all fun kv => match kv.1 with
    | ⟨none, off⟩ => rs.any fun r => decide (r.1 ≤ off.toNat ∧ off.toNat < r.2)
    | _ => false

private theorem memEqOutside_of_const {st : SymState} {rs : List (Nat × Nat)}
    (h : memOutsideConst rs st.mem = true) (s : MachineState) (pc : Word) :
    MemEqOutside rs s (st.toState s pc) :=
  SymState.memEqOutside s pc (by
    intro kv hkv a ha
    have h1 := List.all_eq_true.mp h kv hkv
    rcases kv with ⟨⟨base, off⟩, val⟩
    cases base with
    | some _ => simp at h1
    | none =>
      simp only [List.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨r, hr, hlo, hhi⟩ := h1
      have hdisj := ha r hr
      simp only [Addr.eval]
      intro heq; rw [← heq] at hlo hhi; omega)

@[simp] private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

private theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4#64 := rfl

private theorem writeHash_memEqOutside (s : MachineState) (ans : BitVec 256) (dst : Word)
    (h12 : s.getReg .x12 = dst) (hbd : dst.toNat + 32 ≤ MEMORY_BYTES) :
    MemEqOutside [(dst.toNat, dst.toNat + 32)] s (writeHash s ans) := by
  intro a ha
  have hdisj := ha (dst.toNat, dst.toNat + 32) List.mem_cons_self
  have hne : ∀ off : Nat, off ≤ 24 → a ≠ dst + BitVec.ofNat 64 off := by
    intro off hoff heq
    have hto := congrArg BitVec.toNat heq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hbd; omega : dst.toNat + off < 18446744073709551616)] at hto
    omega
  exact writeHash_getMem_ne s ans a
    (by rw [h12]; simpa [BitVec.add_zero] using hne 0 (by decide))
    (by rw [h12]; exact hne 8 (by decide))
    (by rw [h12]; exact hne 16 (by decide))
    (by rw [h12]; exact hne 24 (by decide))

private theorem writeHash_getMem_words (s : MachineState) (ans : BitVec 256) (dst : Word)
    (h12 : s.getReg .x12 = dst) (_hal : dst.toNat % 8 = 0) (_hbd : dst.toNat + 32 ≤ MEMORY_BYTES) :
    ∀ k (hk : k < 4), (writeHash s ans).getMem (dst + BitVec.ofNat 64 (8 * k)) = ansWord ans ⟨k, hk⟩ := by
  intro k hk
  have h := writeHash_getMem_eq s ans
  rw [h12] at h
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simpa [ansWord, BitVec.add_zero] using h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem skSeedAt_of_frame {s t : MachineState} {skSeed : BitVec 128} {ranges : List (Nat × Nat)}
    (h : SkSeedAt s skSeed) (hm : MemEqOutside ranges s t)
    (hd0 : ∀ rng ∈ ranges, (ADDR_SK_SEED).toNat < rng.1 ∨ rng.2 ≤ (ADDR_SK_SEED).toNat)
    (hd8 : ∀ rng ∈ ranges, (ADDR_SK_SEED + 8#64).toNat < rng.1 ∨ rng.2 ≤ (ADDR_SK_SEED + 8#64).toNat) :
    SkSeedAt t skSeed :=
  ⟨(hm _ hd0).trans h.1, (hm _ hd8).trans h.2⟩

private theorem inStep1_of_inChain {x : Node} (h : InChain x) : InStep1 x := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS at h; unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS; omega

private theorem r97_inc_lo (r : RVal) :
    BitVec.ofNat 64 (r.toNat % 2 ^ 64) + 1#64 =
    BitVec.ofNat 64 ((r + 1#97).toNat % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1_64 : (1#64 : Word).toNat = 1 := rfl
  have h1_97 : (1#97 : RVal).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1_64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_add, h1_97]
  have h64 : 2 ^ 64 ∣ 2 ^ 97 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ h64, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_add_mod]

private theorem r97_inc_hi (r : RVal) :
    let s0' := BitVec.ofNat 64 (r.toNat % 2 ^ 64) + 1#64
    let carry : Word := if BitVec.ult s0' 1#64 then 1#64 else 0#64
    (((BitVec.ofNat 64 (r.toNat / 2 ^ 64) + carry) <<< 31) >>> 31) =
    BitVec.ofNat 64 ((r + 1#97).toNat / 2 ^ 64) := by
  intro s0' carry
  have hr : r.toNat < 2 ^ 97 := r.isLt
  have hhiLt : r.toNat / 2 ^ 64 < 2 ^ 33 := by omega
  have h1_64 : (1#64 : Word).toNat = 1 := rfl
  have h1_97 : (1#97 : RVal).toNat = 1 := rfl
  have hcarry : carry.toNat = if r.toNat % 2 ^ 64 = 2 ^ 64 - 1 then 1 else 0 := by
    have hs0 : s0'.toNat = (r.toNat % 2 ^ 64 + 1) % 2 ^ 64 := by
      simp only [s0', BitVec.toNat_add, h1_64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 64))]
    by_cases hwrap : r.toNat % 2 ^ 64 = 2 ^ 64 - 1
    · have hlt : BitVec.ult s0' 1#64 = true := by
        simp only [BitVec.ult, hs0, hwrap, h1_64, decide_eq_true_eq]; omega
      simp only [carry, hlt, hwrap, ↓reduceIte]; rfl
    · have hlt : BitVec.ult s0' 1#64 = false := by
        have hm := Nat.mod_lt r.toNat (by decide : 0 < 2 ^ 64)
        simp only [BitVec.ult, hs0, h1_64, decide_eq_false_iff_not]; omega
      simp only [carry, hlt, hwrap, ↓reduceIte]; rfl
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ 31 (by decide), BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, hcarry, BitVec.toNat_add, h1_97]
  have hmod1 : (r.toNat / 2 ^ 64) % 2 ^ 64 = r.toNat / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  rw [hmod1]
  have hdiv : ((r.toNat + 1) % 2 ^ 97) / 2 ^ 64 =
      (r.toNat / 2 ^ 64 + if r.toNat % 2 ^ 64 = 2 ^ 64 - 1 then 1 else 0) % 2 ^ 33 := by
    by_cases hwrap : r.toNat % 2 ^ 64 = 2 ^ 64 - 1
    · simp only [hwrap, ↓reduceIte]
      have h1 : r.toNat + 1 = (r.toNat / 2 ^ 64 + 1) * 2 ^ 64 := by omega
      rw [h1, show 2 ^ 97 = 2 ^ 33 * 2 ^ 64 by decide, Nat.mul_mod_mul_right,
        Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 64)]
    · simp only [hwrap, ↓reduceIte, Nat.add_zero]
      have hm := Nat.mod_lt r.toNat (by decide : 0 < 2 ^ 64)
      have hlt97 : r.toNat + 1 < 2 ^ 97 := by omega
      rw [Nat.mod_eq_of_lt hlt97, Nat.mod_eq_of_lt hhiLt]; omega
  rw [hdiv]
  have hlt64 : (r.toNat / 2 ^ 64 + if r.toNat % 2 ^ 64 = 2 ^ 64 - 1 then 1 else 0) < 2 ^ 64 := by split_ifs <;> omega
  rw [Nat.mod_eq_of_lt hlt64, show (64 - 31 : Nat) = 33 from rfl,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 33)) (by decide : 2 ^ 33 < 2 ^ 64))]

private theorem rAt_succ (r0 : RVal) (i : Nat) :
    rAt r0 (i + 1) = rAt r0 i + 1#97 := by
  unfold rAt; rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem seedNode_eq_zeroExtend_sg (x : BitVec 128) :
    x.zeroExtend 129 = seedNode x := by
  unfold seedNode mkNode
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 129 x).toNat = (0#1 ++ x).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
  simp only [Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  exact Nat.mod_eq_of_lt (lt_trans x.isLt (by decide : 2 ^ 128 < 2 ^ 129))

private theorem sgChainComp_eq_wotsChainM (l tree leaf ci : Nat) :
    ∀ start steps nd,
      chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 start steps nd =
      wotsChainM l tree leaf ci start steps nd := by
  intro start steps
  induction steps generalizing start with
  | zero => intro _; rfl
  | succ steps ih =>
    intro nd
    unfold chainComp wotsChainM; dsimp only
    change (hQuery _ >>= _) = (hQuery _ >>= _)
    congr 1
    funext ans
    have hred : (if start < 1 then step1NodeOf ans else chainNodeOf ans) = wotsChainRed start ans := by
      unfold wotsChainRed
      by_cases h0 : start = 0
      · subst h0; simp
      · have h1 : ¬ (start < 1) := by omega
        simp [h0, h1]
    rw [hred]; exact ih (start + 1) _

private theorem sgWotsPrfQuery_eq (l tree leaf pair : Nat) (skSeed : BitVec 128) :
    sgWotsPrfQuery l tree leaf pair skSeed = wireWotsPrf l tree leaf pair skSeed := by
  unfold sgWotsPrfQuery wireWotsPrf TAG_WOTS_PRF
  apply mkQuery_congr; intro k _
  match k with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem sgWotsPkQuery_eq (l tree leaf : Nat) (eps : List Node) :
    sgWotsPkQuery l tree leaf eps = wireWotsPk l tree leaf eps := by
  unfold sgWotsPkQuery wireWotsPk TAG_WOTS_PK kgNodesHiMask nodesHiMask
  apply mkQuery_congr; intro k _
  split_ifs <;> rfl

private theorem sgHtNodeQuery_eq (l tree h node : Nat) (lt rt : Node) :
    sgHtNodeQuery l tree h node lt rt = wireHtNode l tree h node lt rt := by
  unfold sgHtNodeQuery pairQuery wireHtNode TAG_HT_NODE
  apply mkQuery_congr; intro k _
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem sgChainSteps_eq (l ci : Nat) (hl : l < 4) :
    sgChainSteps l ci = htBase l ci - 1 := by
  unfold sgChainSteps htBase; split_ifs <;> omega

private theorem sgWotsChains_eq (skSeed : BitVec 128) (l tree leaf : Nat) (hl : l < 4)
    (isTarget : Bool) (d : WotsDigits l) :
    ∀ rem ci cached eps mids,
      ci + rem = htL l →
      sgWotsChains skSeed l tree leaf isTarget (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) rem ci cached eps mids =
      wotsLeafChainsGo skSeed l tree leaf (if isTarget then some d else none) (isTarget && decide (l = 3)) rem ci cached eps mids := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ rem ih =>
    intro ci cached eps mids hsum
    have hci : ci < htL l := by omega
    have hbody : ∀ (sd : Node) (cached' : BitVec 128),
        (if isTarget = true then
          if l = 3 then do
            let mid ← chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 0
              (sgChainSteps l ci - if h : ci < htL l then (d ⟨ci, h⟩).val else 0) sd
            sgWotsChains skSeed l tree leaf true (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) rem (ci + 1) cached' eps (mid :: mids)
          else do
            let mid ← chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 0
              (sgChainSteps l ci - if h : ci < htL l then (d ⟨ci, h⟩).val else 0) sd
            let top ← chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1
              (sgChainSteps l ci - if h : ci < htL l then (d ⟨ci, h⟩).val else 0)
              (if h : ci < htL l then (d ⟨ci, h⟩).val else 0) mid
            sgWotsChains skSeed l tree leaf true (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) rem (ci + 1) cached' (top :: eps) (mid :: mids)
        else do
          let top ← chainComp (7 + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) tree 1 0 (sgChainSteps l ci) sd
          sgWotsChains skSeed l tree leaf false (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) rem (ci + 1) cached' (top :: eps) mids) =
        (match (if isTarget then some d else none) with
        | some d' =>
            let v := if h : ci < htL l then (d' ⟨ci, h⟩).val else 0
            let pre := (htBase l ci - 1) - v
            do
              let mid ← wotsChainM l tree leaf ci 0 pre sd
              if (isTarget && decide (l = 3)) then
                wotsLeafChainsGo skSeed l tree leaf (if isTarget then some d else none) (isTarget && decide (l = 3)) rem (ci + 1) cached' eps (mid :: mids)
              else do
                let top ← wotsChainM l tree leaf ci pre v mid
                wotsLeafChainsGo skSeed l tree leaf (if isTarget then some d else none) (isTarget && decide (l = 3)) rem (ci + 1) cached' (top :: eps) (mid :: mids)
        | none => do
            let top ← wotsChainM l tree leaf ci 0 (htBase l ci - 1) sd
            wotsLeafChainsGo skSeed l tree leaf (if isTarget then some d else none) (isTarget && decide (l = 3)) rem (ci + 1) cached' (top :: eps) mids) := by
      intro sd cached'
      rw [sgChainSteps_eq l ci hl]
      cases isTarget
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, sgChainComp_eq_wotsChainM]
        apply congrArg (Bind.bind _); funext top
        exact ih (ci + 1) cached' (top :: eps) mids (by omega)
      · simp only [Bool.true_and, ↓reduceIte, hci, ↓reduceDIte, sgChainComp_eq_wotsChainM]
        by_cases hl3 : l = 3
        · simp only [hl3, decide_true, ↓reduceIte]
          apply congrArg (Bind.bind _); funext mid
          simpa [hl3] using ih (ci + 1) cached' eps (mid :: mids) (by omega)
        · simp only [hl3, decide_false, Bool.false_eq_true, ↓reduceIte]
          apply congrArg (Bind.bind _); funext mid
          apply congrArg (Bind.bind _); funext top
          simpa [hl3] using ih (ci + 1) cached' (top :: eps) (mid :: mids) (by omega)
    unfold sgWotsChains wotsLeafChainsGo; dsimp only
    by_cases hpar : ci % 2 = 0
    · simp only [hpar, ↓reduceIte, bind_assoc, pure_bind]
      change (hQuery _ >>= _) = (hQuery _ >>= _)
      rw [sgWotsPrfQuery_eq]
      apply congrArg (Bind.bind _); funext ans
      rw [seedNode_eq_zeroExtend_sg]
      exact hbody _ _
    · simp only [hpar, ↓reduceIte, pure_bind, seedNode_eq_zeroExtend_sg]
      exact hbody _ _

private theorem sgBuildLeaf_eq (skSeed : BitVec 128) (l tree leaf : Nat) (hl : l < 4)
    (isTarget : Bool) (d : WotsDigits l) :
    sgBuildLeaf skSeed l tree leaf isTarget (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) =
    htBuildLeafM skSeed l tree leaf (if isTarget then some d else none) (isTarget && decide (l = 3)) := by
  unfold sgBuildLeaf htBuildLeafM
  rw [sgWotsChains_eq skSeed l tree leaf hl isTarget d (htL l) 0 0 [] [] (Nat.zero_add _)]
  apply congrArg (Bind.bind _); funext ⟨eps, sv⟩
  cases isTarget <;> by_cases hl3 : l = 3
  · subst hl3; simp only [Bool.false_eq_true, Bool.false_and, Option.isSome_none, ↓reduceIte, decide_true]
    change (hQuery _ >>= _) = (hQuery _ >>= _); rw [sgWotsPkQuery_eq]
  · simp only [hl3, Bool.false_eq_true, Bool.false_and, Option.isSome_none, ↓reduceIte, decide_false]
    change (hQuery _ >>= _) = (hQuery _ >>= _); rw [sgWotsPkQuery_eq]
  · subst hl3; simp only [Bool.true_and, Option.isSome_some, ↓reduceIte, decide_true]
  · simp only [hl3, Bool.true_and, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, decide_false]
    change (hQuery _ >>= _) = (hQuery _ >>= _); rw [sgWotsPkQuery_eq]

private theorem wotsLeafChainsGo_none_eq (skSeed : BitVec 128) (l tree leaf : Nat) (skipTop : Bool) :
    ∀ rem ci cached eps {α : Type} (f : List Node → List Node → OracleComp HashSpec α),
      (do let (eps', sv) ← wotsLeafChainsGo skSeed l tree leaf none skipTop rem ci cached eps []
          f eps' sv) =
      (do let (eps', _) ← wotsLeafChainsGo skSeed l tree leaf none skipTop rem ci cached eps []
          f eps' []) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; rfl
  | succ rem ih =>
    intro ci cached eps α f
    unfold wotsLeafChainsGo; dsimp only
    by_cases hpar : ci % 2 = 0
    · simp only [hpar, ↓reduceIte, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext ans
      apply congrArg (Bind.bind _); funext top
      exact ih (ci + 1) (ans.extractLsb' 128 128) (top :: eps) f
    · simp only [hpar, ↓reduceIte, bind_assoc, pure_bind]
      apply congrArg (Bind.bind _); funext top
      exact ih (ci + 1) cached (top :: eps) f

private theorem htBuildLeafM_none_eq (skSeed : BitVec 128) (l tree leaf : Nat) (skipTop : Bool)
    {α : Type} (f : Node → List Node → OracleComp HashSpec α) :
    (do let (nd, sv) ← htBuildLeafM skSeed l tree leaf none skipTop
        f nd sv) =
    (do let (nd, _) ← htBuildLeafM skSeed l tree leaf none skipTop
        f nd []) := by
  unfold htBuildLeafM
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  exact wotsLeafChainsGo_none_eq skSeed l tree leaf skipTop (htL l) 0 0 []
    (fun eps sv => do let ans ← hQuery (wireWotsPk l tree leaf eps); f (merkleNodeOf ans) sv)

private theorem sgSubtree_eq_htSubtreeM (skSeed : BitVec 128) (l tree targetLeaf : Nat)
    (hl : l < 4) (htree3 : l = 3 → tree = 0) (d : WotsDigits l) :
    ∀ h (hh : h < htHeight l ∨ (l = 3 ∧ h = htHeight l)) (base : Nat),
      base < 2 ^ (htHeight l - h) →
      (l = 3 → targetLeaf / 2 ^ h ≠ base) →
      (do let r ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h base
          pure (r.node, r.auth, r.mids.getD [])) =
      (do let (nd, _, auth, sv) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h base
          pure (nd, auth, sv)) := by
  intro h
  induction h with
  | zero =>
    intro hh base hbase hno3
    simp only [sgSubtree, htSubtreeM, bind_assoc, pure_bind]
    have hpadIff : base ≥ htN l ↔ l = 3 ∧ base ≥ htN 3 := by
      constructor
      · intro hge
        have hl3 : l = 3 := by
          by_contra hne
          have hlt3 : l < 3 := by omega
          have hN : htN l = 2 ^ htHeight l := by
            rcases show l = 0 ∨ l = 1 ∨ l = 2 by omega with rfl | rfl | rfl <;> decide
          simp only [Nat.sub_zero] at hbase; omega
        exact ⟨hl3, by rw [← hl3]; exact hge⟩
      · rintro ⟨rfl, hge⟩; exact hge
    by_cases hpad : base ≥ htN l
    · have hp' : l = 3 ∧ base ≥ htN 3 := hpadIff.mp hpad
      have hl3 : l = 3 := hp'.1
      have htr0 : tree = 0 := htree3 hl3
      simp only [hpad, hp', and_self, ↓reduceIte, padLeafM, bind_assoc, pure_bind]
      change (hQuery _ >>= _) = (hQuery _ >>= _)
      rw [sgWotsPrfQuery_eq, hl3, htr0]
      apply congrArg (Bind.bind _); funext pAns
      change (hQuery _ >>= _) = (hQuery _ >>= _)
      have hqp : sgPadLeafQuery 3 0 base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) =
          wirePadLeaf base (pAns.extractLsb' 0 128) (pAns.extractLsb' 128 128) := by
        unfold sgPadLeafQuery wirePadLeaf TAG_WOTS_PK
        apply mkQuery_congr; intro k _
        match k with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
      rw [hqp]; rfl
    · have hp' : ¬ (l = 3 ∧ base ≥ htN 3) := fun h => hpad (hpadIff.mpr h)
      simp only [hpad, hp', ↓reduceIte]
      by_cases hl3 : l = 3
      · subst hl3
        have hne : base ≠ targetLeaf := Ne.symm (by simpa using hno3 rfl)
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte,
          show (none = some base) = False from eq_false (by simp),
          sgBuildLeaf_eq skSeed 3 tree base (by decide) false d, bind_assoc, pure_bind]
        simp only [Bool.false_and, ↓reduceIte]
        exact (htBuildLeafM_none_eq skSeed 3 tree base false (fun nd sv => pure (nd, [], sv))).symm
      · simp only [hl3, ↓reduceIte]
        by_cases heq : base = targetLeaf
        · subst heq
          simp only [decide_true, ↓reduceIte, sgBuildLeaf_eq skSeed l tree base hl true d, bind_assoc, pure_bind]
          simp only [hl3, decide_false, Bool.and_false, ↓reduceIte]
          apply congrArg (Bind.bind _); funext ⟨nd, sv⟩; rfl
        · have hne' : ¬ (some targetLeaf = some base) := by simp [Ne.symm heq]
          simp only [heq, hne', decide_false, Bool.false_eq_true, ↓reduceIte,
            sgBuildLeaf_eq skSeed l tree base hl false d, bind_assoc, pure_bind]
          simp only [Bool.false_and, ↓reduceIte]
          exact (htBuildLeafM_none_eq skSeed l tree base false (fun nd sv => pure (nd, [], sv))).symm
  | succ h ih =>
    intro hh base hbase hno3
    have hnotTop : ¬ (h + 1 = htHeight l ∧ l < 3) := by omega
    have hnotSkip : ¬ (l = 3 ∧ targetLeaf / 2 ^ (h + 1) = base) := fun ⟨h3, heq⟩ => hno3 h3 heq
    have hbase2 : 2 * base + 1 < 2 ^ (htHeight l - h) := by
      have hle : h + 1 ≤ htHeight l := by omega
      have hpow : 2 ^ (htHeight l - h) = 2 * 2 ^ (htHeight l - (h + 1)) := by
        rw [show htHeight l - h = (htHeight l - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    have hno3L : l = 3 → targetLeaf / 2 ^ h ≠ 2 * base := fun h3 heq =>
      hno3 h3 (by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, heq]; omega)
    have hno3R : l = 3 → targetLeaf / 2 ^ h ≠ 2 * base + 1 := fun h3 heq =>
      hno3 h3 (by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, heq]; omega)
    simp only [sgSubtree, htSubtreeM, hnotTop, hnotSkip, ↓reduceIte, bind_assoc, pure_bind]
    have hihL := ih (Or.inl (by omega)) (2 * base) (by omega) hno3L
    have hihR := ih (Or.inl (by omega)) (2 * base + 1) hbase2 hno3R
    have hLmap : ∀ (f : Node → List Node → List Node → OracleComp HashSpec (Node × List Node × List Node)),
        (do let rL ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base)
            f rL.node rL.auth (rL.mids.getD [])) =
        (do let (lt, _, authL, svL) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base)
            f lt authL svL) := by
      intro f
      have h1 : (do let rL ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base)
                    f rL.node rL.auth (rL.mids.getD [])) =
                (do let (lt, authL, svL) ← (do let rL ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base); pure (rL.node, rL.auth, rL.mids.getD []))
                    f lt authL svL) := by simp [bind_assoc]
      rw [h1, hihL]; simp [bind_assoc]
    have hRmap : ∀ (f : Node → List Node → List Node → OracleComp HashSpec (Node × List Node × List Node)),
        (do let rR ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base + 1)
            f rR.node rR.auth (rR.mids.getD [])) =
        (do let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base + 1)
            f rt authR svR) := by
      intro f
      have h1 : (do let rR ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base + 1)
                    f rR.node rR.auth (rR.mids.getD [])) =
                (do let (rt, authR, svR) ← (do let rR ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base + 1); pure (rR.node, rR.auth, rR.mids.getD []))
                    f rt authR svR) := by simp [bind_assoc]
      rw [h1, hihR]; simp [bind_assoc]
    trans (do
      let (lt, _, authL, svL) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base)
      let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base + 1)
      let ans ← hQuery (wireHtNode l tree h base lt rt)
      pure (merkleNodeOf ans,
        if targetLeaf / 2 ^ h = 2 * base then authL ++ [rt]
        else if targetLeaf / 2 ^ h = 2 * base + 1 then authR ++ [lt] else [],
        if targetLeaf / 2 ^ h = 2 * base then svL
        else if targetLeaf / 2 ^ h = 2 * base + 1 then svR else []))
    · trans (do
        let rL ← sgSubtree skSeed l tree targetLeaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h (2 * base)
        let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base + 1)
        let ans ← hQuery (wireHtNode l tree h base rL.node rt)
        pure (merkleNodeOf ans,
          if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rt]
          else if targetLeaf / 2 ^ h = 2 * base + 1 then authR ++ [rL.node] else [],
          if targetLeaf / 2 ^ h = 2 * base then rL.mids.getD []
          else if targetLeaf / 2 ^ h = 2 * base + 1 then svR else []))
      · apply congrArg (Bind.bind _); funext rL
        have h2 := hRmap (fun rt authR svR => do
          let ans ← hQuery (wireHtNode l tree h base rL.node rt)
          pure (merkleNodeOf ans,
            if targetLeaf / 2 ^ h = 2 * base then rL.auth ++ [rt]
            else if targetLeaf / 2 ^ h = 2 * base + 1 then authR ++ [rL.node] else [],
            if targetLeaf / 2 ^ h = 2 * base then rL.mids.getD []
            else if targetLeaf / 2 ^ h = 2 * base + 1 then svR else []))
        rw [← h2]; apply congrArg (Bind.bind _); funext rR
        change (hQuery _ >>= _) = (hQuery _ >>= _)
        rw [sgHtNodeQuery_eq]; apply congrArg (Bind.bind _); funext ans
        split_ifs <;> rfl
      · exact hLmap (fun lt authL svL => do
          let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (if l = 3 then none else some targetLeaf) (if l = 3 then none else some d) h (2 * base + 1)
          let ans ← hQuery (wireHtNode l tree h base lt rt)
          pure (merkleNodeOf ans,
            if targetLeaf / 2 ^ h = 2 * base then authL ++ [rt]
            else if targetLeaf / 2 ^ h = 2 * base + 1 then authR ++ [lt] else [],
            if targetLeaf / 2 ^ h = 2 * base then svL
            else if targetLeaf / 2 ^ h = 2 * base + 1 then svR else []))
    · apply congrArg (Bind.bind _); funext ⟨lt, _, authL, svL⟩
      apply congrArg (Bind.bind _); funext ⟨rt, _, authR, svR⟩
      apply congrArg (Bind.bind _); funext ans
      by_cases hl3 : l = 3
      · simp [hl3, hno3L hl3, hno3R hl3]
      · simp only [hl3, ↓reduceIte]; split_ifs <;> rfl

private theorem sgSubtree_eq_htTreeSkipM (skSeed : BitVec 128) (targetLeaf : Nat)
    (htgt : targetLeaf < htN 3) (d : WotsDigits 3) :
    ∀ h (hh : h ≤ htHeight 3) (base : Nat),
      base < 2 ^ (htHeight 3 - h) →
      targetLeaf / 2 ^ h = base →
      (do let r ← sgSubtree skSeed 3 0 targetLeaf (fun j => if h : j < htL 3 then (d ⟨j, h⟩).val else 0) h base
          pure (r.child.getD (0, 0), r.auth, r.mids.getD [])) =
      (do let (auth, sv) ← htTreeSkipM skSeed 3 0 targetLeaf d h base
          pure ((0, 0), auth, sv)) := by
  intro h
  induction h with
  | zero =>
    intro _ base _ heq
    have hbase : base = targetLeaf := by simpa using heq.symm
    subst hbase
    have hnotPad : ¬ (base ≥ htN 3) := by omega
    simp only [sgSubtree, htTreeSkipM, hnotPad, ↓reduceIte, decide_true,
      sgBuildLeaf_eq skSeed 3 0 base (by decide) true d, bind_assoc, pure_bind]
    simp only [decide_true, Bool.and_self, ↓reduceIte]
    apply congrArg (Bind.bind _); funext ⟨_, sv⟩; rfl
  | succ h ih =>
    intro hh base hbase heq
    have hnotTop : ¬ (h + 1 = htHeight 3 ∧ 3 < 3) := by omega
    have hskip : 3 = 3 ∧ targetLeaf / 2 ^ (h + 1) = base := ⟨rfl, heq⟩
    have hbase2 : 2 * base + 1 < 2 ^ (htHeight 3 - h) := by
      have hpow : 2 ^ (htHeight 3 - h) = 2 * 2 ^ (htHeight 3 - (h + 1)) := by
        rw [show htHeight 3 - h = (htHeight 3 - (h + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    simp only [sgSubtree, htTreeSkipM, hnotTop, hskip, and_self, Option.getD_none, ↓reduceIte, bind_assoc, pure_bind]
    have hpar : targetLeaf / 2 ^ h = 2 * base ∨ targetLeaf / 2 ^ h = 2 * base + 1 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at heq; omega
    rcases hpar with hL | hR
    · have hneR : targetLeaf / 2 ^ h ≠ 2 * base + 1 := by omega
      simp only [hL, ↓reduceIte]
      have hihL := ih (by omega) (2 * base) (by omega) hL
      have hsubR := sgSubtree_eq_htSubtreeM skSeed 3 0 targetLeaf (by decide) (fun _ => rfl) d h (Or.inl (by omega)) (2 * base + 1) hbase2 (fun _ => hneR)
      simp only [eq_self_iff_true, ↓reduceIte] at hsubR
      trans (do
        let rL ← sgSubtree skSeed 3 0 targetLeaf (fun j => if h : j < htL 3 then (d ⟨j, h⟩).val else 0) h (2 * base)
        let (rt, _, _, _) ← htSubtreeM skSeed 3 0 none none h (2 * base + 1)
        pure ((0, 0), rL.auth ++ [rt], rL.mids.getD []))
      · apply congrArg (Bind.bind _); funext rL
        trans (do let (rt, _, _) ← (do let rR ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base + 1); pure (rR.node, rR.auth, rR.mids.getD []))
                  pure ((0, 0), rL.auth ++ [rt], rL.mids.getD []))
        · simp
        · rw [hsubR]; simp
      · trans (do let (_, authL, svL) ← (do let rL ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base); pure (rL.child.getD (0, 0), rL.auth, rL.mids.getD []))
                  let (rt, _, _, _) ← htSubtreeM skSeed 3 0 none none h (2 * base + 1)
                  pure ((0, 0), authL ++ [rt], svL))
        · simp
        · rw [hihL]; simp
    · have hneL : targetLeaf / 2 ^ h ≠ 2 * base := by omega
      simp only [hneL, hR, show ¬ (2 * base + 1 = 2 * base) by omega, ↓reduceIte]
      have hsubL := sgSubtree_eq_htSubtreeM skSeed 3 0 targetLeaf (by decide) (fun _ => rfl) d h (Or.inl (by omega)) (2 * base) (by omega) (fun _ => hneL)
      simp only [eq_self_iff_true, ↓reduceIte] at hsubL
      have hihR := ih (by omega) (2 * base + 1) hbase2 hR
      trans (do
        let (lt, _, _, _) ← htSubtreeM skSeed 3 0 none none h (2 * base)
        let rR ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base + 1)
        pure ((0, 0), rR.auth ++ [lt], rR.mids.getD []))
      · trans (do let (lt, _, _) ← (do let rL ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base); pure (rL.node, rL.auth, rL.mids.getD []))
                  let rR ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base + 1)
                  pure ((0, 0), rR.auth ++ [lt], rR.mids.getD []))
        · simp
        · rw [hsubL]; simp
      · simp only [bind_assoc, pure_bind]
        apply congrArg (Bind.bind _); funext ⟨lt, _, _, _⟩
        trans (do let (_, authR, svR) ← (do let rR ← sgSubtree skSeed 3 0 targetLeaf (fun j => if hj : j < htL 3 then (d ⟨j, hj⟩).val else 0) h (2 * base + 1); pure (rR.child.getD (0, 0), rR.auth, rR.mids.getD []))
                  pure ((0, 0), authR ++ [lt], svR))
        · simp
        · rw [hihR]; simp

theorem sgSubtree_eq_htLayerSignM (skSeed : BitVec 128) (l tree leaf : Nat)
    (hl : l < 4) (htree3 : l = 3 → tree = 0) (hleaf : leaf < htN l) (d : WotsDigits l) :
    (do let r ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) (htHeight l) 0
        pure (r.child.getD (0, 0), r.auth, r.mids.getD [])) =
    htLayerSignM skSeed l tree leaf d := by
  have hleafPow : leaf < 2 ^ htHeight l := lt_of_lt_of_le hleaf (htN_le_pow l hl)
  have hdiv0 : leaf / 2 ^ htHeight l = 0 := Nat.div_eq_of_lt hleafPow
  by_cases hl3 : l < 3
  · simp only [htLayerSignM, hl3, ↓reduceIte, htTreeTopM]
    have hpos : 1 ≤ htHeight l := by
      rcases show l = 0 ∨ l = 1 ∨ l = 2 by omega with rfl | rfl | rfl <;> decide
    set h1 := htHeight l - 1
    have hhEq : htHeight l = h1 + 1 := by omega
    have hpow2 : 2 ^ (htHeight l - h1) = 2 := by rw [show htHeight l - h1 = 1 by omega]; rfl
    conv_lhs => rw [hhEq, sgSubtree]
    simp only [show h1 + 1 = htHeight l from hhEq.symm, hl3, and_self, ↓reduceIte, bind_assoc, pure_bind]
    have hsubL := sgSubtree_eq_htSubtreeM skSeed l tree leaf hl htree3 d h1 (Or.inl (by omega)) 0 (by rw [hpow2]; decide) (fun h3 => by omega)
    have hsubR := sgSubtree_eq_htSubtreeM skSeed l tree leaf hl htree3 d h1 (Or.inl (by omega)) 1 (by rw [hpow2]; decide) (fun h3 => by omega)
    simp only [show l ≠ 3 by omega, ↓reduceIte] at hsubL hsubR
    have hdiv1 : leaf / 2 ^ h1 = 0 ∨ leaf / 2 ^ h1 = 1 := by
      rw [hhEq, Nat.pow_succ] at hleafPow
      have hlt2 : leaf / 2 ^ h1 < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr (by rw [Nat.mul_comm]; exact hleafPow)
      cases hq : leaf / 2 ^ h1 with
      | zero => exact Or.inl rfl
      | succ k =>
        rw [hq] at hlt2
        have hk : k = 0 := by omega
        exact Or.inr (by omega)
    trans (do
      let (lt, _, authL, svL) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 0
      let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 1
      if leaf / 2 ^ h1 = 0 then pure ((lt, rt), authL ++ [rt], svL)
      else pure ((lt, rt), authR ++ [lt], svR))
    · have hA : ∀ (f : Node → List Node → List Node → OracleComp HashSpec ((Node × Node) × List Node × List Node)),
          (do let rL ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 0
              f rL.node rL.auth (rL.mids.getD [])) =
          (do let (lt, _, authL, svL) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 0
              f lt authL svL) := by
        intro f
        have h1' : (do let rL ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 0
                       f rL.node rL.auth (rL.mids.getD [])) =
                   (do let (lt, authL, svL) ← (do let rL ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 0; pure (rL.node, rL.auth, rL.mids.getD []))
                       f lt authL svL) := by simp [bind_assoc]
        rw [h1', hsubL]; simp [bind_assoc]
      have hB : ∀ (f : Node → List Node → List Node → OracleComp HashSpec ((Node × Node) × List Node × List Node)),
          (do let rR ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 1
              f rR.node rR.auth (rR.mids.getD [])) =
          (do let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 1
              f rt authR svR) := by
        intro f
        have h1' : (do let rR ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 1
                       f rR.node rR.auth (rR.mids.getD [])) =
                   (do let (rt, authR, svR) ← (do let rR ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 1; pure (rR.node, rR.auth, rR.mids.getD []))
                       f rt authR svR) := by simp [bind_assoc]
        rw [h1', hsubR]; simp [bind_assoc]
      trans (do
        let rL ← sgSubtree skSeed l tree leaf (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) h1 0
        let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 1
        if leaf / 2 ^ h1 = 0 then pure ((rL.node, rt), rL.auth ++ [rt], rL.mids.getD [])
        else pure ((rL.node, rt), authR ++ [rL.node], svR))
      · apply congrArg (Bind.bind _); funext rL
        have h2 := hB (fun rt authR svR =>
          if leaf / 2 ^ h1 = 0 then pure ((rL.node, rt), rL.auth ++ [rt], rL.mids.getD [])
          else pure ((rL.node, rt), authR ++ [rL.node], svR))
        rw [← h2]; apply congrArg (Bind.bind _); funext rR
        rcases hdiv1 with h0 | h1e
        · simp [h0]
        · simp [h1e]
      · exact hA (fun lt authL svL => do
          let (rt, _, authR, svR) ← htSubtreeM skSeed l tree (some leaf) (some d) h1 1
          if leaf / 2 ^ h1 = 0 then pure ((lt, rt), authL ++ [rt], svL)
          else pure ((lt, rt), authR ++ [lt], svR))
    · rfl
  · have hlEq3 : l = 3 := by omega
    have htr0 : tree = 0 := htree3 hlEq3
    subst hlEq3; subst htr0
    simp only [htLayerSignM, show ¬ (3 < 3) by decide, ↓reduceIte]
    exact sgSubtree_eq_htTreeSkipM skSeed leaf hleaf d (htHeight 3) le_rfl 0 (by simp) hdiv0

/-! ============================================================================
    SECTION 2: Literal `SG_CODE_start` Words (`224` insns) & Symbolic Blocks
    ============================================================================ -/

private def sgStartWords : List (BitVec 32) :=
  [ 0x000012b7#32, 0x00000313#32, 0x0062b023#32, 0x02003303#32,
    0x0062b423#32, 0x02803303#32, 0x0062b823#32, 0x03003303#32,
    0x0062bc23#32, 0x03803303#32, 0x0262b023#32, 0x04003303#32,
    0x0262b423#32, 0x04803303#32, 0x0262b823#32, 0x0202bc23#32,
    0x00028513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
    0x00000293#32, 0x00000073#32, 0x000012b7#32, 0x20028293#32,
    0x0002b403#32, 0x0082b483#32, 0x01f49493#32, 0x01f4d493#32,
    0x00000913#32, 0x000012b7#32, 0x26028293#32, 0x0002bc23#32,
    0x040009b7#32, 0x000012b7#32, 0x03003303#32, 0x0062bc23#32,
    0x03803303#32, 0x0262b023#32, 0x04003303#32, 0x0262b423#32,
    0x04803303#32, 0x0262b823#32, 0x0202bc23#32, 0x00100313#32,
    0x0062b023#32, 0x2d397063#32, 0x000012b7#32, 0x0082b423#32,
    0x0092b823#32, 0x00028513#32, 0x04000593#32, 0x00001637#32,
    0x24060613#32, 0x00000293#32, 0x00000073#32, 0x7e0000ef#32,
    0x04050863#32, 0x000012b7#32, 0x26028293#32, 0x0182b303#32,
    0x04030e63#32, 0x000012b7#32, 0x24028293#32, 0x0002b383#32,
    0x01b3d393#32, 0x00002e37#32, 0x880e0e13#32, 0x00431313#32,
    0x006e0eb3#32, 0x000e3f03#32, 0x008e3f83#32, 0x01e3df33#32,
    0x01ff0863#32, 0x010e0e13#32, 0xffde66e3#32, 0x0200006f#32,
    0x00140413#32, 0x00143293#32, 0x005484b3#32, 0x01f49493#32,
    0x01f4d493#32, 0x00190913#32, 0xf6dff06f#32, 0x000012b7#32,
    0x26028293#32, 0x0082b023#32, 0x0092b423#32, 0x0122b823#32,
    0x7d0000ef#32, 0x199000ef#32, 0x00000193#32, 0x00619293#32,
    0x01000337#32, 0xf0030313#32, 0x006282b3#32, 0x0282dd03#32,
    0x02a2d903#32, 0x02c2c983#32, 0x02d2ca03#32, 0x02e2ca83#32,
    0x0322db03#32, 0x0342db83#32, 0x0202bd83#32, 0x00100393#32,
    0x01a393b3#32, 0xfff38393#32, 0x00727c33#32, 0x01a254b3#32,
    0x00018413#32, 0x00100c93#32, 0x00001337#32, 0x38030313#32,
    0x00033383#32, 0x00833e03#32, 0x01033e83#32, 0x02033703#32,
    0x02833783#32, 0x03033803#32, 0x00001337#32, 0x00933423#32,
    0x00733823#32, 0x01c33c23#32, 0x02e33023#32, 0x02f33423#32,
    0x02033823#32, 0x02033c23#32, 0x00a00293#32, 0x00819393#32,
    0x0072e2b3#32, 0x00cc1393#32, 0x0072e2b3#32, 0x030e9393#32,
    0x0072e2b3#32, 0x03181393#32, 0x0072e2b3#32, 0xff010113#32,
    0x00513023#32, 0x00013423#32, 0x00813303#32, 0x0bb37863#32,
    0x00013283#32, 0x01831393#32, 0x0072e2b3#32, 0x00001e37#32,
    0x005e3023#32, 0x000e0513#32, 0x04000593#32, 0x00001637#32,
    0x20060613#32, 0x00000293#32, 0x00000073#32, 0x00018513#32,
    0x744000ef#32, 0x00051a63#32, 0x00813303#32, 0x00130313#32,
    0x00613423#32, 0xfb5ff06f#32, 0x00813303#32, 0x01010113#32,
    0x00319293#32, 0x000013b7#32, 0x34038393#32, 0x007282b3#32,
    0x0062b023#32, 0x000d0513#32, 0x00000593#32, 0x56c010ef#32,
    0x00048213#32, 0x00118193#32, 0x00400293#32, 0xec51e0e3#32,
    0x000012b7#32, 0x26028293#32, 0x0002b703#32, 0x0082b783#32,
    0x00000813#32, 0x0b100513#32, 0x21c000ef#32, 0x300000ef#32,
    0x00100293#32, 0x00000513#32, 0x00000073#32, 0x01010113#32,
    0x000012b7#32, 0x26028293#32, 0x0182b303#32, 0x00130393#32,
    0x00b00e13#32, 0x087e6063#32, 0x0072bc23#32, 0x00000393#32,
    0x02018063#32, 0x00900393#32, 0x00100e13#32, 0x01c18a63#32,
    0x01300393#32, 0x00200e13#32, 0x01c18463#32, 0x01c00393#32,
    0x00001e37#32, 0x240e0e13#32, 0x000e3e03#32, 0x01be5e13#32,
    0x007e5eb3#32, 0x00431313#32, 0x00002e37#32, 0x880e0e13#32,
    0x01c30333#32, 0x00733023#32, 0x01d33423#32, 0x0002b403#32,
    0x0082b483#32, 0x0102b903#32, 0x00140413#32, 0x00143293#32,
    0x005484b3#32, 0x01f49493#32, 0x01f4d493#32, 0x00190913#32,
    0xd11ff06f#32, 0x00100293#32, 0x00100513#32, 0x00000073#32 ]

set_option maxRecDepth 200000 in
private theorem sgStartWords_eq : SG_CODE_start = sgStartWords := rfl

private theorem codeAt_sgStart : CodeAt signImage SG_PC_start sgStartWords :=
  sgStartWords_eq ▸ codeAt_SG_start

private abbrev sgBlkPrfPre    : List (BitVec 32) := (sgStartWords.drop 0).take 21
private abbrev sgBlkPrfPost   : List (BitVec 32) := (sgStartWords.drop 22).take 10
private abbrev sgBlkHmsgSetup : List (BitVec 32) := (sgStartWords.drop 32).take 13
private abbrev sgBlkHmsgGuard : List (BitVec 32) := (sgStartWords.drop 45).take 1
private abbrev sgBlkHmsgPrep  : List (BitVec 32) := (sgStartWords.drop 46).take 8
private abbrev sgBlkBr56      : List (BitVec 32) := (sgStartWords.drop 56).take 1
private abbrev sgBlkBadPre    : List (BitVec 32) := (sgStartWords.drop 57).take 4
private abbrev sgBlkBadInit   : List (BitVec 32) := (sgStartWords.drop 61).take 8
private abbrev sgBlkBadStep   : List (BitVec 32) := (sgStartWords.drop 69).take 4
private abbrev sgBlkBadAdv    : List (BitVec 32) := (sgStartWords.drop 73).take 2
private abbrev sgBlkBadOk     : List (BitVec 32) := (sgStartWords.drop 75).take 1
private abbrev sgBlkHmsgNext  : List (BitVec 32) := (sgStartWords.drop 76).take 7
private abbrev sgBlkHmsgOk    : List (BitVec 32) := (sgStartWords.drop 83).take 5
private abbrev sgBlkLiGp0     : List (BitVec 32) := (sgStartWords.drop 90).take 1
private abbrev sgBlkHt0       : List (BitVec 32) := (sgStartWords.drop 91).take 4
private abbrev sgBlkHt1A      : List (BitVec 32) := (sgStartWords.drop 102).take 16
private abbrev sgBlkHt1B1     : List (BitVec 32) := (sgStartWords.drop 118).take 8
private abbrev sgBlkHt1B2     : List (BitVec 32) := (sgStartWords.drop 126).take 12
private abbrev sgBlkCtr0      : List (BitVec 32) := (sgStartWords.drop 138).take 2
private abbrev sgBlkCtr1      : List (BitVec 32) := (sgStartWords.drop 140).take 10
private abbrev sgBlkCtrMv     : List (BitVec 32) := (sgStartWords.drop 151).take 1
private abbrev sgBlkCtrBr     : List (BitVec 32) := (sgStartWords.drop 153).take 1
private abbrev sgBlkCtrNext   : List (BitVec 32) := (sgStartWords.drop 154).take 4
private abbrev sgBlkCtrOk     : List (BitVec 32) := (sgStartWords.drop 158).take 9
private abbrev sgBlkHtPost    : List (BitVec 32) := (sgStartWords.drop 168).take 4
private abbrev sgBlkFinPre    : List (BitVec 32) := (sgStartWords.drop 172).take 6
private abbrev sgBlkOk        : List (BitVec 32) := (sgStartWords.drop 180).take 2
private abbrev sgBlkRej0      : List (BitVec 32) := (sgStartWords.drop 183).take 7
private abbrev sgBlkRejL0     : List (BitVec 32) := (sgStartWords.drop 190).take 3
private abbrev sgBlkRejL1     : List (BitVec 32) := (sgStartWords.drop 193).take 3
private abbrev sgBlkRejL2     : List (BitVec 32) := (sgStartWords.drop 196).take 3
private abbrev sgBlkRejL3     : List (BitVec 32) := (sgStartWords.drop 199).take 1
private abbrev sgBlkShOkA     : List (BitVec 32) := (sgStartWords.drop 200).take 11
private abbrev sgBlkShOkB     : List (BitVec 32) := (sgStartWords.drop 211).take 10
private abbrev sgBlkFail      : List (BitVec 32) := (sgStartWords.drop 221).take 2

shrincs_block sgSymPrfPre    := symRun {} sgBlkPrfPre    0x1000#64 26
shrincs_block sgSymPrfPost   := symRun {} sgBlkPrfPost   0x1058#64 14
shrincs_block sgSymHmsgSetup := symRun {} sgBlkHmsgSetup 0x1080#64 18
shrincs_block sgSymHmsgGuard := symRun {} sgBlkHmsgGuard 0x10b4#64 4
shrincs_block sgSymHmsgPrep  := symRun {} sgBlkHmsgPrep  0x10b8#64 12
shrincs_block sgSymBr56      := symRun {} sgBlkBr56      0x10e0#64 4
shrincs_block sgSymBadPre    := symRun {} sgBlkBadPre    0x10e4#64 8
shrincs_block sgSymBadInit   := symRun {} sgBlkBadInit   0x10f4#64 12
shrincs_block sgSymBadStep   := symRun {} sgBlkBadStep   0x1114#64 8
shrincs_block sgSymBadAdv    := symRun {} sgBlkBadAdv    0x1124#64 6
shrincs_block sgSymBadOk     := symRun {} sgBlkBadOk     0x112c#64 4
shrincs_block sgSymHmsgNext  := symRun {} sgBlkHmsgNext  0x1130#64 12
shrincs_block sgSymHmsgOk    := symRun {} sgBlkHmsgOk    0x114c#64 10
shrincs_block sgSymLiGp0     := symRun {} sgBlkLiGp0     0x1168#64 4
shrincs_block sgSymHt0       := symRun {} sgBlkHt0       0x116c#64 8
shrincs_block sgSymHt1A      := symRun {} sgBlkHt1A      0x1198#64 22
shrincs_block sgSymHt1B1     := symRun {} sgBlkHt1B1     0x11d8#64 12
shrincs_block sgSymHt1B2     := symRun {} sgBlkHt1B2     0x11f8#64 16
shrincs_block sgSymCtr0      := symRun {} sgBlkCtr0      0x1228#64 6
shrincs_block sgSymCtr1      := symRun {} sgBlkCtr1      0x1230#64 14
shrincs_block sgSymCtrMv     := symRun {} sgBlkCtrMv     0x125c#64 4
shrincs_block sgSymCtrBr     := symRun {} sgBlkCtrBr     0x1264#64 4
shrincs_block sgSymCtrNext   := symRun {} sgBlkCtrNext   0x1268#64 8
shrincs_block sgSymCtrOk     := symRun {} sgBlkCtrOk     0x1278#64 14
shrincs_block sgSymHtPost    := symRun {} sgBlkHtPost    0x12a0#64 8
shrincs_block sgSymFinPre    := symRun {} sgBlkFinPre    0x12b0#64 10
shrincs_block sgSymOk        := symRun {} sgBlkOk        0x12d0#64 6
shrincs_block sgSymRej0      := symRun {} sgBlkRej0      0x12dc#64 12
shrincs_block sgSymRejL0     := symRun {} sgBlkRejL0     0x12f8#64 6
shrincs_block sgSymRejL1     := symRun {} sgBlkRejL1     0x1304#64 6
shrincs_block sgSymRejL2     := symRun {} sgBlkRejL2     0x1310#64 6
shrincs_block sgSymRejL3     := symRun {} sgBlkRejL3     0x131c#64 4
shrincs_block sgSymShOkA     := symRun {} sgBlkShOkA     0x1320#64 16
shrincs_block sgSymShOkB     := symRun {} sgBlkShOkB     0x134c#64 14
shrincs_block sgSymFail      := symRun {} sgBlkFail      0x1374#64 6

private theorem sg_sub (lo len : Nat) (hle : lo + len ≤ 224) :
    CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * lo)) ((sgStartWords.drop lo).take len) :=
  CodeAt.sub codeAt_sgStart lo len hle

private theorem sg_fetch_ecall (idx : Nat) (hw : sgStartWords[idx]? = some 0x00000073#32)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch signImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_sgStart idx 0x00000073#32 hw s hpc]; rfl

private theorem sg_jal_at (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : sgStartWords[idx]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    Steps signImage s 1 1 ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) :=
  Steps.of_jal_ra (by rw [CodeAt.fetch_at codeAt_sgStart idx w hw s hpc, hd])

private theorem sg_fail_steps (s : MachineState) (hpc : s.pc = SG_PC_sg_fail) :
    ∃ t : MachineState,
      Steps signImage s 2 2 t ∧
      t.pc = 0x137c#64 ∧
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hst := symRun_steps sgSymFail (by simpa [SG_PC_sg_fail] using sg_sub 221 2 (by decide)) s (by simpa [SG_PC_sg_fail] using hpc) trivial
  set t := sgSymFail.res.st.toState s (sgSymFail.res.pc.eval s) with ht
  have htpc : t.pc = 0x137c#64 := by simp only [ht, SymState.toState_pc, sgSymFail.res, E.eval]
  refine ⟨t, Steps.of_eq hst rfl rfl, htpc,
    sg_fetch_ecall 223 rfl t (by simpa using htpc),
    by simp only [ht, SymState.toState_getReg, sgSymFail.res, RegFile.get, E.eval],
    by simp only [ht, SymState.toState_getReg, sgSymFail.res, RegFile.get, E.eval]⟩

/-! ============================================================================
    SECTION 3: Cycle & Step Budgets (`< CYCLE_LIMIT = 2^36`)
    ============================================================================ -/

def SG_HMSG_STEP_BUDGET : Nat := 180
def SG_HMSG_CYC_BUDGET  : Nat := 251
def SG_CTR_STEP_BUDGET  : Nat := 465
def sgCtrCycBudget (l : Nat) : Nat := 210 + 22 * htL l
def SG_FTS_CYC_BUDGET   : Nat := 155000000

def sgHtLoopRemSteps : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let l := 4 - (rem + 1)
      sgHtLoopRemSteps rem + htMaxCtr l * SG_CTR_STEP_BUDGET + sgSubFuel (htHeight l) + 100

def sgHtLoopRemCycOk : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let l := 4 - (rem + 1)
      sgHtLoopRemCycOk rem + htMaxCtr l * sgCtrCycBudget l + sgSubCycles l (htHeight l) + 100

def sgHtLoopRemCycRej : Nat → Nat
  | 0 => 0
  | 1 => htMaxCtr 3 * sgCtrCycBudget 3 + 100
  | rem + 2 =>
      let l := 4 - (rem + 2)
      sgHtLoopRemCycRej (rem + 1) + htMaxCtr l * sgCtrCycBudget l + sgSubCycles l (htHeight l) + 100

def SG_ATTEMPT_MAX_STEPS : Nat :=
  FTS_SIGN_MAX_STEPS + sgHtLoopRemSteps 4 + 100000

def SG_ATTEMPT_REJ_CYC : Nat :=
  SG_FTS_CYC_BUDGET + sgHtLoopRemCycRej 4 + 500000

def SG_ATTEMPT_OK_CYC : Nat :=
  SG_FTS_CYC_BUDGET + sgHtLoopRemCycOk 4 + 500000

def SG_MAX_STEPS : Nat :=
  100 + M_FTS * SG_HMSG_STEP_BUDGET + (REJ_CAP + 1) * SG_ATTEMPT_MAX_STEPS

def SG_MAX_CYCLES : Nat :=
  1000 + M_FTS * SG_HMSG_CYC_BUDGET + REJ_CAP * SG_ATTEMPT_REJ_CYC + SG_ATTEMPT_OK_CYC

theorem sg_max_cycles_lt_limit : SG_MAX_CYCLES < CYCLE_LIMIT := by
  unfold SG_MAX_CYCLES SG_ATTEMPT_REJ_CYC SG_ATTEMPT_OK_CYC SG_HMSG_CYC_BUDGET SG_FTS_CYC_BUDGET
    sgHtLoopRemCycRej sgHtLoopRemCycOk sgCtrCycBudget sgSubCycles sgLeafMaxCycles
    M_FTS FTS_CTR_BITS REJ_CAP htMaxCtr htRadix htL htHeight CYCLE_LIMIT
  decide

theorem sg_max_steps_lt_limit : SG_MAX_STEPS + 1 ≤ CYCLE_LIMIT := by
  unfold SG_MAX_STEPS SG_ATTEMPT_MAX_STEPS sgHtLoopRemSteps SG_HMSG_STEP_BUDGET SG_CTR_STEP_BUDGET
    M_FTS FTS_CTR_BITS REJ_CAP htMaxCtr htRadix htHeight sgSubFuel FTS_SIGN_MAX_STEPS CYCLE_LIMIT
  decide

private theorem sg_attempt_ok_cyc_ge : 500000 ≤ SG_ATTEMPT_OK_CYC := by
  unfold SG_ATTEMPT_OK_CYC; omega

/-! ============================================================================
    SECTION 4: Input & Loop State Predicates
    ============================================================================ -/

def SkPrfAt (s : MachineState) (skPrf : BitVec 128) : Prop :=
  s.getMem ADDR_SK_PRF = bv128Word skPrf 0 ∧
  s.getMem (ADDR_SK_PRF + 8#64) = bv128Word skPrf 1

def SgMsgAt (s : MachineState) (msg : Message) : Prop :=
  s.getMem ADDR_MSG = msgWord msg 0 ∧
  s.getMem (ADDR_MSG + 8#64) = msgWord msg 1 ∧
  s.getMem (ADDR_MSG + 16#64) = msgWord msg 2 ∧
  s.getMem (ADDR_MSG + 24#64) = msgWord msg 3

def SigZeroAt (s : MachineState) : Prop :=
  readBuffer s LAYOUT_SIG S_BYTES = 0

def BadListAt (s : MachineState) (bl : BadList) : Prop :=
  bl.length ≤ REJ_CAP ∧
  s.getMem (ADDR_RSTATE + 24#64) = BitVec.ofNat 64 bl.length ∧
  ∀ k (hk : k < bl.length),
    let e := bl[k]
    e.1 < D_LAYERS ∧ e.2 < 2 ^ 37 ∧
    s.getMem (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k)) = BitVec.ofNat 64 (htBitOffset e.1) ∧
    s.getMem (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k + 8)) = BitVec.ofNat 64 e.2

def HbufHMsgReady (s : MachineState) (msg : Message) : Prop :=
  s.getMem ADDR_HBUF = BitVec.ofNat 64 TAG_H_MSG ∧
  s.getMem (ADDR_HBUF + 24#64) = msgWord msg 0 ∧
  s.getMem (ADDR_HBUF + 32#64) = msgWord msg 1 ∧
  s.getMem (ADDR_HBUF + 40#64) = msgWord msg 2 ∧
  s.getMem (ADDR_HBUF + 48#64) = msgWord msg 3 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

def RStateSaved (s : MachineState) (r : RVal) (i : Nat) : Prop :=
  s.getMem ADDR_RSTATE = BitVec.ofNat 64 (r.toNat % 2 ^ 64) ∧
  s.getMem (ADDR_RSTATE + 8#64) = BitVec.ofNat 64 (r.toNat / 2 ^ 64) ∧
  s.getMem (ADDR_RSTATE + 16#64) = BitVec.ofNat 64 i

def FtsNarrOutAt (s : MachineState) (ftsS1 : Node) (ftsCh ftsAuth : List Node) : Prop :=
  NarrAt s 4 ftsS1 ∧
  ftsCh.length = 50 ∧ (∀ i : Fin 50, NarrAt s (5 + i.val) (ftsCh.getD i.val 0)) ∧
  ftsAuth.length = 3 ∧ (∀ i : Fin 3, NarrAt s (137 + i.val) (ftsAuth.getD i.val 0)) ∧
  InStep1 ftsS1 ∧ (∀ i : Fin 50, InChain (ftsCh.getD i.val 0)) ∧ (∀ i : Fin 3, InMerkle (ftsAuth.getD i.val 0))

def HtLayersPrefixAt (s : MachineState) (doneLayers : Nat)
    (s1s oths auths : List Node) (ctrs : List Nat) : Prop :=
  s1s.length = doneLayers ∧
  ctrs.length = doneLayers ∧
  oths.length = (List.range doneLayers).foldl (fun a j => a + (htL j - 1)) 0 ∧
  auths.length = (List.range doneLayers).foldl (fun a j => a + htHeight j) 0 ∧
  (∀ j (hj : j < doneLayers),
    j < D_LAYERS →
    s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (ctrs.reverse.getD j 0) ∧
    ctrs.reverse.getD j 0 < htMaxCtr j ∧
    NarrAt s j (s1s.getD j 0) ∧ InStep1 (s1s.getD j 0) ∧
    (∀ k < htL j - 1,
      let idx := (htChainBase j - 50) + k
      NarrAt s (NARR_HT_OTH_BASE j + k) (oths.getD idx 0) ∧ InChain (oths.getD idx 0)) ∧
    (∀ k < htHeight j,
      let idx := (htMerkleBase j - 3) + k
      NarrAt s (NARR_HT_AUTH_BASE j + k) (auths.getD idx 0) ∧ InMerkle (auths.getD idx 0)))

/-! ============================================================================
    SECTION 5: Symbolic Preservation Lemmas & `sg_ctr_loop` (`searchLoop`)
    ============================================================================ -/

private theorem sgMemNil_HmsgGuard : sgSymHmsgGuard.res.st.mem = [] := rfl
private theorem sgMemNil_Br56      : sgSymBr56.res.st.mem      = [] := rfl
private theorem sgMemNil_BadPre    : sgSymBadPre.res.st.mem    = [] := rfl
private theorem sgMemNil_BadInit   : sgSymBadInit.res.st.mem   = [] := rfl
private theorem sgMemNil_BadStep   : sgSymBadStep.res.st.mem   = [] := rfl
private theorem sgMemNil_BadAdv    : sgSymBadAdv.res.st.mem    = [] := rfl
private theorem sgMemNil_BadOk     : sgSymBadOk.res.st.mem     = [] := rfl
private theorem sgMemNil_HmsgNext  : sgSymHmsgNext.res.st.mem  = [] := rfl
private theorem sgMemNil_LiGp0     : sgSymLiGp0.res.st.mem     = [] := rfl
private theorem sgMemNil_Ht0       : sgSymHt0.res.st.mem       = [] := rfl
private theorem sgMemNil_Ht1A      : sgSymHt1A.res.st.mem      = [] := rfl
private theorem sgMemNil_Ctr0      : sgSymCtr0.res.st.mem      = [] := rfl
private theorem sgMemNil_CtrMv     : sgSymCtrMv.res.st.mem     = [] := rfl
private theorem sgMemNil_CtrBr     : sgSymCtrBr.res.st.mem     = [] := rfl
private theorem sgMemNil_HtPost    : sgSymHtPost.res.st.mem    = [] := rfl
private theorem sgMemNil_FinPre    : sgSymFinPre.res.st.mem    = [] := rfl
private theorem sgMemNil_Ok        : sgSymOk.res.st.mem        = [] := rfl
private theorem sgMemNil_Rej0      : sgSymRej0.res.st.mem      = [] := rfl
private theorem sgMemNil_RejL1     : sgSymRejL1.res.st.mem     = [] := rfl
private theorem sgMemNil_RejL2     : sgSymRejL2.res.st.mem     = [] := rfl
private theorem sgMemNil_RejL3     : sgSymRejL3.res.st.mem     = [] := rfl
private theorem sgMemNil_ShOkB     : sgSymShOkB.res.st.mem     = [] := rfl
private theorem sgMemNil_Fail      : sgSymFail.res.st.mem      = [] := rfl

private theorem sgMemOut_PrfPre    : memOutsideConst [(0x1000, 0x1040)] sgSymPrfPre.res.st.mem    = true := rfl
private theorem sgMemOut_PrfPost   : memOutsideConst [(0x1278, 0x1280)] sgSymPrfPost.res.st.mem   = true := rfl
private theorem sgMemOut_HmsgSetup : memOutsideConst [(0x1000, 0x1040)] sgSymHmsgSetup.res.st.mem = true := rfl
private theorem sgMemOut_HmsgPrep  : memOutsideConst [(0x1008, 0x1018)] sgSymHmsgPrep.res.st.mem  = true := rfl
private theorem sgMemOut_HmsgOk    : memOutsideConst [(0x1260, 0x1278)] sgSymHmsgOk.res.st.mem    = true := rfl
private theorem sgMemOut_Ctr1      : memOutsideConst [(0x1000, 0x1008)] sgSymCtr1.res.st.mem      = true := rfl

private def sgCtrClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem sgPres_Ctr0    : regFilePreserved sgCtrClob sgSymCtr0.res.st.regs    = true := rfl
private theorem sgPres_Ctr1    : regFilePreserved sgCtrClob sgSymCtr1.res.st.regs    = true := rfl
private theorem sgPres_CtrMv   : regFilePreserved sgCtrClob sgSymCtrMv.res.st.regs   = true := rfl
private theorem sgPres_CtrBr   : regFilePreserved sgCtrClob sgSymCtrBr.res.st.regs   = true := rfl
private theorem sgPres_CtrNext : regFilePreserved sgCtrClob sgSymCtrNext.res.st.regs = true := rfl

private def sgBadClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30, .x31]
private theorem sgPres_BadPre  : regFilePreserved sgBadClob sgSymBadPre.res.st.regs  = true := rfl
private theorem sgPres_BadInit : regFilePreserved sgBadClob sgSymBadInit.res.st.regs = true := rfl
private theorem sgPres_BadStep : regFilePreserved sgBadClob sgSymBadStep.res.st.regs = true := rfl
private theorem sgPres_BadAdv  : regFilePreserved sgBadClob sgSymBadAdv.res.st.regs  = true := rfl
private theorem sgPres_BadOk   : regFilePreserved sgBadClob sgSymBadOk.res.st.regs   = true := rfl

private theorem sgPres_HmsgGuard : regFilePreserved [] sgSymHmsgGuard.res.st.regs = true := rfl
private theorem sgPres_HmsgPrep  : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHmsgPrep.res.st.regs = true := rfl
private theorem sgPres_Br56      : regFilePreserved [] sgSymBr56.res.st.regs = true := rfl
private theorem sgPres_HmsgNext  : regFilePreserved [.x5, .x8, .x9, .x18] sgSymHmsgNext.res.st.regs = true := rfl
private theorem sgPres_HmsgOk    : regFilePreserved [.x5] sgSymHmsgOk.res.st.regs = true := rfl
private theorem sgPres_HmsgSetup : regFilePreserved [.x5, .x6, .x19] sgSymHmsgSetup.res.st.regs = true := rfl
private theorem sgMemOut_Ht1B1   : memOutsideConst [(0x1008, 0x1040)] sgSymHt1B1.res.st.mem = true := rfl
private theorem sgPres_Ht1B1     : regFilePreserved [.x6] sgSymHt1B1.res.st.regs = true := rfl
private theorem sgPres_Ht1B2     : regFilePreserved [.x2, .x5, .x7] sgSymHt1B2.res.st.regs = true := rfl

private theorem w0_hwots_or_ctr (l leaf ctr : Nat) (cL cR : Node)
    (hl : l < 4) (hleaf : leaf < 2 ^ 12) (hctr : ctr < 2 ^ 24) :
    ((((0xa#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
       (BitVec.ofNat 64 (nodeHiBit cL) <<< 48)) ||| (BitVec.ofNat 64 (nodeHiBit cR) <<< 49)) |||
       (BitVec.ofNat 64 ctr <<< 24) =
    BitVec.ofNat 64 (TAG_H_WOTS + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 +
      nodeHiBit cL * 2 ^ 48 + nodeHiBit cR * 2 ^ 49) := by
  have hbL : nodeHiBit cL < 2 := by unfold nodeHiBit; cases nodeHi cL <;> decide
  have hbR : nodeHiBit cR < 2 := by unfold nodeHiBit; cases nodeHi cR <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    show TAG_H_WOTS = 10 from rfl, hi, decide_true, Bool.true_and]
  have hadd_or : ∀ a b k, a < 2 ^ k → a + b * 2 ^ k = a ||| (b * 2 ^ k) := by
    intro a b k ha
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or]
    by_cases hjk : j < k
    · have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ j = a / 2 ^ j + b * 2 ^ (k - j) := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      have heven : 2 ∣ b * 2 ^ (k - j) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) b
      have htb1 : (a + b * 2 ^ k).testBit j = a.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
        rcases heven with ⟨q, hq⟩; rw [hq, Nat.add_mul_mod_self_left]
      have htb2 : (b * 2 ^ k).testBit j = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
        rcases heven with ⟨q, hq⟩; rw [hq, Nat.mul_mod_right]; rfl
      rw [htb1, htb2, Bool.or_false]
    · have hle : k ≤ j := by omega
      have ha0 : a.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
      have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
      have hdiv : (a + b * 2 ^ k) / 2 ^ j = (b * 2 ^ k) / 2 ^ j := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [ha0, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  have h1 := hadd_or 10 l 8 (by decide)
  have h2 := hadd_or (10 + l * 2 ^ 8) leaf 12 (by omega)
  have h3 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12) ctr 24 (by omega)
  have h4 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24) (nodeHiBit cL) 48 (by omega)
  have h5 := hadd_or (10 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 + nodeHiBit cL * 2 ^ 48) (nodeHiBit cR) 49 (by omega)
  rw [h5, h4, h3, h2, h1]
  have htest : ∀ n k, (n * 2 ^ k).testBit i = (decide (k ≤ i) && n.testBit (i - k)) := by
    intro n k
    by_cases hki : k ≤ i
    · have hdiv : n * 2 ^ k / 2 ^ i = n / 2 ^ (i - k) := by
        rw [show i = (i - k) + k by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_sub_cancel]
      simp only [hki, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, hdiv]
    · simp only [hki, decide_false, Bool.false_and, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heven : 2 ∣ n * 2 ^ (k - i) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) n
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]
      rcases heven with ⟨q, hq⟩; rw [hq, Nat.mul_mod_right]; rfl
  have hnot : ∀ k, (!decide (i < k)) = decide (k ≤ i) := fun k => by
    by_cases h : i < k <;> simp [h, show k ≤ i ↔ ¬i < k by omega]
  have hlt64 : ∀ k, decide (i - k < 64) = true := fun k => decide_eq_true (by omega)
  simp only [Nat.testBit_or, htest, hnot, hlt64, Bool.true_and]
  ac_rfl

private def sgCtrWorkRanges : List (Nat × Nat) :=
  [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368), (RODATA_LO - 8, RODATA_LO)]

private theorem sgCtrLoop_spec (l tree leaf : Nat) (hl : l < 4) (hleaf : leaf < 2 ^ 12) (cur : Node × Node) :
    let w0Base : Word :=
      (((0xa#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 (nodeHiBit cur.1) <<< 48)) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 49)
    let sp16 : Word := BitVec.ofNat 64 (RODATA_LO - 16)
    ∀ rem ctr (hsum : ctr + rem = htMaxCtr l) (s : MachineState),
      s.pc = SG_PC_sg_ctr_loop →
      s.getReg .x2 = sp16 →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) →
      s.getMem sp16 = w0Base →
      s.getMem (sp16 + 8#64) = BitVec.ofNat 64 ctr →
      s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree →
      s.getMem (ADDR_HBUF + 16#64) = nodeLo0 cur.1 →
      s.getMem (ADDR_HBUF + 24#64) = nodeLo1 cur.1 →
      s.getMem (ADDR_HBUF + 32#64) = nodeLo0 cur.2 →
      s.getMem (ADDR_HBUF + 40#64) = nodeLo1 cur.2 →
      s.getMem (ADDR_HBUF + 48#64) = 0#64 →
      s.getMem (ADDR_HBUF + 56#64) = 0#64 →
      RoDataAt s →
      SimRun signImage s
        (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) rem ctr)
        (rem * SG_CTR_STEP_BUDGET + 2)
        (fun t out c =>
          c.steps ≤ rem * SG_CTR_STEP_BUDGET + 2 ∧
          c.cycles ≤ rem * sgCtrCycBudget l + 2 ∧
          RegsPreserved sgCtrClob s t ∧
          MemEqOutside sgCtrWorkRanges s t ∧
          match out with
          | none => t.pc = SG_PC_sg_ht_rej
          | some (ctrL, d) =>
              ctrL < htMaxCtr l ∧
              ValidWots l d ∧
              t.pc = SG_PC_sg_ctr_ok ∧
              t.getMem (sp16 + 8#64) = BitVec.ofNat 64 ctrL ∧
              DigitsAt t l d ∧
              t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (Codebook.wotsStep1Idx l d)) := by
  intro w0Base sp16 rem
  have hsp16Val : accessValid sp16 8 = true := by unfold sp16 RODATA_LO; decide
  have hsp8Val  : accessValid (sp16 + 8#64) 8 = true := by unfold sp16 RODATA_LO; decide
  have hmaxLt24 : htMaxCtr l < 2 ^ 24 := htMaxCtr_lt l
  induction rem with
  | zero =>
    intro ctr hsum s hpc hsp hgp hs11 hw0 hctr _ _ _ _ _ _ _ _
    have hctrEq : ctr = htMaxCtr l := by omega
    have hst0 := symRun_steps sgSymCtr0 (by simpa [SG_PC_sg_ctr_loop] using sg_sub 138 2 (by decide)) s
      (by simpa [SG_PC_sg_ctr_loop] using hpc)
      (by simp only [Result.obligs, sgSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]; exact hsp8Val)
    set u0 := sgSymCtr0.res.st.toState s (sgSymCtr0.res.pc.eval s) with hu0
    have hu0pc : u0.pc = SG_PC_sg_ht_rej := by
      simp only [hu0, SymState.toState_pc, sgSymCtr0.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval, hsp, hctr, hs11, hctrEq]
      have hcmp : (!BitVec.ult (BitVec.ofNat 64 (htMaxCtr l)) (BitVec.ofNat 64 (htMaxCtr l))) = true := by
        simp [BitVec.ult]
      rw [hcmp]; rfl
    have hst0Eq : sgSymCtr0.res.steps = 2 ∧ sgSymCtr0.res.cycles = 2 := ⟨rfl, rfl⟩
    exact (SimRun.of_steps_val none (Steps.of_eq hst0 hst0Eq.1 hst0Eq.2)).conseq (by omega)
      (by
        rintro t out c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, SymState.regsPreserved sgPres_Ctr0 s _,
          fun a _ => SymState.memEq_of_nil sgMemNil_Ctr0 s _ a, hu0pc⟩)
  | succ rem ih =>
    intro ctr hsum s hpc hsp hgp hs11 hw0 hctr hb8 hb16 hb24 hb32 hb40 hb48 hb56 hro
    have hctrLt : ctr < htMaxCtr l := by omega
    have hctr24 : ctr < 2 ^ 24 := lt_trans hctrLt hmaxLt24
    -- 1. `sgBlkCtr0` (`[138..140)`) falls through to `0x1230`
    have hst0 := symRun_steps sgSymCtr0 (by simpa [SG_PC_sg_ctr_loop] using sg_sub 138 2 (by decide)) s
      (by simpa [SG_PC_sg_ctr_loop] using hpc)
      (by simp only [Result.obligs, sgSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]; exact hsp8Val)
    set u0 := sgSymCtr0.res.st.toState s (sgSymCtr0.res.pc.eval s) with hu0
    have hu0pc : u0.pc = 0x1230#64 := by
      simp only [hu0, SymState.toState_pc, sgSymCtr0.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval, hsp, hctr, hs11]
      have hcmp : (!BitVec.ult (BitVec.ofNat 64 ctr) (BitVec.ofNat 64 (htMaxCtr l))) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq]; omega
      rw [hcmp]; rfl
    have hreg0 : RegsPreserved sgCtrClob s u0 := SymState.regsPreserved sgPres_Ctr0 s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNil_Ctr0 s _
    have hu0_2 : u0.getReg .x2 = sp16 := (hreg0 .x2 (by decide)).trans hsp
    have hu0_6 : u0.getReg .x6 = BitVec.ofNat 64 ctr := by
      simp only [hu0, SymState.toState_getReg, sgSymCtr0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsp, hctr]
    -- 2. `sgBlkCtr1` (`[140..150)`) builds `HBUF[0]` and prepares `ecall` at `0x1258`
    have hst1 := symRun_steps sgSymCtr1 (by simpa using sg_sub 140 10 (by decide)) u0 hu0pc
      (by simp only [Result.obligs, sgSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_2]; exact hsp16Val)
    set u1 := sgSymCtr1.res.st.toState u0 (sgSymCtr1.res.pc.eval u0) with hu1
    have hu1pc : u1.pc = 0x1258#64 := by simp only [hu1, SymState.toState_pc, sgSymCtr1.res, E.eval]
    have hreg1 : RegsPreserved sgCtrClob u0 u1 := SymState.regsPreserved sgPres_Ctr1 u0 _
    have hmem01 : MemEqOutside [(0x1000, 0x1008)] s u1 := fun a ha => (memEqOutside_of_const sgMemOut_Ctr1 u0 _ a ha).trans (hmem0 a)
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp only [hu1, SymState.toState_getReg, sgSymCtr1.res, RegFile.get, E.eval]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp only [hu1, SymState.toState_getReg, sgSymCtr1.res, RegFile.get, E.eval, ADDR_HBUF]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp only [hu1, SymState.toState_getReg, sgSymCtr1.res, RegFile.get, E.eval]
    have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp only [hu1, SymState.toState_getReg, sgSymCtr1.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqEq : hashInput u1 = wireHWots l tree leaf ctr cur.1 cur.2 := by
      rw [hashInput_eq_mkQuery u1 ADDR_HBUF 1 (by decide) hu1_10 hu1_11 (by decide) (by decide)]
      unfold wireHWots; apply mkQuery_congr; intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hu1, SymState.toState_getMem, sgSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, BitVec.add_zero, ite_true, hu0_2, hu0_6, hmem0, hw0,
          show (24#64 : Word).toNat % 64 = 24 from rfl]
        exact w0_hwots_or_ctr l leaf ctr cur.1 cur.2 hl hleaf hctr24
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb8
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb16
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb24
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb32
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb40
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb48
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hb56
    have hstPre : Steps signImage s 12 12 u1 := by
      have h0 : sgSymCtr0.res.steps = 2 ∧ sgSymCtr0.res.cycles = 2 := ⟨rfl, rfl⟩
      have h1 : sgSymCtr1.res.steps = 10 ∧ sgSymCtr1.res.cycles = 10 := ⟨rfl, rfl⟩
      exact Steps.of_eq (hst0.trans hst1) (by omega) (by omega)
    have hHash := SimRun.steps_then hstPre (SimRun.of_hash (sg_fetch_ecall 150 rfl u1 (by simpa using hu1pc)) hu1_5 hhv hqEq)
    rw [searchLoop]
    refine (hHash.bind (m₂ := rem * SG_CTR_STEP_BUDGET + 452)
      (P₂ := fun _ _ _ t out c =>
        c.steps ≤ rem * SG_CTR_STEP_BUDGET + 452 ∧
        c.cycles ≤ rem * sgCtrCycBudget l + (22 * htL l + 68) ∧
        RegsPreserved sgCtrClob s t ∧
        MemEqOutside sgCtrWorkRanges s t ∧
        match out with
        | none => t.pc = SG_PC_sg_ht_rej
        | some (ctrL, d) =>
            ctrL < htMaxCtr l ∧
            ValidWots l d ∧
            t.pc = SG_PC_sg_ctr_ok ∧
            t.getMem (sp16 + 8#64) = BitVec.ofNat 64 ctrL ∧
            DigitsAt t l d ∧
            t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (Codebook.wotsStep1Idx l d))
      ?_).conseq (by unfold SG_CTR_STEP_BUDGET; omega) (by
        rintro t out _ ⟨u2, hwAns, c1, c2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, -, ⟨hs2, hc2, hrg, hmm, hout⟩, -, rfl⟩ _
        have hblk : (wireHWots l tree leaf ctr cur.1 cur.2).blocks = 1 := wireHWots_blocks ..
        exact ⟨by simp [ExecCost.add, SG_CTR_STEP_BUDGET] at hs2 ⊢; omega,
          by simp [ExecCost.add, sgCtrCycBudget, hblk, ORACLE_QUERY_RISCV_CYCLES, Nat.succ_mul] at hc2 ⊢; omega, hrg, hmm, hout⟩)
    intro u2 hwAns c1 ⟨c', ⟨hu2Eq, _⟩, _, _⟩ _
    subst hu2Eq
    have hreg01 : RegsPreserved sgCtrClob s u1 := hreg0.trans hreg1 (fun _ h => h) (fun _ h => h)
    have hreg02 : RegsPreserved sgCtrClob s (writeHash u1 hwAns) := fun r hr => by rw [writeHash_getReg]; exact hreg01 r hr
    have hu2pc : (writeHash u1 hwAns).pc = 0x125c#64 := by rw [writeHash_pc, hu1pc]; rfl
    have hmem12 : MemEqOutside [(0x1200, 0x1220)] u1 (writeHash u1 hwAns) :=
      writeHash_memEqOutside u1 hwAns ADDR_HOUT hu1_12 (by decide)
    have hhout2 : HoutAt (writeHash u1 hwAns) hwAns := by
      have hw := writeHash_getMem_words u1 hwAns ADDR_HOUT hu1_12 (by decide) (by decide)
      exact ⟨by simpa [BitVec.add_zero] using hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)⟩
    -- 3. `mv a0, gp` (`151`) + `jal decode_wots` (`152`) + `decodeWots_spec` + `bnez a0, sg_ctr_ok` (`153`)
    have hstMv := symRun_steps sgSymCtrMv (by simpa using sg_sub 151 1 (by decide)) (writeHash u1 hwAns) hu2pc trivial
    set u3 := sgSymCtrMv.res.st.toState (writeHash u1 hwAns) (sgSymCtrMv.res.pc.eval (writeHash u1 hwAns)) with hu3
    have hu3pc : u3.pc = 0x1260#64 := by simp only [hu3, SymState.toState_pc, sgSymCtrMv.res, E.eval]
    have hmem23 : ∀ a, u3.getMem a = (writeHash u1 hwAns).getMem a := SymState.memEq_of_nil sgMemNil_CtrMv _ _
    have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 l := by
      simp only [hu3, SymState.toState_getReg, sgSymCtrMv.res, RegFile.get, E.eval, hreg02 .x3 (by decide), hgp]
    have hstJalDW := sg_jal_at 152 0x744000ef#32 0x744#21 rfl rfl u3 (by simpa using hu3pc)
    set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x744#21) with hu4
    have hu4pc : u4.pc = SG_PC_decode_wots := by rw [hu4, pc_setPC, hu3pc]; decide
    have hu4_1 : u4.getReg .x1 = 0x1264#64 := by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3pc]; rfl
    have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 l := by
      rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_10]
    have hmem24 : ∀ a, u4.getMem a = (writeHash u1 hwAns).getMem a := fun a => by
      rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem23]
    have hro4 : RoDataAt u4 :=
      RoDataAt.of_memEqOutside
        (RoDataAt.of_memEqOutside hro hmem01 (by intro r hr; simp at hr; subst hr; simp [RODATA_LO]))
        (fun a ha => (hmem24 a).trans (hmem12 a ha))
        (by intro r hr; simp at hr; subst hr; simp [RODATA_LO])
    have hhout4 : HoutAt u4 hwAns := ⟨(hmem24 _).trans hhout2.1, (hmem24 _).trans hhout2.2.1,
      (hmem24 _).trans hhout2.2.2.1, (hmem24 _).trans hhout2.2.2.2⟩
    obtain ⟨u5, stDW, cycDW, hstDWLe, hcycDWLe, hstDW, hu5pc, hu5_10, hu5Dig, hregDW, hmemDW⟩ :=
      decodeWots_spec Base.codeAt_decodeWots_sign u4 hu4pc hro4 l hl hwAns hu4_10 hhout4
    have hu5pc' : u5.pc = 0x1264#64 := by rw [hu5pc, hu4_1]; decide
    have hstBr := symRun_steps sgSymCtrBr (by simpa using sg_sub 153 1 (by decide)) u5 hu5pc' trivial
    set u6 := sgSymCtrBr.res.st.toState u5 (sgSymCtrBr.res.pc.eval u5) with hu6
    have hmem56 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil sgMemNil_CtrBr u5 _
    have hreg06 : RegsPreserved sgCtrClob s u6 := fun r hr => by
      have hr1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
      have hrDW : r ∉ decodeWotsClob := by cases r <;> first | exact False.elim (hr (by decide)) | decide
      rw [SymState.regsPreserved sgPres_CtrBr u5 _ r hr, hregDW r hrDW, hu4, MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ hr1.symm, SymState.regsPreserved sgPres_CtrMv _ _ r hr, hreg02 r hr]
    have hmem06 : MemEqOutside sgCtrWorkRanges s u6 := fun a ha => by
      have haDW : ∀ r ∈ ([(0x1300, 0x1320), (0x1360, 0x1368)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
        fun r hr => ha r (by simp [sgCtrWorkRanges] at hr ⊢; tauto)
      have ha12 : ∀ r ∈ ([(0x1200, 0x1220)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
        fun r hr => ha r (by simp [sgCtrWorkRanges] at hr ⊢; tauto)
      have ha01 : ∀ r ∈ ([(0x1000, 0x1008)] : List (Nat × Nat)), a.toNat < r.1 ∨ r.2 ≤ a.toNat :=
        fun r hr => ha r (by simp [sgCtrWorkRanges] at hr ⊢; tauto)
      rw [hmem56, hmemDW a haDW, hmem24, hmem12 a ha12, hmem01 a ha01]
    have hstToU6 : Steps signImage (writeHash u1 hwAns) (stDW + 3) (cycDW + 3) u6 := by
      have hmv : sgSymCtrMv.res.steps = 1 ∧ sgSymCtrMv.res.cycles = 1 := ⟨rfl, rfl⟩
      have hbr : sgSymCtrBr.res.steps = 1 ∧ sgSymCtrBr.res.cycles = 1 := ⟨rfl, rfl⟩
      exact Steps.of_eq (((hstMv.trans hstJalDW).trans hstDW).trans hstBr) (by omega) (by omega)
    have hsp6_8 : u6.getMem (sp16 + 8#64) = BitVec.ofNat 64 ctr := by
      have hdisj : ∀ r ∈ ([(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368)] : List (Nat × Nat)),
          (sp16 + 8#64).toNat < r.1 ∨ r.2 ≤ (sp16 + 8#64).toNat := by
        intro r hr; right; unfold sp16 RODATA_LO; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide
      have haDW : ∀ r ∈ ([(0x1300, 0x1320), (0x1360, 0x1368)] : List (Nat × Nat)), (sp16 + 8#64).toNat < r.1 ∨ r.2 ≤ (sp16 + 8#64).toNat :=
        fun r hr => hdisj r (by simp at hr ⊢; tauto)
      have ha12 : ∀ r ∈ ([(0x1200, 0x1220)] : List (Nat × Nat)), (sp16 + 8#64).toNat < r.1 ∨ r.2 ≤ (sp16 + 8#64).toNat :=
        fun r hr => hdisj r (by simp at hr ⊢; tauto)
      have ha01 : ∀ r ∈ ([(0x1000, 0x1008)] : List (Nat × Nat)), (sp16 + 8#64).toNat < r.1 ∨ r.2 ≤ (sp16 + 8#64).toNat :=
        fun r hr => hdisj r (by simp at hr ⊢; tauto)
      rw [hmem56, hmemDW _ haDW, hmem24, hmem12 _ ha12, hmem01 _ ha01, hctr]
    cases hdec : decodeHWots l hwAns with
    | some d =>
      have hu6pc : u6.pc = SG_PC_sg_ctr_ok := by
        simp only [hu6, SymState.toState_pc, sgSymCtrBr.res, E.eval, CmpOp.eval, hu5_10, hdec, Option.isSome_some]; decide
      have hd5 := hu5Dig d hdec
      exact (SimRun.of_steps_val (some (ctr, d)) hstToU6).conseq (by omega)
        (by
          rintro t out c ⟨rfl, rfl, rfl⟩ _
          have hvw : ValidWots l d := by
            unfold decodeHWots at hdec; dsimp only at hdec
            split_ifs at hdec with h1 h2
            · injection hdec with hdeq; subst hdeq; exact h2
          exact ⟨by simp; omega, by simp; omega, hreg06, hmem06, hctrLt, hvw, hu6pc, hsp6_8,
            fun ci => by simp [MachineState.getByte, hmem56]; exact hd5.1 ci,
            by rw [hmem56]; exact hd5.2⟩)
    | none =>
      have hu6pc : u6.pc = 0x1268#64 := by
        simp only [hu6, SymState.toState_pc, sgSymCtrBr.res, E.eval, CmpOp.eval, hu5_10, hdec, Option.isSome_none]; decide
      have hu6_2 : u6.getReg .x2 = sp16 := (hreg06 .x2 (by decide)).trans hsp
      have hstNx := symRun_steps sgSymCtrNext (by simpa using sg_sub 154 4 (by decide)) u6 hu6pc
        (by simp only [Result.obligs, sgSymCtrNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu6_2]; exact hsp8Val)
      set u7 := sgSymCtrNext.res.st.toState u6 (sgSymCtrNext.res.pc.eval u6) with hu7
      have hu7pc : u7.pc = SG_PC_sg_ctr_loop := by simp only [hu7, SymState.toState_pc, sgSymCtrNext.res, E.eval]; rfl
      have hreg67 : RegsPreserved sgCtrClob u6 u7 := SymState.regsPreserved sgPres_CtrNext u6 _
      have hmem67 : MemEqOutside [(RODATA_LO - 8, RODATA_LO)] u6 u7 := SymState.memEqOutside u6 _ (by
        intro kv hkv addr had
        have hd := had (RODATA_LO - 8, RODATA_LO) List.mem_cons_self
        dsimp only [sgSymCtrNext.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; simp only [Addr.eval, E.eval, hu6_2]
        intro heq; have := congrArg BitVec.toNat heq
        simp only [sp16, RODATA_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at this hd; omega)
      have hmem07 : MemEqOutside sgCtrWorkRanges s u7 := fun a ha =>
        (hmem67 a (fun r hr => ha r (by simp [sgCtrWorkRanges] at hr ⊢; tauto))).trans (hmem06 a ha)
      have hreg07 : RegsPreserved sgCtrClob s u7 := hreg06.trans hreg67 (fun _ h => h) (fun _ h => h)
      have hu7Ctr : u7.getMem (sp16 + 8#64) = BitVec.ofNat 64 (ctr + 1) := by
        simp only [hu7, SymState.toState_getMem, sgSymCtrNext.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu6_2, ite_true, hsp6_8]
        exact bv_ofNat_add ctr 1
      have hkeep7 : ∀ a : Word, (∀ r ∈ sgCtrWorkRanges, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → u7.getMem a = s.getMem a := hmem07
      have hdisjH : ∀ off, 8 ≤ off → off ≤ 56 → ∀ r ∈ sgCtrWorkRanges, (ADDR_HBUF + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (ADDR_HBUF + BitVec.ofNat 64 off).toNat := by
        intro off ho1 ho2 r hr
        have ha : (ADDR_HBUF + BitVec.ofNat 64 off).toNat = 0x1000 + off := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HBUF]; omega
        rw [ha]; simp only [sgCtrWorkRanges, RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
      have hdisjSp0 : ∀ r ∈ sgCtrWorkRanges, sp16.toNat < r.1 ∨ r.2 ≤ sp16.toNat := by
        intro r hr; unfold sp16 RODATA_LO; simp only [sgCtrWorkRanges, RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      have hro7 : RoDataAt u7 :=
        RoDataAt.of_memEqOutside hro hmem07 (by
          intro r hr; simp only [sgCtrWorkRanges, RODATA_LO, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
      have hRec := ih (ctr + 1) (by omega) u7 hu7pc
        ((hreg07 .x2 (by decide)).trans hsp)
        ((hreg07 .x3 (by decide)).trans hgp)
        ((hreg07 .x27 (by decide)).trans hs11)
        ((hkeep7 _ hdisjSp0).trans hw0)
        hu7Ctr
        ((hkeep7 _ (hdisjH 8 (by decide) (by decide))).trans hb8)
        ((hkeep7 _ (hdisjH 16 (by decide) (by decide))).trans hb16)
        ((hkeep7 _ (hdisjH 24 (by decide) (by decide))).trans hb24)
        ((hkeep7 _ (hdisjH 32 (by decide) (by decide))).trans hb32)
        ((hkeep7 _ (hdisjH 40 (by decide) (by decide))).trans hb40)
        ((hkeep7 _ (hdisjH 48 (by decide) (by decide))).trans hb48)
        ((hkeep7 _ (hdisjH 56 (by decide) (by decide))).trans hb56)
        hro7
      have hnxEq : sgSymCtrNext.res.steps = 4 ∧ sgSymCtrNext.res.cycles = 4 := ⟨rfl, rfl⟩
      have hstToU7 : Steps signImage (writeHash u1 hwAns) (stDW + 7) (cycDW + 7) u7 :=
        Steps.of_eq (hstToU6.trans hstNx) (by omega) (by omega)
      exact (SimRun.steps_then hstToU7 hRec).conseq (by omega)
        (by
          rintro t out _ ⟨c', ⟨hs, hc, hrg, hmm, hout⟩, -, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
            hreg07.trans hrg (fun _ h => h) (fun _ h => h),
            fun a ha => (hmm a ha).trans (hmem07 a ha), hout⟩)

/-! ============================================================================
    SECTION 6: `sg_bad_chk` (`badSkip`) Refinement
    ============================================================================ -/

private theorem sgBadChk_spec (bl : BadList) (pos : Nat) (hpos : pos < 2 ^ 37)
    (hbl : bl.length ≤ REJ_CAP) :
    ∀ k (hk : k < bl.length) (s : MachineState),
      s.pc = SG_PC_sg_bad_chk →
      s.getReg .x7 = BitVec.ofNat 64 pos →
      s.getReg .x28 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) →
      s.getReg .x29 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length) →
      BadListAt s bl →
      ∃ t : MachineState, ∃ st : Nat,
        st ≤ (if (bl.drop k).any (fun e => pos / 2 ^ htBitOffset e.1 == e.2) then 6 * (bl.length - k) - 2 else 6 * (bl.length - k) + 1) ∧
        Steps signImage s st st t ∧
        t.pc = (if (bl.drop k).any (fun e => pos / 2 ^ htBitOffset e.1 == e.2) then SG_PC_sg_hmsg_next else SG_PC_sg_hmsg_ok) ∧
        RegsPreserved sgBadClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro k hk
  induction hrem : bl.length - k generalizing k with
  | zero => omega
  | succ rem ih =>
    intro s hpc h7 h28 h29 hbad
    have hke : bl[k].1 < D_LAYERS := (hbad.2.2 k hk).1
    have hke2 : bl[k].2 < 2 ^ 37 := (hbad.2.2 k hk).2.1
    have hshLt : htBitOffset bl[k].1 < 64 := by
      have : bl[k].1 = 0 ∨ bl[k].1 = 1 ∨ bl[k].1 = 2 ∨ bl[k].1 = 3 := by unfold D_LAYERS at hke; omega
      rcases this with h0 | h0 | h0 | h0 <;> simp [h0, htBitOffset]
    have hval0 : accessValid (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k)) 8 = true := by
      apply accessValid_of_nat
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST, MEMORY_BYTES]; unfold REJ_CAP at hbl; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; omega
    have hval8 : accessValid (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true := by
      have ha : ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) + 8#64 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k + 8) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_BAD_LIST, BitVec.toNat_add]; unfold REJ_CAP at hbl; omega
      rw [ha]; apply accessValid_of_nat
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST, MEMORY_BYTES]; unfold REJ_CAP at hbl; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; omega
    have hstStep := symRun_steps sgSymBadStep (by simpa [SG_PC_sg_bad_chk] using sg_sub 69 4 (by decide)) s
      (by simpa [SG_PC_sg_bad_chk] using hpc)
      (by simp only [Result.obligs, sgSymBadStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h28]; exact ⟨hval8, by simpa [BitVec.add_zero] using hval0⟩)
    set u0 := sgSymBadStep.res.st.toState s (sgSymBadStep.res.pc.eval s) with hu0
    have hreg0 : RegsPreserved sgBadClob s u0 := SymState.regsPreserved sgPres_BadStep s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNil_BadStep s _
    have ha8 : ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) + 8#64 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_BAD_LIST, BitVec.toNat_add]; unfold REJ_CAP at hbl; omega
    have hsrl : (BitVec.ofNat 64 pos >>> ((BitVec.ofNat 64 (htBitOffset bl[k].1)).toNat % 64)) =
        BitVec.ofNat 64 (pos / 2 ^ htBitOffset bl[k].1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : htBitOffset bl[k].1 < 2 ^ 64),
        Nat.mod_eq_of_lt hshLt, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : pos < 2 ^ 64))]
    have hdrop : bl.drop k = bl[k] :: bl.drop (k + 1) := List.drop_eq_getElem_cons hk
    have hstepEq : sgSymBadStep.res.steps = 4 ∧ sgSymBadStep.res.cycles = 4 := ⟨rfl, rfl⟩
    by_cases hhit : pos / 2 ^ htBitOffset bl[k].1 = bl[k].2
    · have hu0pc : u0.pc = SG_PC_sg_hmsg_next := by
        simp only [hu0, SymState.toState_pc, sgSymBadStep.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval,
          h7, h28, ha8, (hbad.2.2 k hk).2.2.1, (hbad.2.2 k hk).2.2.2, hsrl, hhit, beq_self_eq_true, ↓reduceIte]; rfl
      refine ⟨u0, 4, by rw [hdrop]; simp [hhit]; omega, Steps.of_eq hstStep hstepEq.1 hstepEq.2, ?_, hreg0, hmem0⟩
      rw [hdrop]; simp [hhit, hu0pc]
    · have hne : BitVec.ofNat 64 (pos / 2 ^ htBitOffset bl[k].1) ≠ BitVec.ofNat 64 bl[k].2 := by
        intro heq; apply hhit
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : pos < 2 ^ 64)),
          Nat.mod_eq_of_lt (by omega : bl[k].2 < 2 ^ 64)] at this
        exact this
      have hu0pc : u0.pc = 0x1124#64 := by
        simp only [hu0, SymState.toState_pc, sgSymBadStep.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval,
          h7, h28, ha8, (hbad.2.2 k hk).2.2.1, (hbad.2.2 k hk).2.2.2, hsrl, beq_eq_false_iff_ne.mpr hne,
          eq_false hne, ↓reduceIte]; rfl
      have hstAdv := symRun_steps sgSymBadAdv (by simpa using sg_sub 73 2 (by decide)) u0 hu0pc trivial
      set u1 := sgSymBadAdv.res.st.toState u0 (sgSymBadAdv.res.pc.eval u0) with hu1
      have hreg1 : RegsPreserved sgBadClob s u1 := hreg0.trans (SymState.regsPreserved sgPres_BadAdv u0 _) (fun _ h => h) (fun _ h => h)
      have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sgMemNil_BadAdv u0 _ a).trans (hmem0 a)
      have hadvEq : sgSymBadAdv.res.steps = 2 ∧ sgSymBadAdv.res.cycles = 2 := ⟨rfl, rfl⟩
      have hu0_28 : u0.getReg .x28 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) := by
        simp only [hu0, SymState.toState_getReg, sgSymBadStep.res, RegFile.get, E.eval, h28]
      have hu0_29 : u0.getReg .x29 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length) := by
        simp only [hu0, SymState.toState_getReg, sgSymBadStep.res, RegFile.get, E.eval, h29]
      have hadd16 : ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k) + 16#64 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [ADDR_BAD_LIST, BitVec.toNat_add]; unfold REJ_CAP at hbl; omega
      cases rem with
      | zero =>
        have hkEnd : k + 1 = bl.length := by omega
        have hu1pc : u1.pc = 0x112c#64 := by
          simp only [hu1, SymState.toState_pc, sgSymBadAdv.res, E.eval, CmpOp.eval, BinOp.eval, hu0_28, hu0_29, hadd16, hkEnd]
          simp [BitVec.ult]
        have hstOk := symRun_steps sgSymBadOk (by simpa using sg_sub 75 1 (by decide)) u1 hu1pc trivial
        set t := sgSymBadOk.res.st.toState u1 (sgSymBadOk.res.pc.eval u1) with ht
        have htpc : t.pc = SG_PC_sg_hmsg_ok := by simp only [ht, SymState.toState_pc, sgSymBadOk.res, E.eval]; rfl
        have hokEq : sgSymBadOk.res.steps = 1 ∧ sgSymBadOk.res.cycles = 1 := ⟨rfl, rfl⟩
        refine ⟨t, 7, by rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simp [hhit],
          Steps.of_eq ((hstStep.trans hstAdv).trans hstOk) (by rw [hstepEq.1, hadvEq.1, hokEq.1]) (by rw [hstepEq.2, hadvEq.2, hokEq.2]), ?_,
          hreg1.trans (SymState.regsPreserved sgPres_BadOk u1 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil sgMemNil_BadOk u1 _ a).trans (hmem1 a)⟩
        rw [hdrop, List.drop_eq_nil_of_le (by omega)]; simp [hhit, htpc]
      | succ rem' =>
        have hkNext : k + 1 < bl.length := by omega
        have hu1pc : u1.pc = SG_PC_sg_bad_chk := by
          simp only [hu1, SymState.toState_pc, sgSymBadAdv.res, E.eval, CmpOp.eval, BinOp.eval, hu0_28, hu0_29, hadd16]
          have hlt : BitVec.ult (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * (k + 1))) (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length)) = true := by
            simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BAD_LIST, decide_eq_true_eq]
            unfold REJ_CAP at hbl; omega
          rw [hlt]; rfl
        have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 pos := by
          simp only [hu1, SymState.toState_getReg, sgSymBadAdv.res, RegFile.get, E.eval]
          simp only [hu0, SymState.toState_getReg, sgSymBadStep.res, RegFile.get, E.eval, h7]
        have hu1_28 : u1.getReg .x28 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * (k + 1)) := by
          simp only [hu1, SymState.toState_getReg, sgSymBadAdv.res, RegFile.get, E.eval, BinOp.eval, hu0_28, hadd16]
        have hu1_29 : u1.getReg .x29 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length) := by
          simp only [hu1, SymState.toState_getReg, sgSymBadAdv.res, RegFile.get, E.eval, hu0_29]
        have hbad1 : BadListAt u1 bl := ⟨hbad.1, (hmem1 _).trans hbad.2.1, fun j hj =>
          ⟨(hbad.2.2 j hj).1, (hbad.2.2 j hj).2.1, (hmem1 _).trans (hbad.2.2 j hj).2.2.1, (hmem1 _).trans (hbad.2.2 j hj).2.2.2⟩⟩
        obtain ⟨t, stR, hstRLe, hstR, htpc, hregR, hmemR⟩ := ih (k + 1) hkNext (by omega) u1 hu1pc hu1_7 hu1_28 hu1_29 hbad1
        have hbeqF : (pos / 2 ^ htBitOffset bl[k].1 == bl[k].2) = false := beq_eq_false_iff_ne.mpr hhit
        refine ⟨t, 6 + stR, by
            rw [hdrop]; simp only [List.any_cons, hbeqF, Bool.false_or]
            split_ifs at hstRLe ⊢ <;> omega,
          Steps.of_eq ((hstStep.trans hstAdv).trans hstR) (by rw [hstepEq.1, hadvEq.1]) (by rw [hstepEq.2, hadvEq.2]), ?_,
          hreg1.trans hregR (fun _ h => h) (fun _ h => h), fun a => (hmemR a).trans (hmem1 a)⟩
        rw [hdrop]; simp only [List.any_cons, hbeqF, Bool.false_or, htpc]


/-! ============================================================================
    SECTION 7: `sg_ht_loop` (`signHtLoopE`) Refinement
    ============================================================================ -/

private def SgEnvAt (s : MachineState) (skSeed skPrf : BitVec 128) (msg : Message) (bl : BadList) : Prop :=
  SkSeedAt s skSeed ∧ SkPrfAt s skPrf ∧ SgMsgAt s msg ∧ SigZeroAt s ∧ RoDataAt s ∧ BadListAt s bl

private theorem sgEnvAt_of_frame {s t : MachineState} {skSeed skPrf : BitVec 128} {msg : Message}
    {bl : BadList} {rs : List (Nat × Nat)}
    (henv : SgEnvAt s skSeed skPrf msg bl) (hmem : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs,
      (0x0b78 ≤ r.1) ∧
      (r.2 ≤ 0x1278 ∨ 0x1280 ≤ r.1) ∧
      (r.2 ≤ 0x1880 ∨ 0x1940 ≤ r.1) ∧
      r.2 ≤ RODATA_LO) :
    SgEnvAt t skSeed skPrf msg bl := by
  obtain ⟨hsk, hprf, hmsg, hsig, hro, hbad⟩ := henv
  have hkeep : ∀ a : Word, (a.toNat < 0x0b78 ∨ (0x1278 ≤ a.toNat ∧ a.toNat < 0x1280) ∨
      (0x1880 ≤ a.toNat ∧ a.toNat < 0x1940)) → t.getMem a = s.getMem a := by
    intro a ha
    apply hmem a
    intro r hr
    obtain ⟨h1, h2, h3, _⟩ := hdisj r hr
    rcases ha with hlt | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · left; omega
    · rcases h2 with h2a | h2b <;> [right; left] <;> omega
    · rcases h3 with h3a | h3b <;> [right; left] <;> omega
  refine ⟨⟨(hkeep _ (Or.inl (by decide))).trans hsk.1, (hkeep _ (Or.inl (by decide))).trans hsk.2⟩,
    ⟨(hkeep _ (Or.inl (by decide))).trans hprf.1, (hkeep _ (Or.inl (by decide))).trans hprf.2⟩,
    ⟨(hkeep _ (Or.inl (by decide))).trans hmsg.1, (hkeep _ (Or.inl (by decide))).trans hmsg.2.1,
     (hkeep _ (Or.inl (by decide))).trans hmsg.2.2.1, (hkeep _ (Or.inl (by decide))).trans hmsg.2.2.2⟩,
    ?_, RoDataAt.of_memEqOutside hro hmem (fun r hr => (hdisj r hr).2.2.2),
    ⟨hbad.1, (hkeep _ (Or.inr (Or.inl (by simp [ADDR_RSTATE])))).trans hbad.2.1, fun k hk => by
      have hbl := hbad.1
      have hk0 : 0x1880 ≤ (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k)).toNat ∧
          (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k)).toNat < 0x1940 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; unfold REJ_CAP at hbl; omega
      have hk8 : 0x1880 ≤ (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k + 8)).toNat ∧
          (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * k + 8)).toNat < 0x1940 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; unfold REJ_CAP at hbl; omega
      exact ⟨(hbad.2.2 k hk).1, (hbad.2.2 k hk).2.1,
        (hkeep _ (Or.inr (Or.inr hk0))).trans (hbad.2.2 k hk).2.2.1,
        (hkeep _ (Or.inr (Or.inr hk8))).trans (hbad.2.2 k hk).2.2.2⟩⟩⟩
  unfold SigZeroAt at hsig ⊢
  rw [readBuffer_eq_of_memEq s t LAYOUT_SIG S_BYTES (fun a ha1 ha2 =>
    hkeep a (Or.inl (by unfold LAYOUT_SIG at ha1; unfold LAYOUT_SIG S_BYTES at ha2; omega)))]
  exact hsig

private theorem rStateSaved_of_frame {s t : MachineState} {r : RVal} {i : Nat} {rs : List (Nat × Nat)}
    (hr : RStateSaved s r i) (hm : MemEqOutside rs s t)
    (hd : ∀ rng ∈ rs, rng.2 ≤ 0x1260 ∨ 0x1278 ≤ rng.1) : RStateSaved t r i := by
  have hk : ∀ off, off ≤ 16 → t.getMem (ADDR_RSTATE + BitVec.ofNat 64 off) = s.getMem (ADDR_RSTATE + BitVec.ofNat 64 off) := by
    intro off hoff; apply hm; intro rng hrng
    have ha : (ADDR_RSTATE + BitVec.ofNat 64 off).toNat = 0x1260 + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_RSTATE]; omega
    rw [ha]; rcases hd rng hrng with h1 | h2 <;> [right; left] <;> omega
  exact ⟨by simpa [BitVec.add_zero] using (hk 0 (by decide)).trans (by simpa [BitVec.add_zero] using hr.1),
    (hk 8 (by decide)).trans hr.2.1, (hk 16 (by decide)).trans hr.2.2⟩

private theorem digAt_of_frame {s t : MachineState} {dig : BitVec 256} {rs : List (Nat × Nat)}
    (hd : DigAt s dig) (hm : MemEqOutside rs s t)
    (hdisj : ∀ rng ∈ rs, rng.2 ≤ 0x1240 ∨ 0x1260 ≤ rng.1) : DigAt t dig := by
  have hk : ∀ off, off ≤ 24 → t.getMem (ADDR_DIG + BitVec.ofNat 64 off) = s.getMem (ADDR_DIG + BitVec.ofNat 64 off) := by
    intro off hoff; apply hm; intro rng hrng
    have ha : (ADDR_DIG + BitVec.ofNat 64 off).toNat = 0x1240 + off := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIG]; omega
    rw [ha]; rcases hdisj rng hrng with h1 | h2 <;> [right; left] <;> omega
  exact ⟨by simpa [BitVec.add_zero] using (hk 0 (by decide)).trans (by simpa [BitVec.add_zero] using hd.1),
    (hk 8 (by decide)).trans hd.2.1, (hk 16 (by decide)).trans hd.2.2.1, (hk 24 (by decide)).trans hd.2.2.2⟩

private theorem narrAt_of_memEq {s t : MachineState} {idx : Nat} {nd : Node}
    (hn : NarrAt s idx nd)
    (hk : ∀ off ≤ 16, t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off)) :
    NarrAt t idx nd :=
  ⟨by simpa [BitVec.add_zero] using (hk 0 (by decide)).trans (by simpa [BitVec.add_zero] using hn.1),
   (hk 8 (by decide)).trans hn.2.1, (hk 16 (by decide)).trans hn.2.2⟩

private theorem ftsNarrOutAt_of_frame {s t : MachineState} {ftsS1 : Node} {ftsCh ftsAuth : List Node}
    {rs : List (Nat × Nat)} (hf : FtsNarrOutAt s ftsS1 ftsCh ftsAuth) (hm : MemEqOutside rs s t)
    (hd : ∀ idx, (idx = 4 ∨ (5 ≤ idx ∧ idx < 55) ∨ (137 ≤ idx ∧ idx < 140)) →
      ∀ off ≤ 16, ∀ rng ∈ rs, (narrAddr idx + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (narrAddr idx + BitVec.ofNat 64 off).toNat) :
    FtsNarrOutAt t ftsS1 ftsCh ftsAuth :=
  ⟨narrAt_of_memEq hf.1 (fun off hoff => hm _ (hd 4 (Or.inl rfl) off hoff)),
   hf.2.1, fun i => narrAt_of_memEq (hf.2.2.1 i) (fun off hoff => hm _ (hd (5 + i.val) (Or.inr (Or.inl ⟨by omega, by omega⟩)) off hoff)),
   hf.2.2.2.1, fun i => narrAt_of_memEq (hf.2.2.2.2.1 i) (fun off hoff => hm _ (hd (137 + i.val) (Or.inr (Or.inr ⟨by omega, by omega⟩)) off hoff)),
   hf.2.2.2.2.2⟩

private theorem htLayersPrefixAt_of_frame {s t : MachineState} {done : Nat}
    {s1s oths auths : List Node} {ctrs : List Nat} {rs : List (Nat × Nat)}
    (hp : HtLayersPrefixAt s done s1s oths auths ctrs) (hm : MemEqOutside rs s t)
    (hctrD : ∀ j < done, j < D_LAYERS → ∀ rng ∈ rs, (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat)
    (hnarrD : ∀ j < done, j < D_LAYERS →
      ∀ idx, (idx = j ∨ (NARR_HT_OTH_BASE j ≤ idx ∧ idx < NARR_HT_OTH_BASE j + htL j - 1) ∨
              (NARR_HT_AUTH_BASE j ≤ idx ∧ idx < NARR_HT_AUTH_BASE j + htHeight j)) →
        ∀ off ≤ 16, ∀ rng ∈ rs, (narrAddr idx + BitVec.ofNat 64 off).toNat < rng.1 ∨ rng.2 ≤ (narrAddr idx + BitVec.ofNat 64 off).toNat) :
    HtLayersPrefixAt t done s1s oths auths ctrs := by
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun j hj hjl => ?_⟩
  have hprev := hp.2.2.2.2 j hj hjl
  refine ⟨(hm _ (hctrD j hj hjl)).trans hprev.1, hprev.2.1,
    narrAt_of_memEq hprev.2.2.1 (fun off hoff => hm _ (hnarrD j hj hjl j (Or.inl rfl) off hoff)),
    hprev.2.2.2.1,
    fun k hk => ⟨narrAt_of_memEq (hprev.2.2.2.2.1 k hk).1 (fun off hoff => hm _ (hnarrD j hj hjl (NARR_HT_OTH_BASE j + k) (Or.inr (Or.inl ⟨by omega, by omega⟩)) off hoff)), (hprev.2.2.2.2.1 k hk).2⟩,
    fun k hk => ⟨narrAt_of_memEq (hprev.2.2.2.2.2 k hk).1 (fun off hoff => hm _ (hnarrD j hj hjl (NARR_HT_AUTH_BASE j + k) (Or.inr (Or.inr ⟨by omega, by omega⟩)) off hoff)), (hprev.2.2.2.2.2 k hk).2⟩⟩

private theorem sgHtParamAddr_eq (l : Nat) (hl : l < 4) (off : Nat) (hoff : off < 64) :
    ((BitVec.ofNat 64 l <<< 6) + 0xffff00#64) + BitVec.ofNat 64 off =
    RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + off) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    (apply BitVec.eq_of_toNat_eq; simp only [RODATA_BASE, RODATA_LO, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega)

private theorem sg_ht_hdr_loads (l : Nat) (hl : l < 4) (s : MachineState)
    (hpc : s.pc = 0x117c#64)
    (h5 : s.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64)
    (hro : RoDataAt s) :
    ∃ t : MachineState,
      Steps signImage s 7 7 t ∧
      t.pc = 0x1198#64 ∧
      t.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 ∧
      t.getReg .x26 = BitVec.ofNat 64 (htHeight l) ∧
      t.getReg .x18 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x19 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x20 = BitVec.ofNat 64 (htWLo l) ∧
      t.getReg .x21 = BitVec.ofNat 64 (htLHi l) ∧
      t.getReg .x22 = BitVec.ofNat 64 (NARR_HT_OTH_BASE l) ∧
      t.getReg .x23 = BitVec.ofNat 64 (NARR_HT_AUTH_BASE l) ∧
      RegsPreserved [.x18, .x19, .x20, .x21, .x22, .x23, .x26] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hb := sgLayer_bounds l hl
  have hrp := ro_htParams ⟨l, hl⟩; simp only [Fin.val_mk] at hrp
  set base := (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 with hbase
  have hval2 : ∀ off, off < 64 → off % 2 = 0 → accessValid (base + BitVec.ofNat 64 off) 2 = true := by
    intro off hoff hal
    rw [hbase, sgHtParamAddr_eq l hl off hoff]
    apply accessValid_of_nat
    · rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; simp [RODATA_LO, MEMORY_BYTES]; omega
    · rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; simp [RODATA_LO]; omega
  have hval1 : ∀ off, off < 64 → accessValid (base + BitVec.ofNat 64 off) 1 = true := by
    intro off hoff
    rw [hbase, sgHtParamAddr_eq l hl off hoff]
    apply accessValid_of_nat
    · rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; simp [RODATA_LO, MEMORY_BYTES]; omega
    · exact Nat.mod_one _
  have hfetch : ∀ idx w, sgStartWords[idx]? = some w → ∀ u : MachineState,
      u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) → fetch signImage u = decodeInstruction w := fun idx w hw u hu =>
    CodeAt.fetch_at codeAt_sgStart idx w hw u hu
  have hs0 := Steps.of_lhu (rd := .x26) (rs1 := .x5) (off := 0x28#12)
    (by rw [hfetch 95 0x0282dd03#32 rfl s (by simpa using hpc)]; rfl)
    (by rw [h5, show signExtend12 0x28#12 = BitVec.ofNat 64 0x28 from rfl]; exact hval2 0x28 (by decide) (by decide))
  set u1 := (s.setReg .x26 ((s.getHalfword (s.getReg .x5 + signExtend12 0x28#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = 0x1180#64 := by rw [hu1]; change s.pc + 4#64 = 0x1180#64; rw [hpc]; decide
  have hu1_5 : u1.getReg .x5 = base := by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h5]
  have hu1m : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1 := Steps.of_lhu (rd := .x18) (rs1 := .x5) (off := 0x2a#12)
    (by rw [hfetch 96 0x02a2d903#32 rfl u1 (by simpa using hu1pc)]; rfl)
    (by rw [hu1_5, show signExtend12 0x2a#12 = BitVec.ofNat 64 0x2a from rfl]; exact hval2 0x2a (by decide) (by decide))
  set u2 := (u1.setReg .x18 ((u1.getHalfword (u1.getReg .x5 + signExtend12 0x2a#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = 0x1184#64 := by rw [hu2]; change u1.pc + 4#64 = 0x1184#64; rw [hu1pc]; decide
  have hu2_5 : u2.getReg .x5 = base := by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_5]
  have hu2m : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hu1m]
  have hs2 := Steps.of_lbu (rd := .x19) (rs1 := .x5) (off := 0x2c#12)
    (by rw [hfetch 97 0x02c2c983#32 rfl u2 (by simpa using hu2pc)]; rfl)
    (by rw [hu2_5, show signExtend12 0x2c#12 = BitVec.ofNat 64 0x2c from rfl]; exact hval1 0x2c (by decide))
  set u3 := (u2.setReg .x19 ((u2.getByte (u2.getReg .x5 + signExtend12 0x2c#12)).zeroExtend 64)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = 0x1188#64 := by rw [hu3]; change u2.pc + 4#64 = 0x1188#64; rw [hu2pc]; decide
  have hu3_5 : u3.getReg .x5 = base := by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_5]
  have hu3m : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hu2m]
  have hs3 := Steps.of_lbu (rd := .x20) (rs1 := .x5) (off := 0x2d#12)
    (by rw [hfetch 98 0x02d2ca03#32 rfl u3 (by simpa using hu3pc)]; rfl)
    (by rw [hu3_5, show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]; exact hval1 0x2d (by decide))
  set u4 := (u3.setReg .x20 ((u3.getByte (u3.getReg .x5 + signExtend12 0x2d#12)).zeroExtend 64)).setPC (u3.pc + 4#64) with hu4
  have hu4pc : u4.pc = 0x118c#64 := by rw [hu4]; change u3.pc + 4#64 = 0x118c#64; rw [hu3pc]; decide
  have hu4_5 : u4.getReg .x5 = base := by rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_5]
  have hu4m : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hu3m]
  have hs4 := Steps.of_lbu (rd := .x21) (rs1 := .x5) (off := 0x2e#12)
    (by rw [hfetch 99 0x02e2ca83#32 rfl u4 (by simpa using hu4pc)]; rfl)
    (by rw [hu4_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]; exact hval1 0x2e (by decide))
  set u5 := (u4.setReg .x21 ((u4.getByte (u4.getReg .x5 + signExtend12 0x2e#12)).zeroExtend 64)).setPC (u4.pc + 4#64) with hu5
  have hu5pc : u5.pc = 0x1190#64 := by rw [hu5]; change u4.pc + 4#64 = 0x1190#64; rw [hu4pc]; decide
  have hu5_5 : u5.getReg .x5 = base := by rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu4_5]
  have hu5m : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg, hu4m]
  have hs5 := Steps.of_lhu (rd := .x22) (rs1 := .x5) (off := 0x32#12)
    (by rw [hfetch 100 0x0322db03#32 rfl u5 (by simpa using hu5pc)]; rfl)
    (by rw [hu5_5, show signExtend12 0x32#12 = BitVec.ofNat 64 0x32 from rfl]; exact hval2 0x32 (by decide) (by decide))
  set u6 := (u5.setReg .x22 ((u5.getHalfword (u5.getReg .x5 + signExtend12 0x32#12)).zeroExtend 64)).setPC (u5.pc + 4#64) with hu6
  have hu6pc : u6.pc = 0x1194#64 := by rw [hu6]; change u5.pc + 4#64 = 0x1194#64; rw [hu5pc]; decide
  have hu6_5 : u6.getReg .x5 = base := by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu5_5]
  have hu6m : ∀ a, u6.getMem a = s.getMem a := fun a => by rw [hu6, MachineState.getMem_setPC, MachineState.getMem_setReg, hu5m]
  have hs6 := Steps.of_lhu (rd := .x23) (rs1 := .x5) (off := 0x34#12)
    (by rw [hfetch 101 0x0342db83#32 rfl u6 (by simpa using hu6pc)]; rfl)
    (by rw [hu6_5, show signExtend12 0x34#12 = BitVec.ofNat 64 0x34 from rfl]; exact hval2 0x34 (by decide) (by decide))
  set u7 := (u6.setReg .x23 ((u6.getHalfword (u6.getReg .x5 + signExtend12 0x34#12)).zeroExtend 64)).setPC (u6.pc + 4#64) with hu7
  have hu7pc : u7.pc = 0x1198#64 := by rw [hu7]; change u6.pc + 4#64 = 0x1198#64; rw [hu6pc]; decide
  have hu7_5 : u7.getReg .x5 = base := by rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6_5]
  have hu7m : ∀ a, u7.getMem a = s.getMem a := fun a => by rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg, hu6m]
  have hz16 : ∀ n, n < 2 ^ 16 → (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := fun n hn => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hz8 : ∀ n, n < 2 ^ 8 → (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := fun n hn => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hroH : ∀ u : MachineState, (∀ a, u.getMem a = s.getMem a) →
      ∀ off, off < 64 → off % 2 = 0 →
        u.getHalfword (base + BitVec.ofNat 64 off) = roU16 (400 + 64 * l + off) := by
    intro u hm off hoff hal
    rw [show u.getHalfword (base + BitVec.ofNat 64 off) = s.getHalfword (base + BitVec.ofNat 64 off) from by simp [MachineState.getHalfword, hm]]
    rw [hbase, sgHtParamAddr_eq l hl off hoff]
    exact roData_getHalfword hro _ (by omega) (by unfold RODATA_LEN; omega)
  have hroB : ∀ u : MachineState, (∀ a, u.getMem a = s.getMem a) →
      ∀ off, off < 64 →
        u.getByte (base + BitVec.ofNat 64 off) = roByte (400 + 64 * l + off) := by
    intro u hm off hoff
    rw [show u.getByte (base + BitVec.ofNat 64 off) = s.getByte (base + BitVec.ofNat 64 off) from by simp [MachineState.getByte, hm]]
    rw [hbase, sgHtParamAddr_eq l hl off hoff]
    exact roData_getByte hro _ (by unfold RODATA_LEN; omega)
  refine ⟨u7, Steps.of_eq ((((((hs0.trans hs1).trans hs2).trans hs3).trans hs4).trans hs5).trans hs6) rfl rfl,
    hu7pc, hu7_5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu7m⟩
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        h5, show signExtend12 0x28#12 = BitVec.ofNat 64 0x28 from rfl]
    rw [hroH s (fun _ => rfl) 0x28 (by decide) (by decide), hrp.2.2.2.2.2.1]; exact hz16 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu1_5, show signExtend12 0x2a#12 = BitVec.ofNat 64 0x2a from rfl]
    rw [hroH u1 hu1m 0x2a (by decide) (by decide), hrp.2.2.2.2.2.2.1]; exact hz16 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu2_5, show signExtend12 0x2c#12 = BitVec.ofNat 64 0x2c from rfl]
    rw [hroB u2 hu2m 0x2c (by decide), hrp.2.2.2.2.2.2.2.1]; exact hz8 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu3_5, show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]
    rw [hroB u3 hu3m 0x2d (by decide), hrp.2.2.2.2.2.2.2.2.1]; exact hz8 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu4_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]
    rw [hroB u4 hu4m 0x2e (by decide), hrp.2.2.2.2.2.2.2.2.2.1]; exact hz8 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu5_5, show signExtend12 0x32#12 = BitVec.ofNat 64 0x32 from rfl]
    rw [hroH u5 hu5m 0x32 (by decide) (by decide), hrp.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hz16 _ (by omega)
  · rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hu6_5, show signExtend12 0x34#12 = BitVec.ofNat 64 0x34 from rfl]
    rw [hroH u6 hu6m 0x34 (by decide) (by decide), hrp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hz16 _ (by omega)
  · intro r hr
    have hne : r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x26 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    simp only [hu7, hu6, hu5, hu4, hu3, hu2, hu1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.2.2.2.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.2.2.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.2.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.1.symm,
      MachineState.getReg_setReg_ne _ _ _ _ hne.2.2.2.2.2.2.symm]

private theorem wotsStep1Idx_unique_hit (l : Nat) (d : WotsDigits l) (hvw : ValidWots l d)
    (ci : Fin (htL l)) (hhit : (d ci).val = htBase l ci.val - 2) :
    Scheme.wotsStep1Idx l d = ci.val := by
  have huniq : ∀ cj : Fin (htL l), (d cj).val = htBase l cj.val - 2 → cj = ci := by
    intro cj hcj
    by_contra hne
    have hsub : ({ci, cj} : Finset (Fin (htL l))) ⊆ Finset.univ.filter (fun x : Fin (htL l) => (d x).val = htBase l x.val - 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at hcard
    have hle := hvw.2; unfold wotsStep1Count at hle; omega
  unfold Scheme.wotsStep1Idx
  have hfold : ∀ (n : Nat), n ≤ htL l →
      ((List.range n).foldl
        (fun a x => if h : x < htL l then if (d ⟨x, h⟩).val = htBase l x - 2 then x else a else a) 0) =
      (if ci.val < n then ci.val else 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hlt : n < htL l := by omega
      simp only [hlt, ↓reduceDIte]
      by_cases hcn : ci.val = n
      · subst hcn; simp [hhit, Nat.lt_irrefl]
      · have hneF : (⟨n, hlt⟩ : Fin (htL l)) ≠ ci := by intro h; apply hcn; exact (congrArg Fin.val h).symm
        have hno : (d ⟨n, hlt⟩).val ≠ htBase l n - 2 := fun h => hneF (huniq ⟨n, hlt⟩ h)
        simp only [hno, ↓reduceIte]
        by_cases hlt' : ci.val < n
        · simp [hlt', show ci.val < n + 1 by omega]
        · simp [hlt', show ¬ (ci.val < n + 1) by omega]
  simpa [ci.isLt] using hfold (htL l) le_rfl

private theorem removeAt_getD {α : Type} [Inhabited α] :
    ∀ (xs : List α) (i k : Nat), i < xs.length → k < xs.length - 1 →
      (removeAt i xs).getD k default = xs.getD (if k < i then k else k + 1) default
  | [], _, _, hi, _ => by simp at hi
  | _ :: _, 0, k, _, _ => by
    simp only [removeAt, Nat.not_lt_zero, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  | _ :: _, _ + 1, 0, _, _ => by
    simp only [removeAt, Nat.zero_lt_succ, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero]
  | _ :: xs, i + 1, k + 1, hi, hk => by
    simp only [removeAt, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have h1 := removeAt_getD xs i k (by simp at hi; omega) (by simp at hk; omega)
    simp only [List.getD_eq_getElem?_getD] at h1
    rw [h1]
    by_cases hki : k < i
    · simp [hki, show k + 1 < i + 1 by omega]
    · simp [hki, show ¬ (k + 1 < i + 1) by omega]

private theorem sg_mids_to_s1_oths (t : MachineState) (l : Nat) (hl : l < 4)
    (d : WotsDigits l) (hvw : ValidWots l d) (chains : List Node)
    (hlen : chains.length = htL l)
    (hnarr : SgMidsNarrAt t l (Scheme.wotsStep1Idx l d) chains)
    (hdom : SgMidsDom l (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) chains) :
    let i1 := Scheme.wotsStep1Idx l d
    NarrAt t l (chains.getD i1 0) ∧
    InStep1 (chains.getD i1 0) ∧
    (∀ k < htL l - 1,
      NarrAt t (NARR_HT_OTH_BASE l + k) ((removeAt i1 chains).getD k 0) ∧
      InChain ((removeAt i1 chains).getD k 0)) := by
  intro i1
  have hi1Lt : i1 < htL l := Scheme.wotsStep1Idx_lt hl d
  have hcsEq : ∀ ci, sgChainSteps l ci = htBase l ci - 1 := fun ci => sgChainSteps_eq l ci hl
  refine ⟨?_, ?_, ?_⟩
  · have hm := hnarr i1 (by omega); simp only [sgChainSlot, i1, ↓reduceIte] at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  · have hd := hdom i1 (by omega)
    split_ifs at hd
    · exact hd
    · exact inStep1_of_inChain hd
  · intro k hk
    have hrem := removeAt_getD chains i1 k (by omega) (by omega)
    change (removeAt i1 chains).getD k 0 = chains.getD (if k < i1 then k else k + 1) 0 at hrem
    rw [hrem]
    set ci := if k < i1 then k else k + 1 with hciDef
    have hciLt : ci < htL l := by simp only [hciDef]; split_ifs <;> omega
    have hciNe : ci ≠ i1 := by simp only [hciDef]; split_ifs <;> omega
    have hslot : sgChainSlot l i1 ci = NARR_HT_OTH_BASE l + k := by
      unfold sgChainSlot; simp only [hciNe, ↓reduceIte]
      by_cases hki : k < i1
      · simp [hciDef, hki]
      · simp only [hciDef, hki, ↓reduceIte, show ¬ (k + 1 < i1) by omega]; omega
    refine ⟨?_, ?_⟩
    · have hm := hnarr ci (by omega); rw [hslot] at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
    · have hd := hdom ci (by omega); simp only [hciLt, ↓reduceDIte, hcsEq ci] at hd
      have hneHit : (d ⟨ci, hciLt⟩).val ≠ htBase l ci - 2 := fun heq => hciNe (wotsStep1Idx_unique_hit l d hvw ⟨ci, hciLt⟩ heq).symm
      rw [if_neg (by omega)] at hd; exact hd

private theorem sg_ht_narr_disj_prev (l : Nat) (hl : l < 4) (sp : Word) (hspLo : 0x10000 ≤ sp.toNat) :
    ∀ idx, (idx = 4 ∨ (5 ≤ idx ∧ idx < 55) ∨ (137 ≤ idx ∧ idx < 140) ∨
            (∃ j < l, idx = j ∨ (NARR_HT_OTH_BASE j ≤ idx ∧ idx < NARR_HT_OTH_BASE j + htL j - 1) ∨
                      (NARR_HT_AUTH_BASE j ≤ idx ∧ idx < NARR_HT_AUTH_BASE j + htHeight j))) →
      ∀ off ≤ 24, ∀ r ∈ sgSubMemRanges l sp (htHeight l) true,
        (narrAddr idx + BitVec.ofNat 64 off).toNat < r.1 ∨ r.2 ≤ (narrAddr idx + BitVec.ofNat 64 off).toNat := by
  intro idx hidx off hoff r hr
  have hlt177 : idx < 177 := by
    rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j, hj, hju⟩
    · omega
    · omega
    · omega
    · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (rcases hju with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> simp [NARR_HT_OTH_BASE, NARR_HT_AUTH_BASE, htL, htHeight] at * <;> try omega)
  have haddr : (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
    rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [haddr]
  simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; omega
  · right; omega
  · right; omega
  · right; omega
  · right; omega
  · unfold sgLayerS1Range
    have hne : idx ≠ l := by
      rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j, hj, hju⟩
      · omega
      · omega
      · omega
      · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;>
          (rcases hju with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> simp [NARR_HT_OTH_BASE, NARR_HT_AUTH_BASE, htL, htHeight] at * <;> try omega)
    omega
  · unfold sgLayerOthRange
    have hout : idx < NARR_HT_OTH_BASE l ∨ NARR_HT_OTH_BASE l + htL l - 1 ≤ idx := by
      have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j, hj, hju⟩
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_OTH_BASE, htL] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_OTH_BASE, htL] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_OTH_BASE, htL] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;>
        (have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega;
         rcases hj4 with rfl | rfl | rfl | rfl <;> (try omega) <;>
         (rcases hju with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [NARR_HT_OTH_BASE, NARR_HT_AUTH_BASE, htL, htHeight] at * <;> omega))
    omega
  · unfold sgLayerAuthRange
    have hout : idx < NARR_HT_AUTH_BASE l ∨ NARR_HT_AUTH_BASE l + htHeight l ≤ idx := by
      have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨j, hj, hju⟩
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_AUTH_BASE, htHeight] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_AUTH_BASE, htHeight] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;> simp [NARR_HT_AUTH_BASE, htHeight] <;> omega
      · rcases hl4 with rfl | rfl | rfl | rfl <;>
        (have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega;
         rcases hj4 with rfl | rfl | rfl | rfl <;> (try omega) <;>
         (rcases hju with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> simp only [NARR_HT_OTH_BASE, NARR_HT_AUTH_BASE, htL, htHeight] at * <;> omega))
    omega
  · left; have hb := sgLayer_bounds l hl; omega

private theorem htLayerFold_oth (l : Nat) (hl : l < 4) :
    (List.range l).foldl (fun a j => a + (htL j - 1)) 0 = htChainBase l - 50 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem htLayerFold_auth (l : Nat) (hl : l < 4) :
    (List.range l).foldl (fun a j => a + htHeight j) 0 = htMerkleBase l - 3 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem sgHtStep_ranges_ok (l : Nat) (hl : l < 4) (sp : Word) (hspN : sp.toNat = RODATA_LO) :
    (∀ rng ∈ (0x1340 + 8 * l, 0x1340 + 8 * l + 8) :: sgSubMemRanges l sp (htHeight l) true,
      (0x0b78 ≤ rng.1) ∧ (rng.2 ≤ 0x1278 ∨ 0x1280 ≤ rng.1) ∧ (rng.2 ≤ 0x1880 ∨ 0x1940 ≤ rng.1) ∧ rng.2 ≤ RODATA_LO) ∧
    (∀ rng ∈ (0x1340 + 8 * l, 0x1340 + 8 * l + 8) :: sgSubMemRanges l sp (htHeight l) true,
      rng.2 ≤ 0x1260 ∨ 0x1278 ≤ rng.1) ∧
    (∀ rng ∈ (0x1340 + 8 * l, 0x1340 + 8 * l + 8) :: sgSubMemRanges l sp (htHeight l) true,
      rng.2 ≤ 0x1240 ∨ 0x1260 ≤ rng.1) ∧
    (∀ j < 4, ∀ rng ∈ sgSubMemRanges l sp (htHeight l) true,
      (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat) ∧
    (∀ j < l, ∀ rng ∈ (0x1340 + 8 * l, 0x1340 + 8 * l + 8) :: sgSubMemRanges l sp (htHeight l) true,
      (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat < rng.1 ∨ rng.2 ≤ (ADDR_CTRS + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hrb := sgLayerRanges_bounds l hl sp (by rw [hspN]; unfold RODATA_LO; decide)
  rw [hspN] at hrb; unfold RODATA_LO at hrb
  have hhtLe10 : htHeight l ≤ 10 := by
    rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rng hr
    simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ((try simp only [hspN, RODATA_LO]); omega)
  · intro rng hr
    simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ((try simp only [hspN, RODATA_LO]); omega)
  · intro rng hr
    simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ((try simp only [hspN, RODATA_LO]); omega)
  · intro j hj rng hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_CTRS, BitVec.toNat_ofNat]
    simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ((try simp only [hspN, RODATA_LO]); omega)
  · intro j hj rng hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_CTRS, BitVec.toNat_ofNat]
    simp only [sgSubMemRanges, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ((try simp only [hspN, RODATA_LO]); omega)

private def sgHtPosBound : Nat → Nat
  | 4 => HT_INST
  | 3 => 480 * 2 ^ 19
  | 2 => 480 * 2 ^ 9
  | 1 => 480
  | _ => 1

private theorem sg_ht_pre_u2 (l : Nat) (hl : l < 4) (remPos : Nat)
    (hremPosLt : remPos < 2 ^ 37) (hleafLt12 : remPos % 2 ^ htHeight l < 2 ^ 12)
    (cur : Node × Node) (s : MachineState)
    (hpc : s.pc = SG_PC_sg_ht_loop)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 l)
    (htp : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hro : RoDataAt s)
    (hchS : ChildAt s cur.1 cur.2) :
    let hlH := htHeight l
    let leaf := remPos % 2 ^ hlH
    let tree := remPos / 2 ^ hlH
    ∃ u2 : MachineState,
      Steps signImage s 27 27 u2 ∧
      u2.pc = 0x11d8#64 ∧
      u2.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      u2.getReg .x3 = BitVec.ofNat 64 l ∧
      u2.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) ∧
      SgTreeRegs u2 l tree leaf ∧
      (u2.getReg .x7 = nodeLo0 cur.1 ∧ u2.getReg .x28 = nodeLo1 cur.1 ∧
       u2.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1) ∧
       u2.getReg .x14 = nodeLo0 cur.2 ∧ u2.getReg .x15 = nodeLo1 cur.2 ∧
       u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2)) ∧
      (∀ a, u2.getMem a = s.getMem a) := by
  intro hlH leaf tree
  have hstH0 := symRun_steps sgSymHt0 (by simpa [SG_PC_sg_ht_loop] using sg_sub 91 4 (by decide)) s (by simpa [SG_PC_sg_ht_loop] using hpc) trivial
  set u0 := sgSymHt0.res.st.toState s (sgSymHt0.res.pc.eval s) with hu0
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNil_Ht0 s _
  have hu0pc : u0.pc = 0x117c#64 := by simp only [hu0, SymState.toState_pc, sgSymHt0.res, E.eval]
  have hu0_5 : u0.getReg .x5 = (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 := by
    simp only [hu0, SymState.toState_getReg, sgSymHt0.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (6#64 : Word).toNat % 64 = 6 from rfl]
  have hro0 : RoDataAt u0 := RoDataAt.of_memEqOutside (ranges := []) hro (fun a _ => hmem0 a) (by intro _ h; cases h)
  obtain ⟨u1, hstLd, hu1pc, hu1_5, hu1_26, hu1_18, hu1_19, hu1_20, hu1_21, hu1_22, hu1_23, hregLd, hmemLd⟩ :=
    sg_ht_hdr_loads l hl u0 hu0pc hu0_5 hro0
  have hmem01 : ∀ a, u1.getMem a = s.getMem a := fun a => (hmemLd a).trans (hmem0 a)
  have hu1_2 : u1.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
    rw [hregLd .x2 (by decide)]; simp only [hu0, SymState.toState_getReg, sgSymHt0.res, RegFile.get, E.eval]; exact hsp
  have hu1_3 : u1.getReg .x3 = BitVec.ofNat 64 l := by
    rw [hregLd .x3 (by decide)]; simp only [hu0, SymState.toState_getReg, sgSymHt0.res, RegFile.get, E.eval, hgp]
  have hu1_4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := by
    rw [hregLd .x4 (by decide)]; simp only [hu0, SymState.toState_getReg, sgSymHt0.res, RegFile.get, E.eval, htp]
  have hvalMaxCtr : accessValid (u1.getReg .x5 + 0x20#64) 8 = true := by
    rw [hu1_5, show (0x20#64 : Word) = BitVec.ofNat 64 0x20 from rfl, sgHtParamAddr_eq l hl 0x20 (by decide)]
    apply accessValid_of_nat
    · rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; simp [RODATA_LO, MEMORY_BYTES]; omega
    · rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; simp [RODATA_LO]; omega
  have hst1A := symRun_steps sgSymHt1A (by simpa using sg_sub 102 16 (by decide)) u1 hu1pc
    (by simp only [Result.obligs, sgSymHt1A.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact hvalMaxCtr)
  set u2 := sgSymHt1A.res.st.toState u1 (sgSymHt1A.res.pc.eval u1) with hu2
  have hmem02 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil sgMemNil_Ht1A u1 _ a).trans (hmem01 a)
  have hu2pc : u2.pc = 0x11d8#64 := by simp only [hu2, SymState.toState_pc, sgSymHt1A.res, E.eval]
  have hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_2]
  have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 l := by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_3]
  have hhlH910 : hlH = 9 ∨ hlH = 10 := by
    rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with rfl | rfl | rfl | rfl <;> decide
  have hleafEq : BitVec.ofNat 64 remPos &&& ((1#64 <<< ((BitVec.ofNat 64 hlH).toNat % 64)) + 0xffffffffffffffff#64) = BitVec.ofNat 64 leaf := by
    have hmask : (1#64 <<< ((BitVec.ofNat 64 hlH).toNat % 64)) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hlH - 1) := by
      rcases hhlH910 with h | h <;> (rw [h]; decide)
    rw [hmask]
    apply BitVec.eq_of_toNat_eq
    have hleaf64 : leaf < 2 ^ 64 := by change leaf < 2 ^ 12 at hleafLt12; omega
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : remPos < 2 ^ 64),
      Nat.mod_eq_of_lt (by rcases hhlH910 with h | h <;> (rw [h]; decide) : 2 ^ hlH - 1 < 2 ^ 64),
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hleaf64]
  have htreeEq : BitVec.ofNat 64 remPos >>> ((BitVec.ofNat 64 hlH).toNat % 64) = BitVec.ofNat 64 tree := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : remPos < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hlH < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hlH < 64),
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : remPos < 2 ^ 64))]
  have hu1MaxCtr : u1.getMem (u1.getReg .x5 + 0x20#64) = BitVec.ofNat 64 (htMaxCtr l) := by
    rw [hmem01, hu1_5, show (0x20#64 : Word) = BitVec.ofNat 64 0x20 from rfl, sgHtParamAddr_eq l hl 0x20 (by decide),
      roData_getMem hro _ (by omega) (by unfold RODATA_LEN; omega)]
    exact (ro_htParams ⟨l, hl⟩).2.2.2.2.1
  have hu2tr : SgTreeRegs u2 l tree leaf := by
    refine ⟨by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_3],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, BinOp.eval, hu1_4, hu1_26]; exact htreeEq,
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_18],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_19],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_20],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_21],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_22],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_23],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, BinOp.eval, hu1_4, hu1_26]; exact hleafEq,
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval],
      by simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, hu1_26]⟩
  have hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) := by
    simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hu1MaxCtr]
  have hu2_ch : u2.getReg .x7 = nodeLo0 cur.1 ∧ u2.getReg .x28 = nodeLo1 cur.1 ∧
      u2.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1) ∧
      u2.getReg .x14 = nodeLo0 cur.2 ∧ u2.getReg .x15 = nodeLo1 cur.2 ∧
      u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [hu2, SymState.toState_getReg, sgSymHt1A.res, RegFile.get, E.eval, Addr.eval, hmem01])
    · exact hchS.1.1
    · exact hchS.1.2.1
    · exact hchS.1.2.2
    · exact hchS.2.1
    · exact hchS.2.2.1
    · exact hchS.2.2.2
  have hstU2 : Steps signImage s 27 27 u2 := by
    have h0 : sgSymHt0.res.steps = 4 ∧ sgSymHt0.res.cycles = 4 := ⟨rfl, rfl⟩
    have h1a : sgSymHt1A.res.steps = 16 ∧ sgSymHt1A.res.cycles = 16 := ⟨rfl, rfl⟩
    exact Steps.of_eq ((hstH0.trans hstLd).trans hst1A) (by omega) (by omega)
  exact ⟨u2, hstU2, hu2pc, hu2_2, hu2_3, hu2_27, hu2tr, hu2_ch, hmem02⟩

private theorem sg_ht_pre_u3A (l tree leaf : Nat) (cur : Node × Node) (u2 : MachineState)
    (hu2pc : u2.pc = 0x11d8#64)
    (hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 l)
    (hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l))
    (hu2tr : SgTreeRegs u2 l tree leaf)
    (hu2_ch : u2.getReg .x7 = nodeLo0 cur.1 ∧ u2.getReg .x28 = nodeLo1 cur.1 ∧
      u2.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1) ∧
      u2.getReg .x14 = nodeLo0 cur.2 ∧ u2.getReg .x15 = nodeLo1 cur.2 ∧
      u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2)) :
    ∃ u2' : MachineState,
      Steps signImage u2 8 8 u2' ∧
      u2'.pc = 0x11f8#64 ∧
      u2'.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      u2'.getReg .x3 = BitVec.ofNat 64 l ∧
      u2'.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) ∧
      SgTreeRegs u2' l tree leaf ∧
      u2'.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1) ∧
      u2'.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2) ∧
      MemEqOutside [(0x1008, 0x1040)] u2 u2' ∧
      u2'.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
      u2'.getMem (ADDR_HBUF + 16#64) = nodeLo0 cur.1 ∧
      u2'.getMem (ADDR_HBUF + 24#64) = nodeLo1 cur.1 ∧
      u2'.getMem (ADDR_HBUF + 32#64) = nodeLo0 cur.2 ∧
      u2'.getMem (ADDR_HBUF + 40#64) = nodeLo1 cur.2 ∧
      u2'.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      u2'.getMem (ADDR_HBUF + 56#64) = 0#64 := by
  have hst := symRun_steps sgSymHt1B1 (by simpa using sg_sub 118 8 (by decide)) u2 hu2pc trivial
  set u2' := sgSymHt1B1.res.st.toState u2 (sgSymHt1B1.res.pc.eval u2) with hu2'
  have h1 : sgSymHt1B1.res.steps = 8 ∧ sgSymHt1B1.res.cycles = 8 := ⟨rfl, rfl⟩
  have hreg := SymState.regsPreserved sgPres_Ht1B1 u2 (sgSymHt1B1.res.pc.eval u2)
  have hmem : MemEqOutside [(0x1008, 0x1040)] u2 u2' := memEqOutside_of_const sgMemOut_Ht1B1 u2 _
  refine ⟨u2', Steps.of_eq hst h1.1 h1.2,
    by simp only [hu2', SymState.toState_pc, sgSymHt1B1.res, E.eval],
    (hreg .x2 (by decide)).trans hu2_2,
    (hreg .x3 (by decide)).trans hu2_3,
    (hreg .x27 (by decide)).trans hu2_27,
    sgTreeRegs_of_pres hu2tr hreg (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    (hreg .x29 (by decide)).trans hu2_ch.2.2.1,
    (hreg .x16 (by decide)).trans hu2_ch.2.2.2.2.2,
    hmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      hu2tr.2.1, ADDR_HBUF, show (0x1000#64 + 8#64 = 0x1008#64) from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      hu2_ch.1, ADDR_HBUF, show (0x1000#64 + 16#64 = 0x1010#64) from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      hu2_ch.2.1, ADDR_HBUF, show (0x1000#64 + 24#64 = 0x1018#64) from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      hu2_ch.2.2.2.1, ADDR_HBUF, show (0x1000#64 + 32#64 = 0x1020#64) from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      hu2_ch.2.2.2.2.1, ADDR_HBUF, show (0x1000#64 + 40#64 = 0x1028#64) from rfl]
    rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      ADDR_HBUF, show (0x1000#64 + 48#64 = 0x1030#64) from rfl]
    rw [if_neg (by decide), if_pos trivial]
  · simp only [hu2', SymState.toState_getMem, sgSymHt1B1.res, memEval, Addr.eval, E.eval,
      ADDR_HBUF, show (0x1000#64 + 56#64 = 0x1038#64) from rfl]
    rw [if_pos trivial]

private theorem sg_ht_pre_u3B (l tree leaf : Nat) (cur : Node × Node) (u2' : MachineState)
    (hu2pc : u2'.pc = 0x11f8#64)
    (hu2_2 : u2'.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hu2_3 : u2'.getReg .x3 = BitVec.ofNat 64 l)
    (hu2_27 : u2'.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l))
    (hu2tr : SgTreeRegs u2' l tree leaf)
    (hu2_29 : u2'.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1))
    (hu2_16 : u2'.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2)) :
    let sp16 : Word := BitVec.ofNat 64 (RODATA_LO - 16)
    let w0Base : Word :=
      (((0xa#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 (nodeHiBit cur.1) <<< 48)) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 49)
    ∃ u3 : MachineState,
      Steps signImage u2' 12 12 u3 ∧
      u3.pc = SG_PC_sg_ctr_loop ∧
      u3.getReg .x2 = sp16 ∧
      u3.getReg .x3 = BitVec.ofNat 64 l ∧
      u3.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) ∧
      SgTreeRegs u3 l tree leaf ∧
      MemEqOutside [(RODATA_LO - 16, RODATA_LO)] u2' u3 ∧
      u3.getMem sp16 = w0Base ∧
      u3.getMem (sp16 + 8#64) = 0#64 := by
  intro sp16 w0Base
  have hspSub16 : BitVec.ofNat 64 RODATA_LO + 0xfffffffffffffff0#64 = sp16 := by
    apply BitVec.eq_of_toNat_eq; unfold sp16 RODATA_LO; simp
  have hspSub8 : sp16 + 8#64 = BitVec.ofNat 64 (RODATA_LO - 8) := by
    apply BitVec.eq_of_toNat_eq; unfold sp16 RODATA_LO; simp
  have hspSub8' : BitVec.ofNat 64 RODATA_LO + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (RODATA_LO - 8) := by
    apply BitVec.eq_of_toNat_eq; unfold RODATA_LO; simp
  have hacc16 : accessValid sp16 8 = true :=
    accessValid_of_nat sp16 8 (by unfold sp16 RODATA_LO MEMORY_BYTES; simp) (by unfold sp16 RODATA_LO; simp)
  have hacc8 : accessValid (BitVec.ofNat 64 (RODATA_LO - 8)) 8 = true :=
    accessValid_of_nat _ 8 (by unfold RODATA_LO MEMORY_BYTES; simp) (by unfold RODATA_LO; simp)
  have hne16_8 : sp16 ≠ BitVec.ofNat 64 (RODATA_LO - 8) := fun h => by
    have := congrArg BitVec.toNat h; unfold sp16 RODATA_LO at this; simp at this
  have hst := symRun_steps sgSymHt1B2 (by simpa using sg_sub 126 12 (by decide)) u2' hu2pc
    (by simp only [Result.obligs, sgSymHt1B2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hu2_2, hspSub16, hspSub8', hacc16, hacc8, and_self])
  set u3 := sgSymHt1B2.res.st.toState u2' (sgSymHt1B2.res.pc.eval u2') with hu3
  have h2 : sgSymHt1B2.res.steps = 12 ∧ sgSymHt1B2.res.cycles = 12 := ⟨rfl, rfl⟩
  have hreg := SymState.regsPreserved sgPres_Ht1B2 u2' (sgSymHt1B2.res.pc.eval u2')
  have hmem : MemEqOutside [(RODATA_LO - 16, RODATA_LO)] u2' u3 :=
    SymState.memEqOutside (st := sgSymHt1B2.res.st) (ranges := [(RODATA_LO - 16, RODATA_LO)]) u2' (sgSymHt1B2.res.pc.eval u2') (by
      intro kv hkv addr had
      have h1 := had (RODATA_LO - 16, RODATA_LO) List.mem_cons_self
      simp only [sgSymHt1B2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hu2_2, hspSub16, hspSub8']
         intro heq; have := congrArg BitVec.toNat heq; unfold sp16 RODATA_LO at h1 this; simp at this; omega))
  have hm0 : u3.getMem sp16 =
      ((((10#64 ||| (u2'.getReg .x3 <<< ((8#64 : Word).toNat % 64))) |||
        (u2'.getReg .x24 <<< ((12#64 : Word).toNat % 64))) |||
        (u2'.getReg .x29 <<< ((48#64 : Word).toNat % 64))) |||
        (u2'.getReg .x16 <<< ((49#64 : Word).toNat % 64))) := by
    rw [hu3, SymState.toState_getMem]
    change memEval u2' sgSymHt1B2.res.st.mem sp16 = _
    simp only [sgSymHt1B2.res, memEval, Addr.eval, E.eval, BinOp.eval, hu2_2, hspSub16, hspSub8']
    rw [if_neg hne16_8, if_pos trivial]
  have hm8 : u3.getMem (sp16 + 8#64) = 0#64 := by
    rw [hu3, SymState.toState_getMem]
    change memEval u2' sgSymHt1B2.res.st.mem (sp16 + 8#64) = _
    simp only [sgSymHt1B2.res, memEval, Addr.eval, E.eval, hu2_2, hspSub8, hspSub8']
    rw [if_pos trivial]
  refine ⟨u3, Steps.of_eq hst h2.1 h2.2,
    by simp only [hu3, SymState.toState_pc, sgSymHt1B2.res, E.eval]; rfl,
    by simp only [hu3, SymState.toState_getReg, sgSymHt1B2.res, RegFile.get, E.eval, BinOp.eval, hu2_2, hspSub16],
    (hreg .x3 (by decide)).trans hu2_3,
    (hreg .x27 (by decide)).trans hu2_27,
    sgTreeRegs_of_pres hu2tr hreg (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hmem, ?_, hm8⟩
  rw [hm0, hu2_3, hu2tr.2.2.2.2.2.2.2.2.1, hu2_29, hu2_16,
    show (8#64 : Word).toNat % 64 = 8 from rfl,
    show (12#64 : Word).toNat % 64 = 12 from rfl,
    show (48#64 : Word).toNat % 64 = 48 from rfl,
    show (49#64 : Word).toNat % 64 = 49 from rfl]

private theorem sg_ht_pre_u3 (l tree leaf : Nat) (cur : Node × Node) (u2 : MachineState)
    (hu2pc : u2.pc = 0x11d8#64)
    (hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 l)
    (hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l))
    (hu2tr : SgTreeRegs u2 l tree leaf)
    (hu2_ch : u2.getReg .x7 = nodeLo0 cur.1 ∧ u2.getReg .x28 = nodeLo1 cur.1 ∧
      u2.getReg .x29 = BitVec.ofNat 64 (nodeHiBit cur.1) ∧
      u2.getReg .x14 = nodeLo0 cur.2 ∧ u2.getReg .x15 = nodeLo1 cur.2 ∧
      u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur.2)) :
    let sp16 : Word := BitVec.ofNat 64 (RODATA_LO - 16)
    let w0Base : Word :=
      (((0xa#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 (nodeHiBit cur.1) <<< 48)) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 49)
    ∃ u3 : MachineState,
      Steps signImage u2 20 20 u3 ∧
      u3.pc = SG_PC_sg_ctr_loop ∧
      u3.getReg .x2 = sp16 ∧
      u3.getReg .x3 = BitVec.ofNat 64 l ∧
      u3.getReg .x27 = BitVec.ofNat 64 (htMaxCtr l) ∧
      SgTreeRegs u3 l tree leaf ∧
      MemEqOutside [(0x1008, 0x1040), (RODATA_LO - 16, RODATA_LO)] u2 u3 ∧
      u3.getMem sp16 = w0Base ∧
      u3.getMem (sp16 + 8#64) = 0#64 ∧
      u3.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
      u3.getMem (ADDR_HBUF + 16#64) = nodeLo0 cur.1 ∧
      u3.getMem (ADDR_HBUF + 24#64) = nodeLo1 cur.1 ∧
      u3.getMem (ADDR_HBUF + 32#64) = nodeLo0 cur.2 ∧
      u3.getMem (ADDR_HBUF + 40#64) = nodeLo1 cur.2 ∧
      u3.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      u3.getMem (ADDR_HBUF + 56#64) = 0#64 := by
  intro sp16 w0Base
  obtain ⟨u2', hstA, hu2'pc, hu2'_2, hu2'_3, hu2'_27, hu2'tr, hu2'_29, hu2'_16, hmemA,
      hm8, hm16, hm24, hm32, hm40, hm48, hm56⟩ :=
    sg_ht_pre_u3A l tree leaf cur u2 hu2pc hu2_2 hu2_3 hu2_27 hu2tr hu2_ch
  obtain ⟨u3, hstB, hu3pc, hu3_2, hu3_3, hu3_27, hu3tr, hmemB, hmw0, hmctr⟩ :=
    sg_ht_pre_u3B l tree leaf cur u2' hu2'pc hu2'_2 hu2'_3 hu2'_27 hu2'tr hu2'_29 hu2'_16
  have hmemAB : MemEqOutside [(0x1008, 0x1040), (RODATA_LO - 16, RODATA_LO)] u2 u3 := fun a ha =>
    (hmemB a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))).trans
      (hmemA a (fun r hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self))
  have hkeepLo : ∀ a : Word, a.toNat < 0x2000 → u3.getMem a = u2'.getMem a := fun a ha =>
    hmemB a (fun r hr => by simp at hr; subst hr; left; unfold RODATA_LO; omega)
  exact ⟨u3, Steps.of_eq (hstA.trans hstB) rfl rfl, hu3pc, hu3_2, hu3_3, hu3_27, hu3tr, hmemAB, hmw0, hmctr,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm8,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm16,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm24,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm32,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm40,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm48,
    (hkeepLo _ (by unfold ADDR_HBUF; decide)).trans hm56⟩

private theorem sg_ht_pre_ctr (l : Nat) (hl : l < 4) (remPos : Nat)
    (hremPosLt : remPos < 2 ^ 37) (hleafLt12 : remPos % 2 ^ htHeight l < 2 ^ 12)
    (cur : Node × Node) (s : MachineState)
    (hpc : s.pc = SG_PC_sg_ht_loop)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 l)
    (htp : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hro : RoDataAt s)
    (hchS : ChildAt s cur.1 cur.2) :
    let sp : Word := BitVec.ofNat 64 RODATA_LO
    let hlH := htHeight l
    let leaf := remPos % 2 ^ hlH
    let tree := remPos / 2 ^ hlH
    ∃ u3 : MachineState,
      Steps signImage s 47 47 u3 ∧
      u3.getReg .x2 = BitVec.ofNat 64 (RODATA_LO - 16) ∧
      u3.getReg .x3 = BitVec.ofNat 64 l ∧
      SgTreeRegs u3 l tree leaf ∧
      MemEqOutside [(0x1008, 0x1040), (RODATA_LO - 16, RODATA_LO)] s u3 ∧
      SimRun signImage u3
        (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) (htMaxCtr l) 0)
        (htMaxCtr l * SG_CTR_STEP_BUDGET + 2)
        (fun t out c =>
          c.steps ≤ htMaxCtr l * SG_CTR_STEP_BUDGET + 2 ∧
          c.cycles ≤ htMaxCtr l * sgCtrCycBudget l + 2 ∧
          RegsPreserved sgCtrClob u3 t ∧
          MemEqOutside sgCtrWorkRanges u3 t ∧
          match out with
          | none => t.pc = SG_PC_sg_ht_rej
          | some (ctrL, d) =>
              ctrL < htMaxCtr l ∧
              ValidWots l d ∧
              t.pc = SG_PC_sg_ctr_ok ∧
              t.getMem (BitVec.ofNat 64 (RODATA_LO - 16) + 8#64) = BitVec.ofNat 64 ctrL ∧
              DigitsAt t l d ∧
              t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (Codebook.wotsStep1Idx l d)) := by
  intro sp hlH leaf tree
  obtain ⟨u2, hstU2, hu2pc, hu2_2, hu2_3, hu2_27, hu2tr, hu2_ch, hmem02⟩ :=
    sg_ht_pre_u2 l hl remPos hremPosLt hleafLt12 cur s hpc hsp hgp htp hro hchS
  obtain ⟨u3, hstU3, hu3pc, hu3_2, hu3_3, hu3_27, hu3tr, hmem23,
      hmw0, hmctr, hmtree, hm16, hm24, hm32, hm40, hm48, hm56⟩ :=
    sg_ht_pre_u3 l tree leaf cur u2 hu2pc hu2_2 hu2_3 hu2_27 hu2tr hu2_ch
  have hmem03 : MemEqOutside [(0x1008, 0x1040), (RODATA_LO - 16, RODATA_LO)] s u3 :=
    fun a ha => (hmem23 a ha).trans (hmem02 a)
  have hro3 : RoDataAt u3 := RoDataAt.of_memEqOutside hro hmem03 (by
    intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> simp [RODATA_LO])
  have hCtr := sgCtrLoop_spec l tree leaf hl hleafLt12 cur (htMaxCtr l) 0 (by omega) u3
    hu3pc hu3_2 hu3_3 hu3_27 hmw0 hmctr hmtree hm16 hm24 hm32 hm40 hm48 hm56 hro3
  exact ⟨u3, Steps.of_eq (hstU2.trans hstU3) rfl rfl, hu3_2, hu3_3, hu3tr, hmem03, hCtr⟩

private theorem sgHtLoop_spec (skSeed skPrf : BitVec 128) (msg : Message) (bl : BadList)
    (r : RVal) (trialI : Nat) (dig : BitVec 256) (ftsS1 : Node) (ftsCh ftsAuth : List Node) :
    let sp : Word := BitVec.ofNat 64 RODATA_LO
    ∀ (rem : Nat) (hrem : rem ≤ 4) (remPos : Nat)
      (hpos : remPos < sgHtPosBound rem)
      (cur : Node × Node) (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState),
      s.pc = (if rem = 0 then 0x12b0#64 else SG_PC_sg_ht_loop) →
      s.getReg .x2 = sp →
      s.getReg .x3 = BitVec.ofNat 64 (4 - rem) →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      SgEnvAt s skSeed skPrf msg bl →
      RStateSaved s r trialI →
      DigAt s dig →
      (0 < rem → ChildAt s cur.1 cur.2) →
      FtsNarrOutAt s ftsS1 ftsCh ftsAuth →
      HtLayersPrefixAt s (4 - rem) s1s oths auths ctrs →
      SimRun signImage s (signHtLoopE skSeed rem remPos cur s1s oths auths ctrs) (sgHtLoopRemSteps rem)
        (fun t out c =>
          SgEnvAt t skSeed skPrf msg bl ∧
          RStateSaved t r trialI ∧
          DigAt t dig ∧
          FtsNarrOutAt t ftsS1 ftsCh ftsAuth ∧
          match out with
          | Sum.inl fl =>
              0 < rem ∧
              fl < 4 ∧
              t.pc = SG_PC_sg_ht_rej ∧
              t.getReg .x2 = sp - 16#64 ∧
              t.getReg .x3 = BitVec.ofNat 64 fl ∧
              c.cycles ≤ sgHtLoopRemCycRej rem
          | Sum.inr (s1s', oths', auths', ctrs') =>
              t.pc = 0x12b0#64 ∧
              t.getReg .x2 = sp ∧
              HtLayersPrefixAt t 4 s1s' oths' auths' ctrs'.reverse ∧
              c.cycles ≤ sgHtLoopRemCycOk rem) := by
  intro sp rem
  induction rem with
  | zero =>
    intro _ _ _ _ s1s oths auths ctrs s hpc hsp _ _ henv hrst hdig _ hfts hpref
    simp only [↓reduceIte] at hpc
    refine (SimRun.of_steps_val (Sum.inr (s1s, oths, auths, ctrs.reverse)) (Steps.refl s)).conseq (by decide) ?_
    rintro t out c ⟨rfl, rfl, rfl⟩ _
    exact ⟨henv, hrst, hdig, hfts, hpc, hsp, by simpa [List.reverse_reverse] using hpref, by decide⟩
  | succ rem' ih =>
    intro hrem remPos hpos cur s1s oths auths ctrs s hpc hsp hgp htp henv hrst hdig hch hfts hpref
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hpc
    set l := 4 - (rem' + 1) with hlDef
    have hl : l < 4 := by omega
    have hb := sgLayer_bounds l hl
    have hchS : ChildAt s cur.1 cur.2 := hch (by omega)
    set hlH := htHeight l
    set leaf := remPos % 2 ^ hlH
    set tree := remPos / 2 ^ hlH
    have hleafLtN : leaf < htN l := by
      have : rem' = 3 ∨ rem' = 2 ∨ rem' = 1 ∨ rem' = 0 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [leaf, hlH, l, htHeight, htN, sgHtPosBound, HT_INST] at hpos ⊢; try norm_num at hpos ⊢; omega)
    have hleafLt12 : leaf < 2 ^ 12 := by omega
    have htreeNext : tree < sgHtPosBound rem' := by
      have : rem' = 3 ∨ rem' = 2 ∨ rem' = 1 ∨ rem' = 0 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [tree, hlH, l, htHeight, sgHtPosBound, HT_INST] at hpos ⊢; norm_num at hpos ⊢; omega)
    have hremPosLt : remPos < 2 ^ 37 := by
      have : rem' = 3 ∨ rem' = 2 ∨ rem' = 1 ∨ rem' = 0 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [sgHtPosBound, HT_INST] at hpos; try norm_num at hpos; omega)
    have hhlH910 : hlH = 9 ∨ hlH = 10 := by
      rcases show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega with h | h | h | h <;> simp [hlH, h, htHeight]
    obtain ⟨u3, hstPre, hu3_2, hu3_3, hu3tr, hmem03, hCtr⟩ :=
      sg_ht_pre_ctr l hl remPos hremPosLt hleafLt12 cur s hpc hsp hgp htp henv.2.2.2.2.1 hchS
    -- 3. Bind `searchLoop` result: `none` -> `Sum.inl l`, `some (ctrL, d)` -> `sgSymCtrOk` + `ht_sub` + `sgSymHtPost` + `ih`
    unfold signHtLoopE
    dsimp only
    change SimRun signImage s
      (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) (htMaxCtr l) 0 >>= fun found =>
        match found with
        | none => pure (Sum.inl l)
        | some (ctrL, d) => do
            let (next, authL, chainsL) ← htLayerSignM skSeed l tree leaf d
            let i1 := Scheme.wotsStep1Idx l d
            signHtLoopE skSeed rem' tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
              (auths ++ authL) (ctrL :: ctrs)) _ _
    have hBind1 := (SimRun.steps_then hstPre hCtr).bind
      (ideal₂ := fun found =>
        match found with
        | none => pure (Sum.inl l)
        | some (ctrL, d) => do
            let (next, authL, chainsL) ← htLayerSignM skSeed l tree leaf d
            let i1 := Scheme.wotsStep1Idx l d
            signHtLoopE skSeed rem' tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
              (auths ++ authL) (ctrL :: ctrs))
      (m₂ := sgSubFuel (htHeight l) + 20 + sgHtLoopRemSteps rem')
      (P₂ := fun _ _ c1 t out c2 =>
        SgEnvAt t skSeed skPrf msg bl ∧
        RStateSaved t r trialI ∧
        DigAt t dig ∧
        FtsNarrOutAt t ftsS1 ftsCh ftsAuth ∧
        match out with
        | Sum.inl fl =>
            0 < rem' + 1 ∧ fl < 4 ∧ t.pc = SG_PC_sg_ht_rej ∧ t.getReg .x2 = sp - 16#64 ∧ t.getReg .x3 = BitVec.ofNat 64 fl ∧
            c1.cycles + c2.cycles ≤ sgHtLoopRemCycRej (rem' + 1)
        | Sum.inr (s1s', oths', auths', ctrs') =>
            t.pc = 0x12b0#64 ∧ t.getReg .x2 = sp ∧ HtLayersPrefixAt t 4 s1s' oths' auths' (List.reverse ctrs') ∧
            c1.cycles + c2.cycles ≤ sgHtLoopRemCycOk (rem' + 1))
      (by
        intro u4 found c1 ⟨cC, ⟨_, hcycC, hregC, hmemC, hfound⟩, _, hc1eq⟩ _
        have hmem04 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1320), (0x1360, 0x1368), (RODATA_LO - 16, RODATA_LO)] s u4 :=
          fun a ha => by
            have haC : ∀ rng ∈ sgCtrWorkRanges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
              simp only [sgCtrWorkRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · have := ha (0x1000, 0x1040) (by simp); omega
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · have := ha (RODATA_LO - 16, RODATA_LO) (by simp); omega
            have ha03 : ∀ rng ∈ ([(0x1008, 0x1040), (RODATA_LO - 16, RODATA_LO)] : List (Nat × Nat)), a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := fun rng hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · have := ha (0x1000, 0x1040) (by simp); omega
              · exact ha _ (by simp)
            exact (hmemC a haC).trans (hmem03 a ha03)
        have henv4 : SgEnvAt u4 skSeed skPrf msg bl := sgEnvAt_of_frame henv hmem04 (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
        have hrst4 : RStateSaved u4 r trialI := rStateSaved_of_frame hrst hmem04 (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
        have hdig4 : DigAt u4 dig := digAt_of_frame hdig hmem04 (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RODATA_LO])
        have hfts4 : FtsNarrOutAt u4 ftsS1 ftsCh ftsAuth := ftsNarrOutAt_of_frame hfts hmem04 (by
          intro idx hidx off hoff rng hr
          have hlt177 : idx < 177 := by rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · right; omega
          · right; omega
          · right; omega
          · right; omega
          · left; simp [RODATA_LO]; omega)
        have hu4_2 : u4.getReg .x2 = BitVec.ofNat 64 (RODATA_LO - 16) := (hregC .x2 (by decide)).trans hu3_2
        have hu4_3 : u4.getReg .x3 = BitVec.ofNat 64 l := (hregC .x3 (by decide)).trans hu3_3
        cases found with
        | none =>
          refine (SimRun.of_steps_val (Sum.inl l) (Steps.refl u4)).conseq (by omega) ?_
          rintro t out c2 ⟨rfl, rfl, rfl⟩ _
          have hspEq : BitVec.ofNat 64 (RODATA_LO - 16) = sp - 16#64 := by unfold sp RODATA_LO; decide
          have hcycRej : 47 + (htMaxCtr l * sgCtrCycBudget l + 2) ≤ sgHtLoopRemCycRej (rem' + 1) := by
            have : rem' = 0 ∨ rem' = 1 ∨ rem' = 2 ∨ rem' = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;>
              (simp only [sgHtLoopRemCycRej, sgCtrCycBudget, sgSubCycles, sgLeafMaxCycles, htMaxCtr, htRadix, htL, htHeight, l]; decide)
          exact ⟨henv4, hrst4, hdig4, hfts4, Nat.succ_pos _, hl, hfound, hu4_2.trans hspEq, hu4_3,
            by subst hc1eq; simp only [ExecCost.add]; omega⟩
        | some pcd =>
          rcases pcd with ⟨ctrL, d⟩
          obtain ⟨hctrLt, hvw, hu4pc, hu4CtrM, hu4Dig, hu4S1⟩ := hfound
          have hu4tr : SgTreeRegs u4 l tree leaf :=
            sgTreeRegs_of_pres hu3tr hregC (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          -- `sgSymCtrOk` (`[158..167)`, 9 insns) + `jal ht_sub` (`167`, 1 insn)
          have hvalSp8 : accessValid (BitVec.ofNat 64 (RODATA_LO - 16) + 8#64) 8 = true := by unfold RODATA_LO; decide
          have hctrAddr : (BitVec.ofNat 64 l <<< 3) + ADDR_CTRS = ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            simp [ADDR_CTRS]; omega
          have hvalCtrL : accessValid ((BitVec.ofNat 64 l <<< 3) + ADDR_CTRS) 8 = true := by
            rw [hctrAddr]; apply accessValid_of_nat
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS, MEMORY_BYTES]; omega
            · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS]
          have hstOk := symRun_steps sgSymCtrOk (by simpa [SG_PC_sg_ctr_ok] using sg_sub 158 9 (by decide)) u4
            (by simpa [SG_PC_sg_ctr_ok] using hu4pc)
            (by simp only [Result.obligs, sgSymCtrOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hu4_2, hu4_3, show (3#64 : Word).toNat % 64 = 3 from rfl, show (0x1340#64 : Word) = ADDR_CTRS from rfl]
                exact ⟨hvalCtrL, hvalSp8⟩)
          set u5 := sgSymCtrOk.res.st.toState u4 (sgSymCtrOk.res.pc.eval u4) with hu5
          have hu5pc : u5.pc = 0x129c#64 := by simp only [hu5, SymState.toState_pc, sgSymCtrOk.res, E.eval]
          have hmem45 : MemEqOutside [(0x1340 + 8 * l, 0x1340 + 8 * l + 8)] u4 u5 := SymState.memEqOutside u4 _ (by
            intro kv hkv addr had
            have hd := had _ List.mem_cons_self
            dsimp only [sgSymCtrOk.res] at hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
            simp only [Addr.eval, E.eval, BinOp.eval, hu4_3, show (3#64 : Word).toNat % 64 = 3 from rfl,
              show (0x1340#64 : Word) = ADDR_CTRS from rfl, hctrAddr]
            intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_CTRS] at this; omega)
          have hstJal := sg_jal_at 167 0x56c010ef#32 0x156c#21 rfl rfl u5 (by simpa using hu5pc)
          set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x156c#21) with hu6
          have hu6pc : u6.pc = SG_PC_ht_sub := by rw [hu6, pc_setPC, hu5pc]; decide
          have hu6_1 : u6.getReg .x1 = 0x12a0#64 := by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5pc]; rfl
          have hu6_reg : ∀ reg : Reg, reg ≠ .x1 → u6.getReg reg = u5.getReg reg := fun reg hr => by
            rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
          have hmem56 : ∀ a, u6.getMem a = u5.getMem a := fun a => by rw [hu6, MachineState.getMem_setPC, MachineState.getMem_setReg]
          have hu6_2 : u6.getReg .x2 = sp := by
            rw [hu6_reg .x2 (by decide)]; simp only [hu5, SymState.toState_getReg, sgSymCtrOk.res, RegFile.get, E.eval, BinOp.eval, hu4_2]
            unfold sp RODATA_LO; decide
          have hu6_3 : u6.getReg .x3 = BitVec.ofNat 64 l := by
            rw [hu6_reg .x3 (by decide)]; simp only [hu5, SymState.toState_getReg, sgSymCtrOk.res, RegFile.get, E.eval, hu4_3]
          have hu6tr : SgTreeRegs u6 l tree leaf :=
            sgTreeRegs_of_pres (clob := [.x1, .x2, .x5, .x6, .x7, .x10, .x11]) hu4tr
              (fun reg hr => by
                have hr1 : reg ≠ .x1 := by rintro rfl; exact hr (by decide)
                rw [hu6_reg reg hr1]
                exact SymState.regsPreserved (by decide : regFilePreserved [.x1, .x2, .x5, .x6, .x7, .x10, .x11] sgSymCtrOk.res.st.regs = true) u4 _ reg hr)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
          have hmem46 : MemEqOutside [(0x1340 + 8 * l, 0x1340 + 8 * l + 8)] u4 u6 := fun a ha => (hmem56 a).trans (hmem45 a ha)
          have hsk6 : SkSeedAt u6 skSeed := skSeedAt_of_frame henv4.1 hmem46
            (by intro rng hr; simp at hr; subst hr; left; simp [ADDR_SK_SEED]; omega)
            (by intro rng hr; simp at hr; subst hr; left; simp [ADDR_SK_SEED]; omega)
          have hs1_6 : u6.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (Scheme.wotsStep1Idx l d) := by
            rw [hmem46 _ (by intro rng hr; simp at hr; subst hr; right; simp [ADDR_CTRS]; omega)]
            exact hu4S1
          have hdig6 : SgDigitsAt u6 l (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) := by
            intro ci hci
            refine ⟨by simp only [hci, ↓reduceDIte, sgChainSteps_eq l ci hl]; exact Nat.le_sub_one_of_lt (d ⟨ci, hci⟩).isLt, ?_⟩
            have hkeep : u6.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = u4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              unfold MachineState.getByte
              rw [hmem46 _ (by
                intro rng hr; simp at hr; subst hr; left
                rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega)]
            rw [hkeep, hu4Dig ⟨ci, hci⟩]; simp [hci]
          have hctrL6 : u6.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctrL := by
            rw [hmem56]; simp only [hu5, SymState.toState_getMem, sgSymCtrOk.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hu4_2, hu4_3, show (3#64 : Word).toNat % 64 = 3 from rfl, show (0x1340#64 : Word) = ADDR_CTRS from rfl,
              hctrAddr, ite_true, hu4CtrM]
          -- Call `sgHtSub_spec` at height `htHeight l`, base `0`
          have hSub := sgHtSub_spec skSeed l tree leaf (Scheme.wotsStep1Idx l d) hl hleafLtN
            (Scheme.wotsStep1Idx_lt hl d) (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0)
            (htHeight l) le_rfl 0 (by simp) sp
            (by have : htHeight l ≤ 10 := by rcases hhlH910 with h | h <;> omega
                have hspN0 : sp.toNat = RODATA_LO := by unfold sp RODATA_LO; decide
                rw [hspN0]; unfold RODATA_LO; omega)
            (by unfold sp RODATA_LO; decide)
            (by unfold sp RODATA_LO; decide) u6 hu6pc hu6_2 hu6tr hsk6 hs1_6 hdig6
            (by rw [hu6_reg .x10 (by decide)]; simp only [hu5, SymState.toState_getReg, sgSymCtrOk.res, RegFile.get, E.eval, hu4tr.2.2.2.2.2.2.2.2.2.2])
            (by rw [hu6_reg .x11 (by decide)]; simp only [hu5, SymState.toState_getReg, sgSymCtrOk.res, RegFile.get, E.eval])
          have hst46 : Steps signImage u4 10 10 u6 := by
            have hok : sgSymCtrOk.res.steps = 9 ∧ sgSymCtrOk.res.cycles = 9 := ⟨rfl, rfl⟩
            exact Steps.of_eq (hstOk.trans hstJal) (by omega) (by omega)
          -- Bridge `sgSubtree` -> `htLayerSignM` via `sgSubtree_eq_htLayerSignM`!
          have hMapSub : SimRun signImage u4
              (htLayerSignM skSeed l tree leaf d) (sgSubFuel (htHeight l) + 10)
              (fun u7 resL cS =>
                u7.pc = 0x12a0#64 ∧
                u7.getReg .x2 = sp ∧
                u7.getReg .x3 = BitVec.ofNat 64 l ∧
                u7.getReg .x9 = BitVec.ofNat 64 tree ∧
                (l < 3 → ChildAt u7 resL.1.1 resL.1.2) ∧
                resL.2.1.length = htHeight l ∧ SgAuthNarrAt u7 l resL.2.1 ∧ SgAuthDom resL.2.1 ∧
                resL.2.2.length = htL l ∧ SgMidsNarrAt u7 l (Scheme.wotsStep1Idx l d) resL.2.2 ∧
                SgMidsDom l (fun j => if h : j < htL l then (d ⟨j, h⟩).val else 0) resL.2.2 ∧
                cS.cycles ≤ sgSubCycles l (htHeight l) + 10 ∧
                MemEqOutside (sgSubMemRanges l sp (htHeight l) true) u6 u7) := by
            have htree3 : l = 3 → tree = 0 := fun hl3 => by
              have hrem0 : rem' = 0 := by omega
              subst hrem0
              have hlt1 : tree < 1 := by simpa [sgHtPosBound] using htreeNext
              exact Nat.lt_one_iff.mp hlt1
            have hEq := sgSubtree_eq_htLayerSignM skSeed l tree leaf hl htree3 hleafLtN d
            rw [← hEq]
            have hBindMap := (SimRun.steps_then hst46 hSub).bind
              (ideal₂ := fun r => pure ((r.child.getD (0, 0), r.auth, r.mids.getD []))) (m₂ := 0)
              (P₂ := fun u7' r' _ u7 resL c0 => u7 = u7' ∧ resL = (r'.child.getD (0, 0), r'.auth, r'.mids.getD []) ∧ c0.cycles = 0)
              (fun u7' r' _ _ _ => (SimRun.of_steps_val _ (Steps.refl u7')).conseq le_rfl (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨rfl, rfl, rfl⟩))
            refine hBindMap.conseq (by omega) ?_
            rintro u7 resL cS ⟨u7', r', cS1, cS2, ⟨cS', ⟨hu7pc, _, _, _, _, hu7Mids, hu7Auth, hu7Child, hcycS, hregS, hmemS⟩, _, hcS1eq⟩, _, ⟨rfl, rfl, hcS2eq⟩, _, rfl⟩ _
            have hdiv0 : leaf / 2 ^ htHeight l = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hleafLtN (htN_le_pow l hl))
            obtain ⟨ms, hmsEq, hmsLen, hmsNarr, hmsDom⟩ := hu7Mids hdiv0
            obtain ⟨haLen, haNarr, haDom⟩ := hu7Auth hdiv0
            refine ⟨by rw [hu7pc, hu6_1]; decide, (hregS .x2 (by decide)).trans hu6_2,
              (hregS .x3 (by decide)).trans hu6_3, (hregS .x9 (by decide)).trans hu6tr.2.1,
              ?_, haLen, haNarr, haDom, by simpa [hmsEq] using hmsLen, by simpa [hmsEq] using hmsNarr, by simpa [hmsEq] using hmsDom,
              by subst hcS1eq; simp only [ExecCost.add, hcS2eq]; omega,
              by simpa only [hdiv0, decide_true] using hmemS⟩
            intro hlLt3
            simp only [true_and, hlLt3, ↓reduceIte] at hu7Child
            obtain ⟨cL, cR, hchEq, hchAt, _, _⟩ := hu7Child
            simpa [hchEq] using hchAt
          -- Bind `hMapSub` with `sgSymHtPost` + `ih`!
          have hNext := hMapSub.bind
            (ideal₂ := fun resL =>
              let i1 := Scheme.wotsStep1Idx l d
              signHtLoopE skSeed rem' tree resL.1 (s1s ++ [resL.2.2.getD i1 0]) (oths ++ removeAt i1 resL.2.2)
                (auths ++ resL.2.1) (ctrL :: ctrs))
            (m₂ := 4 + sgHtLoopRemSteps rem')
            (P₂ := fun _ _ cS t out cRest =>
              SgEnvAt t skSeed skPrf msg bl ∧
              RStateSaved t r trialI ∧
              DigAt t dig ∧
              FtsNarrOutAt t ftsS1 ftsCh ftsAuth ∧
              match out with
              | Sum.inl fl =>
                  0 < rem' + 1 ∧ fl < 4 ∧ t.pc = SG_PC_sg_ht_rej ∧ t.getReg .x2 = sp - 16#64 ∧ t.getReg .x3 = BitVec.ofNat 64 fl ∧
                  c1.cycles + (cS.cycles + cRest.cycles) ≤ sgHtLoopRemCycRej (rem' + 1)
              | Sum.inr (s1s', oths', auths', ctrs') =>
                  t.pc = 0x12b0#64 ∧ t.getReg .x2 = sp ∧ HtLayersPrefixAt t 4 s1s' oths' auths' ctrs'.reverse ∧
                  c1.cycles + (cS.cycles + cRest.cycles) ≤ sgHtLoopRemCycOk (rem' + 1))
            (by
              intro u7 resL cS ⟨hu7pc, hu7_2, hu7_3, hu7_9, hu7Ch, haLen, haNarr, haDom, hmLen, hmNarr, hmDom, hcycS, hmem67⟩ _
              -- `sgSymHtPost` (`[168..172)`, 4 insns)
              have hstPost := symRun_steps sgSymHtPost (by simpa using sg_sub 168 4 (by decide)) u7 hu7pc trivial
              set u8 := sgSymHtPost.res.st.toState u7 (sgSymHtPost.res.pc.eval u7) with hu8
              have hmem78 : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil sgMemNil_HtPost u7 _
              have hpostEq : sgSymHtPost.res.steps = 4 ∧ sgSymHtPost.res.cycles = 4 := ⟨rfl, rfl⟩
              have hu8pc : u8.pc = (if rem' = 0 then 0x12b0#64 else SG_PC_sg_ht_loop) := by
                simp only [hu8, SymState.toState_pc, sgSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hu7_3, bv_ofNat_add l 1]
                cases rem' with
                | zero =>
                  have hl3 : l = 3 := by omega
                  simp [hl3, BitVec.ult]
                | succ rem'' =>
                  have hlt4 : BitVec.ult (BitVec.ofNat 64 (l + 1)) 4#64 = true := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat, show (4#64 : Word).toNat = 4 from rfl, decide_eq_true_eq]; omega
                  rw [hlt4]; rfl
              have hu8_2 : u8.getReg .x2 = sp := by simp only [hu8, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, hu7_2]
              have hu8_3 : u8.getReg .x3 = BitVec.ofNat 64 (4 - rem') := by
                simp only [hu8, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, BinOp.eval, hu7_3, bv_ofNat_add l 1]
                exact congrArg (BitVec.ofNat 64) (by omega)
              have hu8_4 : u8.getReg .x4 = BitVec.ofNat 64 tree := by
                simp only [hu8, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, hu7_9]
              have hmem48 : MemEqOutside ((0x1340 + 8 * l, 0x1340 + 8 * l + 8) :: sgSubMemRanges l sp (htHeight l) true) u4 u8 :=
                fun a ha => by
                  rw [hmem78, hmem67 a (fun rng hr => ha rng (List.mem_cons_of_mem _ hr)),
                    hmem46 a (fun rng hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self)]
              have hspN : sp.toNat = RODATA_LO := by unfold sp RODATA_LO; decide
              have hR8 := sgHtStep_ranges_ok l hl sp hspN
              have henv8 : SgEnvAt u8 skSeed skPrf msg bl := sgEnvAt_of_frame henv4 hmem48 hR8.1
              have hrst8 : RStateSaved u8 r trialI := rStateSaved_of_frame hrst4 hmem48 hR8.2.1
              have hdig8 : DigAt u8 dig := digAt_of_frame hdig4 hmem48 hR8.2.2.1
              have hfts8 : FtsNarrOutAt u8 ftsS1 ftsCh ftsAuth := ftsNarrOutAt_of_frame hfts4 hmem48 (by
                intro idx hidx off hoff rng hr
                rcases List.mem_cons.mp hr with rfl | hr'
                · right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                  have : idx < 177 := by rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                  omega
                · exact sg_ht_narr_disj_prev l hl sp (by unfold sp RODATA_LO; decide) idx
                    (by rcases hidx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)))
                    off (by omega) rng hr')
              have hch8 : 0 < rem' → ChildAt u8 resL.1.1 resL.1.2 := fun hpos' => by
                have hc7 := hu7Ch (by omega)
                exact ⟨⟨(hmem78 _).trans hc7.1.1, (hmem78 _).trans hc7.1.2.1, (hmem78 _).trans hc7.1.2.2⟩,
                  ⟨(hmem78 _).trans hc7.2.1, (hmem78 _).trans hc7.2.2.1, (hmem78 _).trans hc7.2.2.2⟩⟩
              -- Update `HtLayersPrefixAt` from `l` to `l + 1 = 4 - rem'`
              set i1 := Scheme.wotsStep1Idx l d
              have hmSO := sg_mids_to_s1_oths u7 l hl d hvw resL.2.2 hmLen hmNarr hmDom
              have hpref4 : HtLayersPrefixAt u4 l s1s oths auths ctrs := htLayersPrefixAt_of_frame hpref hmem04
                (fun j hj hjl rng hr => by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_CTRS, BitVec.toNat_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · right; omega
                  · right; omega
                  · right; omega
                  · left; omega
                  · left; unfold RODATA_LO; omega)
                (fun j hj hjl idx hidx off hoff rng hr => by
                  have hlt177 : idx < 177 := by
                    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                    rcases this with rfl | rfl | rfl | rfl <;>
                      (rcases hidx with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
                       · omega
                       · simp only [NARR_HT_OTH_BASE, htL] at ha hb; omega
                       · simp only [NARR_HT_AUTH_BASE, htHeight] at ha hb; omega)
                  rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl
                  · right; omega
                  · right; omega
                  · right; omega
                  · right; omega
                  · left; simp [RODATA_LO]; omega)
              have hpref8 : HtLayersPrefixAt u8 (4 - rem') (s1s ++ [resL.2.2.getD i1 0]) (oths ++ removeAt i1 resL.2.2)
                  (auths ++ resL.2.1) (ctrL :: ctrs) := by
                have hlSucc : 4 - rem' = l + 1 := by omega
                rw [hlSucc]
                have hremLen : (removeAt i1 resL.2.2).length = htL l - 1 := by
                  rw [length_removeAt i1 resL.2.2 (by rw [hmLen]; exact Scheme.wotsStep1Idx_lt hl d), hmLen]
                refine ⟨by simp [hpref4.1], by simp [hpref4.2.1],
                  by rw [List.length_append, hpref4.2.2.1, hremLen, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
                  by rw [List.length_append, hpref4.2.2.2.1, haLen, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil],
                  fun j hj hjl => ?_⟩
                by_cases hjlEq : j = l
                · subst hjlEq
                  have hctrRev : (ctrL :: ctrs).reverse.getD l 0 = ctrL := by
                    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hpref4.2.1]),
                      List.length_reverse, hpref4.2.1, Nat.sub_self, List.getElem?_cons_zero]; rfl
                  have hs1At : (s1s ++ [resL.2.2.getD i1 0]).getD l 0 = resL.2.2.getD i1 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hpref4.1]),
                      hpref4.1, Nat.sub_self, List.getElem?_cons_zero]; rfl
                  have hctr8 : u8.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctrL := by
                    rw [hmem78, hmem67 _ (hR8.2.2.2.1 l hl), hctrL6]
                  refine ⟨by rw [hctrRev]; exact hctr8, by rw [hctrRev]; exact hctrLt,
                    by rw [hs1At]; exact narrAt_of_memEq hmSO.1 (fun off _ => hmem78 _),
                    by rw [hs1At]; exact hmSO.2.1,
                    fun k hk => ?_, fun k hk => ?_⟩
                  · have hothAt : (oths ++ removeAt i1 resL.2.2).getD ((htChainBase l - 50) + k) 0 = (removeAt i1 resL.2.2).getD k 0 := by
                      have hlenO : oths.length = htChainBase l - 50 := hpref4.2.2.1.trans (htLayerFold_oth l hl)
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenO, Nat.add_sub_cancel_left]; rfl
                    dsimp only; rw [hothAt]; exact ⟨narrAt_of_memEq (hmSO.2.2 k hk).1 (fun off _ => hmem78 _), (hmSO.2.2 k hk).2⟩
                  · have hauthAt : (auths ++ resL.2.1).getD ((htMerkleBase l - 3) + k) 0 = resL.2.1.getD k 0 := by
                      have hlenA : auths.length = htMerkleBase l - 3 := hpref4.2.2.2.1.trans (htLayerFold_auth l hl)
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenA, Nat.add_sub_cancel_left]; rfl
                    dsimp only; rw [hauthAt]
                    have hn := haNarr k (by omega)
                    exact ⟨narrAt_of_memEq ⟨hn.1, hn.2.1, hn.2.2.1⟩ (fun off _ => hmem78 _), haDom k (by omega)⟩
                · have hjLt : j < l := by omega
                  have hprev := hpref4.2.2.2.2 j hjLt hjl
                  have hctrRev : (ctrL :: ctrs).reverse.getD j 0 = ctrs.reverse.getD j 0 := by
                    rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by rw [List.length_reverse, hpref4.2.1]; exact hjLt)]
                  have hs1At : (s1s ++ [resL.2.2.getD i1 0]).getD j 0 = s1s.getD j 0 := by
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hpref4.1]; exact hjLt)]
                  have hctr8 : u8.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * j)) = u4.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * j)) :=
                    hmem48 _ (hR8.2.2.2.2 j hjLt)
                  have hkeepN : ∀ idx, (idx = j ∨ (NARR_HT_OTH_BASE j ≤ idx ∧ idx < NARR_HT_OTH_BASE j + htL j - 1) ∨
                      (NARR_HT_AUTH_BASE j ≤ idx ∧ idx < NARR_HT_AUTH_BASE j + htHeight j)) →
                      ∀ off ≤ 16, u8.getMem (narrAddr idx + BitVec.ofNat 64 off) = u4.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
                    intro idx hidx off hoff
                    apply hmem48; intro rng hr
                    rcases List.mem_cons.mp hr with rfl | hr'
                    · right; rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                      have : idx < 177 := by
                        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                        rcases this with rfl | rfl | rfl | rfl <;>
                          (rcases hidx with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
                           · omega
                           · simp only [NARR_HT_OTH_BASE, htL] at ha hb; omega
                           · simp only [NARR_HT_AUTH_BASE, htHeight] at ha hb; omega)
                      omega
                    · exact sg_ht_narr_disj_prev l hl sp (by unfold sp RODATA_LO; decide) idx
                        (Or.inr (Or.inr (Or.inr ⟨j, hjLt, hidx⟩))) off (by omega) rng hr'
                  refine ⟨by rw [hctrRev, hctr8]; exact hprev.1, by rw [hctrRev]; exact hprev.2.1,
                    by rw [hs1At]; exact narrAt_of_memEq hprev.2.2.1 (hkeepN j (Or.inl rfl)),
                    by rw [hs1At]; exact hprev.2.2.2.1,
                    fun k hk => ?_, fun k hk => ?_⟩
                  · have hidxLt : (htChainBase j - 50) + k < oths.length := by
                      rw [hpref4.2.2.1, htLayerFold_oth l hl]
                      have hrem3 : rem' = 2 ∨ rem' = 1 ∨ rem' = 0 := by omega
                      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                      rcases hrem3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
                        (simp only [l, htChainBase, htL] at hk ⊢; try norm_num at hk ⊢; omega)
                    dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidxLt]
                    exact ⟨narrAt_of_memEq (hprev.2.2.2.2.1 k hk).1 (hkeepN _ (Or.inr (Or.inl ⟨by omega, by omega⟩))), (hprev.2.2.2.2.1 k hk).2⟩
                  · have hidxLt : (htMerkleBase j - 3) + k < auths.length := by
                      rw [hpref4.2.2.2.1, htLayerFold_auth l hl]
                      have hrem3 : rem' = 2 ∨ rem' = 1 ∨ rem' = 0 := by omega
                      have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
                      rcases hrem3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl <;>
                        (simp only [l, htMerkleBase, htHeight] at hk ⊢; try norm_num at hk ⊢; omega)
                    dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidxLt]
                    exact ⟨narrAt_of_memEq (hprev.2.2.2.2.2 k hk).1 (hkeepN _ (Or.inr (Or.inr ⟨by omega, by omega⟩))), (hprev.2.2.2.2.2 k hk).2⟩
              have hRec := ih (by omega) tree htreeNext resL.1
                (s1s ++ [resL.2.2.getD i1 0]) (oths ++ removeAt i1 resL.2.2) (auths ++ resL.2.1) (ctrL :: ctrs)
                u8 hu8pc hu8_2 hu8_3 hu8_4 henv8 hrst8 hdig8 hch8 hfts8 hpref8
              refine (SimRun.steps_then (Steps.of_eq hstPost hpostEq.1 hpostEq.2) hRec).conseq (by omega) ?_
              rintro t out cRest ⟨cR', ⟨hE, hR, hD, hF, hOut⟩, _, hcReq⟩ _
              refine ⟨hE, hR, hD, hF, ?_⟩
              cases out with
              | inl fl =>
                obtain ⟨hremPos, hfl, htpc, ht2, ht3, hcycR⟩ := hOut
                refine ⟨Nat.succ_pos _, hfl, htpc, ht2, ht3, ?_⟩
                cases rem' with
                | zero => omega
                | succ rem'' =>
                  subst hc1eq hcReq
                  simp only [ExecCost.add]
                  have hstep : sgHtLoopRemCycRej (rem'' + 1 + 1) =
                      sgHtLoopRemCycRej (rem'' + 1) + htMaxCtr l * sgCtrCycBudget l + sgSubCycles l (htHeight l) + 100 := rfl
                  rw [hstep]; omega
              | inr tup =>
                rcases tup with ⟨s1s', oths', auths', ctrs'⟩
                obtain ⟨htpc, ht2, hpf, hcycR⟩ := hOut
                refine ⟨htpc, ht2, hpf, ?_⟩
                subst hc1eq hcReq
                simp only [ExecCost.add]
                have hstep : sgHtLoopRemCycOk (rem' + 1) =
                    sgHtLoopRemCycOk rem' + htMaxCtr l * sgCtrCycBudget l + sgSubCycles l (htHeight l) + 100 := rfl
                rw [hstep]; omega)
          refine hNext.conseq (by omega) ?_
          rintro t out c2 ⟨_, _, cS, cRest, _, _, ⟨hE, hR, hD, hF, hOut⟩, _, rfl⟩ _
          refine ⟨hE, hR, hD, hF, ?_⟩
          cases out with
          | inl fl => exact ⟨hOut.1, hOut.2.1, hOut.2.2.1, hOut.2.2.2.1, hOut.2.2.2.2.1, by simpa [ExecCost.add] using hOut.2.2.2.2.2⟩
          | inr tup =>
            rcases tup with ⟨s1s', oths', auths', ctrs'⟩
            exact ⟨hOut.1, hOut.2.1, hOut.2.2.1, by simpa [ExecCost.add] using hOut.2.2.2⟩)
    refine hBind1.conseq (by simp only [sgHtLoopRemSteps, l]; omega) ?_
    rintro t out c ⟨_, _, c1, c2, _, _, ⟨hE, hR, hD, hF, hOut⟩, _, rfl⟩ _
    refine ⟨hE, hR, hD, hF, ?_⟩
    cases out with
    | inl fl => exact ⟨hOut.1, hOut.2.1, hOut.2.2.1, hOut.2.2.2.1, hOut.2.2.2.2.1, by simpa [ExecCost.add] using hOut.2.2.2.2.2⟩
    | inr tup =>
      rcases tup with ⟨s1s', oths', auths', ctrs'⟩
      exact ⟨hOut.1, hOut.2.1, hOut.2.2.1, by simpa [ExecCost.add] using hOut.2.2.2⟩


/-! ============================================================================
    SECTION 8: `sg_hmsg_loop` (`signTryLoopMemo`) Refinement
    ============================================================================ -/

private theorem r97_zeroExtend_node (r : RVal) :
    nodeLo0 (r.zeroExtend 129) = BitVec.ofNat 64 (r.toNat % 2 ^ 64) ∧
    nodeLo1 (r.zeroExtend 129) = BitVec.ofNat 64 (r.toNat / 2 ^ 64) ∧
    nodeHiBit (r.zeroExtend 129) = 0 := by
  have hr : r.toNat < 2 ^ 97 := r.isLt
  have hz : (r.zeroExtend 129).toNat = r.toNat := by
    change (BitVec.setWidth 129 r).toNat = r.toNat
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hz, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : r.toNat / 2 ^ 64 < 2 ^ 64)]
  · rw [nodeHiBit_eq_div, hz]; exact Nat.div_eq_of_lt (by omega)

private theorem rOfAns_words (ans : BitVec 256) :
    BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) = ansWord ans 0 ∧
    BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) = ((ansWord ans 1 <<< 31) >>> 31) := by
  have hto : (rOfAns ans).toNat = ans.toNat % 2 ^ 97 := by
    unfold rOfAns; simp [BitVec.extractLsb'_toNat]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hto, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
    simp [ansWord, BitVec.extractLsb'_toNat]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hto, bv_shl_shr_toNat _ 31 (by decide)]
    have hw1 : (ansWord ans 1).toNat = ans.toNat / 2 ^ 64 % 2 ^ 64 := by
      simp [ansWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rw [hw1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))]
    have hdiv : (ans.toNat % 2 ^ 97) / 2 ^ 64 = (ans.toNat / 2 ^ 64) % 2 ^ 33 := by
      rw [show 2 ^ 97 = 2 ^ 64 * 2 ^ 33 by decide, Nat.mod_mul_right_div_self]
    rw [hdiv, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 33)) (by decide : 2 ^ 33 < 2 ^ 64))]

private theorem sg_mkParsedSig_encodable (s : MachineState) (r : RVal)
    (ftsS1 : Node) (ftsCh ftsAuth s1s oths auths : List Node) (ctrs : List Nat)
    (hfts : FtsNarrOutAt s ftsS1 ftsCh ftsAuth)
    (hht : HtLayersPrefixAt s 4 s1s oths auths ctrs.reverse)
    (hrn : NarrAt s TOTAL_NODES (r.zeroExtend 129)) :
    let p := mkParsedSig r ftsS1 ftsCh ftsAuth s1s oths auths ctrs
    Encodable p ∧ CtrsAt s p.ctrsHt ∧ NarrSigAt s p := by
  intro p
  have hlayer : ∀ l < 4,
      s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (ctrs.getD l 0) ∧
      ctrs.getD l 0 < htMaxCtr l ∧
      NarrAt s l (s1s.getD l 0) ∧ InStep1 (s1s.getD l 0) ∧
      (∀ k < htL l - 1, NarrAt s (NARR_HT_OTH_BASE l + k) (oths.getD ((htChainBase l - 50) + k) 0) ∧
        InChain (oths.getD ((htChainBase l - 50) + k) 0)) ∧
      (∀ k < htHeight l, NarrAt s (NARR_HT_AUTH_BASE l + k) (auths.getD ((htMerkleBase l - 3) + k) 0) ∧
        InMerkle (auths.getD ((htMerkleBase l - 3) + k) 0)) := by
    intro l hl
    simpa [List.reverse_reverse] using hht.2.2.2.2 l hl hl
  have hchainSlot : ∀ k : Fin CHAIN_SLOTS,
      NarrAt s (STEP1_SLOTS + k.val) (p.chains k) ∧ InChain (p.chains k) := by
    intro k
    have hk := k.isLt; unfold CHAIN_SLOTS at hk
    unfold p mkParsedSig; dsimp only
    by_cases h50 : k.val < 50
    · simp only [h50, ↓reduceIte, STEP1_SLOTS]
      exact ⟨hfts.2.2.1 ⟨k.val, h50⟩, hfts.2.2.2.2.2.2.1 ⟨k.val, h50⟩⟩
    · simp only [h50, ↓reduceIte, STEP1_SLOTS]
      by_cases h70 : k.val < 70
      · have := (hlayer 0 (by decide)).2.2.2.2.1 (k.val - 50) (by simp [htL]; omega)
        simpa [NARR_HT_OTH_BASE, htChainBase, show 55 + (k.val - 50) = 5 + k.val by omega] using this
      · by_cases h91 : k.val < 91
        · have := (hlayer 1 (by decide)).2.2.2.2.1 (k.val - 70) (by simp [htL]; omega)
          simpa [NARR_HT_OTH_BASE, htChainBase, show 75 + (k.val - 70) = 5 + k.val by omega,
            show 20 + (k.val - 70) = k.val - 50 by omega] using this
        · by_cases h110 : k.val < 110
          · have := (hlayer 2 (by decide)).2.2.2.2.1 (k.val - 91) (by simp [htL]; omega)
            simpa [NARR_HT_OTH_BASE, htChainBase, show 96 + (k.val - 91) = 5 + k.val by omega,
              show 41 + (k.val - 91) = k.val - 50 by omega] using this
          · have := (hlayer 3 (by decide)).2.2.2.2.1 (k.val - 110) (by simp [htL]; omega)
            simpa [NARR_HT_OTH_BASE, htChainBase, show 115 + (k.val - 110) = 5 + k.val by omega,
              show 60 + (k.val - 110) = k.val - 50 by omega] using this
  have hmerkleSlot : ∀ k : Fin MERKLE_SLOTS,
      NarrAt s (STEP1_SLOTS + CHAIN_SLOTS + k.val) (p.merkle k) ∧ InMerkle (p.merkle k) := by
    intro k
    have hk := k.isLt; unfold MERKLE_SLOTS at hk
    unfold p mkParsedSig; dsimp only
    by_cases h3 : k.val < 3
    · simp only [h3, ↓reduceIte, STEP1_SLOTS, CHAIN_SLOTS]
      exact ⟨hfts.2.2.2.2.1 ⟨k.val, h3⟩, hfts.2.2.2.2.2.2.2 ⟨k.val, h3⟩⟩
    · simp only [h3, ↓reduceIte, STEP1_SLOTS, CHAIN_SLOTS]
      by_cases h12 : k.val < 12
      · have := (hlayer 0 (by decide)).2.2.2.2.2 (k.val - 3) (by simp [htHeight]; omega)
        simpa [NARR_HT_AUTH_BASE, htMerkleBase, show 140 + (k.val - 3) = 5 + 132 + k.val by omega] using this
      · by_cases h22 : k.val < 22
        · have := (hlayer 1 (by decide)).2.2.2.2.2 (k.val - 12) (by simp [htHeight]; omega)
          simpa [NARR_HT_AUTH_BASE, htMerkleBase, show 149 + (k.val - 12) = 5 + 132 + k.val by omega,
            show 9 + (k.val - 12) = k.val - 3 by omega] using this
        · by_cases h31 : k.val < 31
          · have := (hlayer 2 (by decide)).2.2.2.2.2 (k.val - 22) (by simp [htHeight]; omega)
            simpa [NARR_HT_AUTH_BASE, htMerkleBase, show 159 + (k.val - 22) = 5 + 132 + k.val by omega,
              show 19 + (k.val - 22) = k.val - 3 by omega] using this
          · have := (hlayer 3 (by decide)).2.2.2.2.2 (k.val - 31) (by simp [htHeight]; omega)
            simpa [NARR_HT_AUTH_BASE, htMerkleBase, show 168 + (k.val - 31) = 5 + 132 + k.val by omega,
              show 28 + (k.val - 31) = k.val - 3 by omega] using this
  have hs1Slot : ∀ k : Fin STEP1_SLOTS, NarrAt s k.val (p.step1 k) ∧ InStep1 (p.step1 k) := by
    intro k
    have hk := k.isLt; unfold STEP1_SLOTS at hk
    unfold p mkParsedSig; dsimp only
    by_cases h4 : k.val < D_LAYERS
    · simp only [h4, ↓reduceIte]; exact ⟨(hlayer k.val h4).2.2.1, (hlayer k.val h4).2.2.2.1⟩
    · have hk4 : k.val = 4 := by unfold D_LAYERS at h4; omega
      simp only [h4, ↓reduceIte, hk4]; exact ⟨hfts.1, hfts.2.2.2.2.2.1⟩
  refine ⟨⟨fun l => (hlayer l.val l.isLt).2.1, fun k => (hs1Slot k).2, fun k => (hchainSlot k).2, fun k => (hmerkleSlot k).2⟩,
    fun l => (hlayer l.val l.isLt).1,
    ⟨fun k => (hs1Slot k).1, fun k => (hchainSlot k).1, fun k => (hmerkleSlot k).1, hrn⟩⟩

private theorem sg_hmsg_next_steps (r : RVal) (trialI : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_sg_hmsg_next)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (r.toNat % 2 ^ 64))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (r.toNat / 2 ^ 64))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 trialI)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 M_FTS) :
    ∃ t : MachineState,
      Steps signImage s 7 7 t ∧
      t.pc = SG_PC_sg_hmsg_loop ∧
      t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      t.getReg .x8 = BitVec.ofNat 64 ((r + 1#97).toNat % 2 ^ 64) ∧
      t.getReg .x9 = BitVec.ofNat 64 ((r + 1#97).toNat / 2 ^ 64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (trialI + 1) ∧
      t.getReg .x19 = BitVec.ofNat 64 M_FTS ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst := symRun_steps sgSymHmsgNext (by simpa [SG_PC_sg_hmsg_next] using sg_sub 76 7 (by decide)) s
    (by simpa [SG_PC_sg_hmsg_next] using hpc) trivial
  set t := sgSymHmsgNext.res.st.toState s (sgSymHmsgNext.res.pc.eval s) with ht
  have heq : sgSymHmsgNext.res.steps = 7 ∧ sgSymHmsgNext.res.cycles = 7 := ⟨rfl, rfl⟩
  refine ⟨t, Steps.of_eq hst heq.1 heq.2,
    by simp only [ht, SymState.toState_pc, sgSymHmsgNext.res, E.eval]; rfl,
    (SymState.regsPreserved sgPres_HmsgNext s _ .x2 (by decide)).trans h2,
    ?_, ?_, ?_,
    (SymState.regsPreserved sgPres_HmsgNext s _ .x19 (by decide)).trans h19,
    SymState.memEq_of_nil sgMemNil_HmsgNext s _⟩
  · simp only [ht, SymState.toState_getReg, sgSymHmsgNext.res, RegFile.get, E.eval, BinOp.eval, h8]
    exact r97_inc_lo r
  · simp only [ht, SymState.toState_getReg, sgSymHmsgNext.res, RegFile.get, E.eval, BinOp.eval, h8, h9,
      show (31#64 : Word).toNat % 64 = 31 from rfl]
    exact r97_inc_hi r
  · simp only [ht, SymState.toState_getReg, sgSymHmsgNext.res, RegFile.get, E.eval, BinOp.eval, h18]
    exact bv_ofNat_add trialI 1

private theorem sg_hmsg_setup_steps (skSeed skPrf : BitVec 128) (msg : Message) (bl : BadList)
    (r : RVal) (trialI : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_sg_hmsg_setup)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (r.toNat % 2 ^ 64))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (r.toNat / 2 ^ 64))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 trialI)
    (henv : SgEnvAt s skSeed skPrf msg bl) :
    ∃ t : MachineState,
      Steps signImage s 13 13 t ∧
      t.pc = SG_PC_sg_hmsg_loop ∧
      t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      t.getReg .x8 = BitVec.ofNat 64 (r.toNat % 2 ^ 64) ∧
      t.getReg .x9 = BitVec.ofNat 64 (r.toNat / 2 ^ 64) ∧
      t.getReg .x18 = BitVec.ofNat 64 trialI ∧
      t.getReg .x19 = BitVec.ofNat 64 M_FTS ∧
      SgEnvAt t skSeed skPrf msg bl ∧
      HbufHMsgReady t msg := by
  have hst := symRun_steps sgSymHmsgSetup (by simpa [SG_PC_sg_hmsg_setup] using sg_sub 32 13 (by decide)) s
    (by simpa [SG_PC_sg_hmsg_setup] using hpc) trivial
  set t := sgSymHmsgSetup.res.st.toState s (sgSymHmsgSetup.res.pc.eval s) with ht
  have heq : sgSymHmsgSetup.res.steps = 13 ∧ sgSymHmsgSetup.res.cycles = 13 := ⟨rfl, rfl⟩
  have hreg := SymState.regsPreserved sgPres_HmsgSetup s (sgSymHmsgSetup.res.pc.eval s)
  have hmem : MemEqOutside [(0x1000, 0x1040)] s t := memEqOutside_of_const sgMemOut_HmsgSetup s (sgSymHmsgSetup.res.pc.eval s)
  refine ⟨t, Steps.of_eq hst heq.1 heq.2,
    by simp only [ht, SymState.toState_pc, sgSymHmsgSetup.res, E.eval]; rfl,
    (hreg .x2 (by decide)).trans h2,
    (hreg .x8 (by decide)).trans h8,
    (hreg .x9 (by decide)).trans h9,
    (hreg .x18 (by decide)).trans h18,
    by simp only [ht, SymState.toState_getReg, sgSymHmsgSetup.res, RegFile.get, E.eval, M_FTS, FTS_CTR_BITS]; decide,
    sgEnvAt_of_frame henv hmem (by intro rng hr; simp at hr; subst hr; simp [RODATA_LO]),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_H_MSG]
    repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
      show (0x30#64 : Word) = ADDR_MSG from rfl, henv.2.2.1.1]
    repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
      show (0x38#64 : Word) = ADDR_MSG + 8#64 from rfl, henv.2.2.1.2.1]
    repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
      show (0x40#64 : Word) = ADDR_MSG + 16#64 from rfl, henv.2.2.1.2.2.1]
    repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
      show (0x48#64 : Word) = ADDR_MSG + 24#64 from rfl, henv.2.2.1.2.2.2]
    repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  · simp only [ht, SymState.toState_getMem, sgSymHmsgSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
      show (0x1000#64 + 56#64 : Word) = 0x1038#64 from rfl]
    rw [if_neg (by decide), if_pos trivial]

private theorem sg_ht_rej_steps (skSeed skPrf : BitVec 128) (msg : Message) (bl : BadList)
    (r : RVal) (trialI : Nat) (dig : BitVec 256) (fl : Nat) (hfl : fl < 4)
    (s : MachineState)
    (hpc : s.pc = SG_PC_sg_ht_rej)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO - 16#64)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 fl)
    (henv : SgEnvAt s skSeed skPrf msg bl)
    (hrst : RStateSaved s r trialI)
    (hdig : DigAt s dig) :
    let pos := (ansWord dig 0).toNat / 2 ^ 27
    if bl.length + 1 > REJ_CAP then
      ∃ t : MachineState, Steps signImage s 9 9 t ∧
        fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 1#64
    else
      ∃ t : MachineState, ∃ st : Nat, st ≤ 51 ∧
        Steps signImage s st st t ∧
        t.pc = SG_PC_sg_hmsg_loop ∧
        t.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
        t.getReg .x8 = BitVec.ofNat 64 ((r + 1#97).toNat % 2 ^ 64) ∧
        t.getReg .x9 = BitVec.ofNat 64 ((r + 1#97).toNat / 2 ^ 64) ∧
        t.getReg .x18 = BitVec.ofNat 64 (trialI + 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 M_FTS ∧
        SgEnvAt t skSeed skPrf msg (bl ++ [(fl, pos / 2 ^ htBitOffset fl)]) ∧
        HbufHMsgReady t msg := by
  intro pos
  have hbl := henv.2.2.2.2.2.1
  have hspRest : (BitVec.ofNat 64 RODATA_LO - 16#64) + 16#64 = BitVec.ofNat 64 RODATA_LO := by
    unfold RODATA_LO; decide
  have hst0 := symRun_steps sgSymRej0 (by simpa [SG_PC_sg_ht_rej] using sg_sub 183 7 (by decide)) s
    (by simpa [SG_PC_sg_ht_rej] using hpc) trivial
  set u0 := sgSymRej0.res.st.toState s (sgSymRej0.res.pc.eval s) with hu0
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNil_Rej0 s _
  have h0eq : sgSymRej0.res.steps = 7 ∧ sgSymRej0.res.cycles = 7 := ⟨rfl, rfl⟩
  have hu0_2 : u0.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
    simp only [hu0, SymState.toState_getReg, sgSymRej0.res, RegFile.get, E.eval, BinOp.eval, h2, hspRest]
  have hu0_3 : u0.getReg .x3 = BitVec.ofNat 64 fl := by
    simp only [hu0, SymState.toState_getReg, sgSymRej0.res, RegFile.get, E.eval, h3]
  have hu0_5 : u0.getReg .x5 = ADDR_RSTATE := by
    simp only [hu0, SymState.toState_getReg, sgSymRej0.res, RegFile.get, E.eval, ADDR_RSTATE]
  have hu0_6 : u0.getReg .x6 = BitVec.ofNat 64 bl.length := by
    simp only [hu0, SymState.toState_getReg, sgSymRej0.res, RegFile.get, E.eval, Addr.eval,
      show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, henv.2.2.2.2.2.2.1]
  have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (bl.length + 1) := by
    simp only [hu0, SymState.toState_getReg, sgSymRej0.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, henv.2.2.2.2.2.2.1]
    exact bv_ofNat_add bl.length 1
  by_cases hover : bl.length + 1 > REJ_CAP
  · simp only [hover, ↓reduceIte]
    have hu0pc : u0.pc = SG_PC_sg_fail := by
      simp only [hu0, SymState.toState_pc, sgSymRej0.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval,
        show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, henv.2.2.2.2.2.2.1, bv_ofNat_add bl.length 1]
      have hlt : BitVec.ult 11#64 (BitVec.ofNat 64 (bl.length + 1)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, show (11#64 : Word).toNat = 11 from rfl, decide_eq_true_eq]
        unfold REJ_CAP at hbl hover; omega
      rw [hlt]; rfl
    obtain ⟨t, hstF, _, hft, ht5, ht10⟩ := sg_fail_steps u0 hu0pc
    exact ⟨t, Steps.of_eq (hst0.trans hstF) (by omega) (by omega), hft, ht5, ht10⟩
  · simp only [hover, ↓reduceIte]
    have hblLt : bl.length + 1 ≤ REJ_CAP := by omega
    have hu0pc : u0.pc = 0x12f8#64 := by
      simp only [hu0, SymState.toState_pc, sgSymRej0.res, E.eval, CmpOp.eval, BinOp.eval, Addr.eval,
        show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, henv.2.2.2.2.2.2.1, bv_ofNat_add bl.length 1]
      have hlt : BitVec.ult 11#64 (BitVec.ofNat 64 (bl.length + 1)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, show (11#64 : Word).toNat = 11 from rfl, decide_eq_false_iff_not]
        unfold REJ_CAP at hbl hover; omega
      rw [hlt]; rfl
    -- `sgSymRejL0` (`[190..193)`): stores `bl.length + 1` at `RSTATE[24]` and checks `fl = 0`
    have hstL0 := symRun_steps sgSymRejL0 (by simpa using sg_sub 190 3 (by decide)) u0 hu0pc
      (by simp only [Result.obligs, sgSymRejL0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_5, ADDR_RSTATE]; decide)
    set u1 := sgSymRejL0.res.st.toState u0 (sgSymRejL0.res.pc.eval u0) with hu1
    have hL0eq : sgSymRejL0.res.steps = 3 ∧ sgSymRejL0.res.cycles = 3 := ⟨rfl, rfl⟩
    have hmem01 : MemEqOutside [(0x1278, 0x1280)] s u1 := fun a ha => by
      have hm := SymState.memEqOutside (st := sgSymRejL0.res.st) (ranges := [(0x1278, 0x1280)]) u0 (sgSymRejL0.res.pc.eval u0) (by
        intro kv hkv addr had; have hd := had (0x1278, 0x1280) List.mem_cons_self
        simp only [sgSymRejL0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
        simp only [Addr.eval, E.eval, hu0_5, ADDR_RSTATE]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega) a ha
      exact hm.trans (hmem0 a)
    have hu1_rc : u1.getMem (ADDR_RSTATE + 24#64) = BitVec.ofNat 64 (bl.length + 1) := by
      simp only [hu1, SymState.toState_getMem, sgSymRejL0.res, memEval, Addr.eval, E.eval, hu0_5, hu0_7, ADDR_RSTATE, ite_true]
    have hu1_2 : u1.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by simp only [hu1, SymState.toState_getReg, sgSymRejL0.res, RegFile.get, E.eval, hu0_2]
    have hu1_3 : u1.getReg .x3 = BitVec.ofNat 64 fl := by simp only [hu1, SymState.toState_getReg, sgSymRejL0.res, RegFile.get, E.eval, hu0_3]
    have hu1_5 : u1.getReg .x5 = ADDR_RSTATE := by simp only [hu1, SymState.toState_getReg, sgSymRejL0.res, RegFile.get, E.eval, hu0_5]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 bl.length := by simp only [hu1, SymState.toState_getReg, sgSymRejL0.res, RegFile.get, E.eval, hu0_6]
    -- Dispatch `fl ∈ {0, 1, 2, 3}` to arrive at `SG_PC_sg_sh_ok` (`0x1320`) with `x7 = htBitOffset fl`
    have hToShOk : ∃ uSh : MachineState, ∃ kSh : Nat, kSh ≤ 7 ∧
        Steps signImage u1 kSh kSh uSh ∧
        uSh.pc = SG_PC_sg_sh_ok ∧
        uSh.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
        uSh.getReg .x5 = ADDR_RSTATE ∧
        uSh.getReg .x6 = BitVec.ofNat 64 bl.length ∧
        uSh.getReg .x7 = BitVec.ofNat 64 (htBitOffset fl) ∧
        (∀ a, uSh.getMem a = u1.getMem a) := by
      have hfl4 : fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 := by omega
      rcases hfl4 with rfl | rfl | rfl | rfl
      · refine ⟨u1, 0, by decide, Steps.refl u1, ?_, hu1_2, hu1_5, hu1_6, ?_, fun _ => rfl⟩
        · simp only [hu1, SymState.toState_pc, sgSymRejL0.res, E.eval, CmpOp.eval, hu0_3]; decide
        · simp only [hu1, SymState.toState_getReg, sgSymRejL0.res, RegFile.get, E.eval, htBitOffset]
      · have hu1pc : u1.pc = 0x1304#64 := by simp only [hu1, SymState.toState_pc, sgSymRejL0.res, E.eval, CmpOp.eval, hu0_3]; decide
        have hstL1 := symRun_steps sgSymRejL1 (by simpa using sg_sub 193 3 (by decide)) u1 hu1pc trivial
        set u2 := sgSymRejL1.res.st.toState u1 (sgSymRejL1.res.pc.eval u1) with hu2
        refine ⟨u2, 3, by decide, Steps.of_eq hstL1 rfl rfl,
          by simp only [hu2, SymState.toState_pc, sgSymRejL1.res, E.eval, CmpOp.eval, hu1_3]; decide,
          by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_2],
          by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_5],
          by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_6],
          by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, htBitOffset],
          SymState.memEq_of_nil sgMemNil_RejL1 u1 _⟩
      · have hu1pc : u1.pc = 0x1304#64 := by simp only [hu1, SymState.toState_pc, sgSymRejL0.res, E.eval, CmpOp.eval, hu0_3]; decide
        have hstL1 := symRun_steps sgSymRejL1 (by simpa using sg_sub 193 3 (by decide)) u1 hu1pc trivial
        set u2 := sgSymRejL1.res.st.toState u1 (sgSymRejL1.res.pc.eval u1) with hu2
        have hu2pc : u2.pc = 0x1310#64 := by simp only [hu2, SymState.toState_pc, sgSymRejL1.res, E.eval, CmpOp.eval, hu1_3]; decide
        have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 2 := by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_3]
        have hstL2 := symRun_steps sgSymRejL2 (by simpa using sg_sub 196 3 (by decide)) u2 hu2pc trivial
        set u3 := sgSymRejL2.res.st.toState u2 (sgSymRejL2.res.pc.eval u2) with hu3
        refine ⟨u3, 6, by decide, Steps.of_eq (hstL1.trans hstL2) rfl rfl,
          by simp only [hu3, SymState.toState_pc, sgSymRejL2.res, E.eval, CmpOp.eval, hu2_3]; decide,
          by simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_2],
          by simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_5],
          by simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_6],
          by simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval, htBitOffset],
          fun a => (SymState.memEq_of_nil sgMemNil_RejL2 u2 _ a).trans (SymState.memEq_of_nil sgMemNil_RejL1 u1 _ a)⟩
      · have hu1pc : u1.pc = 0x1304#64 := by simp only [hu1, SymState.toState_pc, sgSymRejL0.res, E.eval, CmpOp.eval, hu0_3]; decide
        have hstL1 := symRun_steps sgSymRejL1 (by simpa using sg_sub 193 3 (by decide)) u1 hu1pc trivial
        set u2 := sgSymRejL1.res.st.toState u1 (sgSymRejL1.res.pc.eval u1) with hu2
        have hu2pc : u2.pc = 0x1310#64 := by simp only [hu2, SymState.toState_pc, sgSymRejL1.res, E.eval, CmpOp.eval, hu1_3]; decide
        have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 3 := by simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_3]
        have hstL2 := symRun_steps sgSymRejL2 (by simpa using sg_sub 196 3 (by decide)) u2 hu2pc trivial
        set u3 := sgSymRejL2.res.st.toState u2 (sgSymRejL2.res.pc.eval u2) with hu3
        have hu3pc : u3.pc = 0x131c#64 := by simp only [hu3, SymState.toState_pc, sgSymRejL2.res, E.eval, CmpOp.eval, hu2_3]; decide
        have hstL3 := symRun_steps sgSymRejL3 (by simpa using sg_sub 199 1 (by decide)) u3 hu3pc trivial
        set u4 := sgSymRejL3.res.st.toState u3 (sgSymRejL3.res.pc.eval u3) with hu4
        refine ⟨u4, 7, by decide, Steps.of_eq ((hstL1.trans hstL2).trans hstL3) rfl rfl,
          by simp only [hu4, SymState.toState_pc, sgSymRejL3.res, E.eval]; decide,
          by simp only [hu4, SymState.toState_getReg, sgSymRejL3.res, RegFile.get, E.eval]; simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_2],
          by simp only [hu4, SymState.toState_getReg, sgSymRejL3.res, RegFile.get, E.eval]; simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_5],
          by simp only [hu4, SymState.toState_getReg, sgSymRejL3.res, RegFile.get, E.eval]; simp only [hu3, SymState.toState_getReg, sgSymRejL2.res, RegFile.get, E.eval]; simp only [hu2, SymState.toState_getReg, sgSymRejL1.res, RegFile.get, E.eval, hu1_6],
          by simp only [hu4, SymState.toState_getReg, sgSymRejL3.res, RegFile.get, E.eval, htBitOffset],
          fun a => (SymState.memEq_of_nil sgMemNil_RejL3 u3 _ a).trans ((SymState.memEq_of_nil sgMemNil_RejL2 u2 _ a).trans (SymState.memEq_of_nil sgMemNil_RejL1 u1 _ a))⟩
    obtain ⟨uSh, kSh, hkShLe, hstSh, huShpc, huSh_2, huSh_5, huSh_6, huSh_7, hmemSh⟩ := hToShOk
    -- `sgSymShOkA` (`[200..211)`, 11 steps): writes `(htBitOffset fl, pos / 2 ^ htBitOffset fl)` at `ADDR_BAD_LIST + 16 * bl.length`
    have hbadA0 : (BitVec.ofNat 64 bl.length <<< 4) + ADDR_BAD_LIST = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp [ADDR_BAD_LIST]; unfold REJ_CAP at hbl; omega
    have hbadA8 : (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length)) + 8#64 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_BAD_LIST, BitVec.toNat_add]; unfold REJ_CAP at hbl; omega
    have hvalB0 : accessValid (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length)) 8 = true := by
      apply accessValid_of_nat
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST, MEMORY_BYTES]; unfold REJ_CAP at hbl; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; omega
    have hvalB8 : accessValid (ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length + 8)) 8 = true := by
      apply accessValid_of_nat
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST, MEMORY_BYTES]; unfold REJ_CAP at hbl; omega
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_BAD_LIST]; omega
    have hbadA8' : BitVec.ofNat 64 bl.length <<< 4 + 0x1888#64 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [ADDR_BAD_LIST, BitVec.toNat_ofNat]; unfold REJ_CAP at hbl; omega
    have hstA := symRun_steps sgSymShOkA (by simpa [SG_PC_sg_sh_ok] using sg_sub 200 11 (by decide)) uSh
      (by simpa [SG_PC_sg_sh_ok] using huShpc)
      (by simp only [Result.obligs, sgSymShOkA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            huSh_6, show (4#64 : Word).toNat % 64 = 4 from rfl, show (0x1880#64 : Word) = ADDR_BAD_LIST from rfl,
            hbadA0, hbadA8, hbadA8']
          exact ⟨hvalB8, hvalB0⟩)
    set uA := sgSymShOkA.res.st.toState uSh (sgSymShOkA.res.pc.eval uSh) with huA
    have hAeq : sgSymShOkA.res.steps = 11 ∧ sgSymShOkA.res.cycles = 11 := ⟨rfl, rfl⟩
    have huApc : uA.pc = 0x134c#64 := by simp only [huA, SymState.toState_pc, sgSymShOkA.res, E.eval]
    have huA_2 : uA.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by simp only [huA, SymState.toState_getReg, sgSymShOkA.res, RegFile.get, E.eval, huSh_2]
    have huA_5 : uA.getReg .x5 = ADDR_RSTATE := by simp only [huA, SymState.toState_getReg, sgSymShOkA.res, RegFile.get, E.eval, huSh_5]
    have hmemShA : MemEqOutside [(0x1880 + 16 * bl.length, 0x1880 + 16 * bl.length + 16)] uSh uA := SymState.memEqOutside uSh _ (by
      intro kv hkv addr had; have hd := had _ List.mem_cons_self
      simp only [sgSymShOkA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval, E.eval, BinOp.eval, huSh_6, show (4#64 : Word).toNat % 64 = 4 from rfl,
           show (0x1880#64 : Word) = ADDR_BAD_LIST from rfl, hbadA0, hbadA8, hbadA8']
         intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; simp [ADDR_BAD_LIST] at this; unfold REJ_CAP at hbl; omega))
    have hmem0A : MemEqOutside [(0x1278, 0x1280), (0x1880 + 16 * bl.length, 0x1880 + 16 * bl.length + 16)] s uA := fun a ha => by
      rw [hmemShA a (fun rng hr => by simp at hr; subst hr; exact ha _ (by simp)),
        hmemSh a, hmem01 a (fun rng hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self)]
    have huShDig0 : uSh.getMem ADDR_DIG = ansWord dig 0 := by
      rw [hmemSh, hmem01 _ (by intro rng hr; simp at hr; subst hr; left; simp [ADDR_DIG])]; exact hdig.1
    have hposEq : (ansWord dig 0 >>> 27) = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      have : (ansWord dig 0).toNat < 2 ^ 64 := (ansWord dig 0).isLt
      exact (Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64)).symm
    have hposLt37 : pos < 2 ^ 37 := by have : (ansWord dig 0).toNat < 2 ^ 64 := (ansWord dig 0).isLt; omega
    have hnodeId : (BitVec.ofNat 64 pos >>> ((BitVec.ofNat 64 (htBitOffset fl)).toNat % 64)) =
        BitVec.ofNat 64 (pos / 2 ^ htBitOffset fl) := by
      have hshLt : htBitOffset fl < 64 := by
        have : fl = 0 ∨ fl = 1 ∨ fl = 2 ∨ fl = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : htBitOffset fl < 2 ^ 64),
        Nat.mod_eq_of_lt hshLt, Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : pos < 2 ^ 64))]
    -- `sgSymShOkB` (`[211..221)`, 10 steps): reloads `(r, trialI)`, increments, jumps to `SG_PC_sg_hmsg_setup`
    have hstB := symRun_steps sgSymShOkB (by simpa using sg_sub 211 10 (by decide)) uA huApc
      (by simp only [Result.obligs, sgSymShOkB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, huA_5, ADDR_RSTATE]; decide)
    set uB := sgSymShOkB.res.st.toState uA (sgSymShOkB.res.pc.eval uA) with huB
    have hBeq : sgSymShOkB.res.steps = 10 ∧ sgSymShOkB.res.cycles = 10 := ⟨rfl, rfl⟩
    have hmemAB : ∀ a, uB.getMem a = uA.getMem a := SymState.memEq_of_nil sgMemNil_ShOkB uA _
    have huArst : RStateSaved uA r trialI := rStateSaved_of_frame hrst hmem0A (by
      intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold REJ_CAP at hbl; omega))
    have huBpc : uB.pc = SG_PC_sg_hmsg_setup := by simp only [huB, SymState.toState_pc, sgSymShOkB.res, E.eval]; rfl
    have huB_2 : uB.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by simp only [huB, SymState.toState_getReg, sgSymShOkB.res, RegFile.get, E.eval, huA_2]
    have huB_8 : uB.getReg .x8 = BitVec.ofNat 64 ((r + 1#97).toNat % 2 ^ 64) := by
      simp only [huB, SymState.toState_getReg, sgSymShOkB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, huA_5, huArst.1]
      exact r97_inc_lo r
    have huB_9 : uB.getReg .x9 = BitVec.ofNat 64 ((r + 1#97).toNat / 2 ^ 64) := by
      simp only [huB, SymState.toState_getReg, sgSymShOkB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, huA_5, huArst.1, huArst.2.1,
        show (31#64 : Word).toNat % 64 = 31 from rfl]
      exact r97_inc_hi r
    have huB_18 : uB.getReg .x18 = BitVec.ofNat 64 (trialI + 1) := by
      simp only [huB, SymState.toState_getReg, sgSymShOkB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, huA_5, huArst.2.2]
      exact bv_ofNat_add trialI 1
    -- Establish `SgEnvAt uB` with `bl' = bl ++ [(fl, pos / 2 ^ htBitOffset fl)]`
    have hmem0B : MemEqOutside [(0x1278, 0x1280), (0x1880 + 16 * bl.length, 0x1880 + 16 * bl.length + 16)] s uB :=
      fun a ha => (hmemAB a).trans (hmem0A a ha)
    have henvB : SgEnvAt uB skSeed skPrf msg (bl ++ [(fl, pos / 2 ^ htBitOffset fl)]) := by
      have hkeepLo : ∀ a : Word, a.toNat < 0x0b78 → uB.getMem a = s.getMem a := fun a ha =>
        hmem0B a (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
      refine ⟨⟨(hkeepLo _ (by decide)).trans henv.1.1, (hkeepLo _ (by decide)).trans henv.1.2⟩,
        ⟨(hkeepLo _ (by decide)).trans henv.2.1.1, (hkeepLo _ (by decide)).trans henv.2.1.2⟩,
        ⟨(hkeepLo _ (by decide)).trans henv.2.2.1.1, (hkeepLo _ (by decide)).trans henv.2.2.1.2.1,
         (hkeepLo _ (by decide)).trans henv.2.2.1.2.2.1, (hkeepLo _ (by decide)).trans henv.2.2.1.2.2.2⟩,
        by unfold SigZeroAt; rw [readBuffer_eq_of_memEq s uB LAYOUT_SIG S_BYTES (fun a ha1 ha2 => hkeepLo a (by unfold LAYOUT_SIG at ha1; unfold LAYOUT_SIG S_BYTES at ha2; omega))]; exact henv.2.2.2.1,
        RoDataAt.of_memEqOutside henv.2.2.2.2.1 hmem0B (by
          intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (simp [RODATA_LO]; try (unfold REJ_CAP at hbl; omega))),
        ⟨by simp; omega, ?_, ?_⟩⟩
      · rw [List.length_append, List.length_singleton, hmemAB,
          hmemShA _ (by intro rng hr; simp at hr; subst hr; left; simp [ADDR_RSTATE]; omega),
          hmemSh, hu1_rc]
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < bl.length
        · have heqE : (bl ++ [(fl, pos / 2 ^ htBitOffset fl)])[k] = bl[k] := List.getElem_append_left hlt
          simp only [heqE]
          have hprev := henv.2.2.2.2.2.2.2 k hlt
          refine ⟨hprev.1, hprev.2.1, ?_, ?_⟩
          · rw [hmem0B _ (by
              intro rng hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_BAD_LIST, BitVec.toNat_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              unfold REJ_CAP at hbl
              rcases hr with rfl | rfl
              · right; omega
              · left; omega)]
            exact hprev.2.2.1
          · rw [hmem0B _ (by
              intro rng hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_BAD_LIST, BitVec.toNat_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              unfold REJ_CAP at hbl
              rcases hr with rfl | rfl
              · right; omega
              · left; omega)]
            exact hprev.2.2.2
        · have hkEq : k = bl.length := by omega
          subst hkEq
          have heqE : (bl ++ [(fl, pos / 2 ^ htBitOffset fl)])[bl.length] = (fl, pos / 2 ^ htBitOffset fl) := by
            rw [List.getElem_append_right le_rfl]; simp
          simp only [heqE]
          refine ⟨hfl, lt_of_le_of_lt (Nat.div_le_self _ _) hposLt37, ?_, ?_⟩
          · rw [hmemAB]
            simp only [huA, SymState.toState_getMem, sgSymShOkA.res, memEval, Addr.eval, E.eval, BinOp.eval,
              huSh_6, huSh_7, show (4#64 : Word).toNat % 64 = 4 from rfl, show (0x1880#64 : Word) = ADDR_BAD_LIST from rfl,
              hbadA0, hbadA8]
            rw [if_neg (by intro heq; have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; simp [ADDR_BAD_LIST] at this; unfold REJ_CAP at hbl; omega),
              if_pos trivial]
          · rw [hmemAB]
            simp only [huA, SymState.toState_getMem, sgSymShOkA.res, memEval, Addr.eval, E.eval, BinOp.eval,
              huSh_6, huSh_7, show (4#64 : Word).toNat % 64 = 4 from rfl, show (0x1880#64 : Word) = ADDR_BAD_LIST from rfl,
              show (0x1240#64 : Word) = ADDR_DIG from rfl, huShDig0,
              show (27#64 : Word).toNat % 64 = 27 from rfl, hposEq, hnodeId, hbadA0, hbadA8, hbadA8', ite_true]
    -- `sg_hmsg_setup_steps`: restores `HbufHMsgReady` and `s3 = M_FTS`, PC = `SG_PC_sg_hmsg_loop`
    obtain ⟨t, hstSup, htpc, ht2, ht8, ht9, ht18, ht19, htEnv, htHbuf⟩ :=
      sg_hmsg_setup_steps skSeed skPrf msg (bl ++ [(fl, pos / 2 ^ htBitOffset fl)]) (r + 1#97) (trialI + 1)
        uB huBpc huB_2 huB_8 huB_9 huB_18 henvB
    refine ⟨t, 7 + 3 + kSh + 11 + 10 + 13, by omega,
      Steps.of_eq (((((hst0.trans hstL0).trans hstSh).trans hstA).trans hstB).trans hstSup) (by omega) (by omega),
      htpc, ht2, ht8, ht9, ht18, ht19, htEnv, htHbuf⟩

private theorem sgTryLoop_spec (skSeed skPrf : BitVec 128) (r0 : RVal) (msg : Message) :
    let sp : Word := BitVec.ofNat 64 RODATA_LO
    ∀ (fuel trialI : Nat) (hsum : trialI + fuel = M_FTS) (bl : BadList) (s : MachineState),
      s.pc = SG_PC_sg_hmsg_loop →
      s.getReg .x2 = sp →
      s.getReg .x8 = BitVec.ofNat 64 ((rAt r0 trialI).toNat % 2 ^ 64) →
      s.getReg .x9 = BitVec.ofNat 64 ((rAt r0 trialI).toNat / 2 ^ 64) →
      s.getReg .x18 = BitVec.ofNat 64 trialI →
      s.getReg .x19 = BitVec.ofNat 64 M_FTS →
      SgEnvAt s skSeed skPrf msg bl →
      HbufHMsgReady s msg →
      SimRun signImage s (signTryLoopMemo skSeed r0 msg fuel trialI bl bl.length)
        (fuel * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length + 1) * SG_ATTEMPT_MAX_STEPS + 10)
        (fun t out c =>
          c.cycles ≤ fuel * SG_HMSG_CYC_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_REJ_CYC + SG_ATTEMPT_OK_CYC ∧
          fetch signImage t = some (.base .ECALL) ∧
          t.getReg .x5 = 1#64 ∧
          match out with
          | none => t.getReg .x10 = 1#64
          | some res => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = packSignRes res) := by
  intro sp fuel
  induction fuel with
  | zero =>
    intro trialI hsum bl s hpc h2 _ _ h18 h19 _ _
    have hiEq : trialI = M_FTS := by omega
    have hstG := symRun_steps sgSymHmsgGuard (by simpa [SG_PC_sg_hmsg_loop] using sg_sub 45 1 (by decide)) s
      (by simpa [SG_PC_sg_hmsg_loop] using hpc) trivial
    set u0 := sgSymHmsgGuard.res.st.toState s (sgSymHmsgGuard.res.pc.eval s) with hu0
    have hu0pc : u0.pc = SG_PC_sg_fail := by
      simp only [hu0, SymState.toState_pc, sgSymHmsgGuard.res, E.eval, CmpOp.eval, h18, h19, hiEq]
      simp [BitVec.ult]; rfl
    obtain ⟨t, hstF, _, hft, ht5, ht10⟩ := sg_fail_steps u0 hu0pc
    have hgeq : sgSymHmsgGuard.res.steps = 1 ∧ sgSymHmsgGuard.res.cycles = 1 := ⟨rfl, rfl⟩
    unfold signTryLoopMemo
    refine (SimRun.of_steps_val none (Steps.of_eq (hstG.trans hstF) (show sgSymHmsgGuard.res.steps + 2 = 3 from by rw [hgeq.1]) (show sgSymHmsgGuard.res.cycles + 2 = 3 from by rw [hgeq.2]))).conseq (by omega) ?_
    rintro t' out c ⟨rfl, rfl, rfl⟩ _
    exact ⟨le_trans (by decide : 3 ≤ 500000) (le_trans sg_attempt_ok_cyc_ge (Nat.le_add_left _ _)), hft, ht5, ht10⟩
  | succ fuel' ih =>
    intro trialI hsum bl s hpc h2 h8 h9 h18 h19 henv hhbuf
    have hbl := henv.2.2.2.2.2.1
    have hiLt : trialI < M_FTS := by omega
    -- 1. `sgSymHmsgGuard` (1) + `sgSymHmsgPrep` (8) + `ecall` (`wireHMsg`, 1 / 130)
    have hstG := symRun_steps sgSymHmsgGuard (by simpa [SG_PC_sg_hmsg_loop] using sg_sub 45 1 (by decide)) s
      (by simpa [SG_PC_sg_hmsg_loop] using hpc) trivial
    set u0 := sgSymHmsgGuard.res.st.toState s (sgSymHmsgGuard.res.pc.eval s) with hu0
    have hreg0 : RegsPreserved [] s u0 := SymState.regsPreserved sgPres_HmsgGuard s _
    have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNil_HmsgGuard s _
    have hu0pc : u0.pc = 0x10b8#64 := by
      simp only [hu0, SymState.toState_pc, sgSymHmsgGuard.res, E.eval, CmpOp.eval, h18, h19]
      have hcmp : (!BitVec.ult (BitVec.ofNat 64 trialI) (BitVec.ofNat 64 M_FTS)) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq]
        unfold M_FTS FTS_CTR_BITS at hiLt ⊢; omega
      rw [hcmp]; rfl
    have hstP := symRun_steps sgSymHmsgPrep (by simpa using sg_sub 46 8 (by decide)) u0 hu0pc trivial
    set u1 := sgSymHmsgPrep.res.st.toState u0 (sgSymHmsgPrep.res.pc.eval u0) with hu1
    have hreg01 : RegsPreserved [.x5, .x10, .x11, .x12] s u1 :=
      (hreg0.mono (by simp)).trans (SymState.regsPreserved sgPres_HmsgPrep u0 _) (fun _ h => h) (fun _ h => h)
    have hmem01 : MemEqOutside [(0x1008, 0x1018)] s u1 := fun a ha =>
      (memEqOutside_of_const sgMemOut_HmsgPrep u0 _ a ha).trans (hmem0 a)
    have hu1pc : u1.pc = 0x10d8#64 := by simp only [hu1, SymState.toState_pc, sgSymHmsgPrep.res, E.eval]
    have hu1_5  : u1.getReg .x5  = 0#64      := by simp only [hu1, SymState.toState_getReg, sgSymHmsgPrep.res, RegFile.get, E.eval]
    have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp only [hu1, SymState.toState_getReg, sgSymHmsgPrep.res, RegFile.get, E.eval, ADDR_HBUF]
    have hu1_11 : u1.getReg .x11 = 64#64     := by simp only [hu1, SymState.toState_getReg, sgSymHmsgPrep.res, RegFile.get, E.eval]
    have hu1_12 : u1.getReg .x12 = ADDR_DIG  := by simp only [hu1, SymState.toState_getReg, sgSymHmsgPrep.res, RegFile.get, E.eval, ADDR_DIG]
    have hhv : hashArgumentsValid u1 = true :=
      hashArgumentsValid_of u1 ADDR_HBUF ADDR_DIG 1 hu1_10 hu1_11 hu1_12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqEq : hashInput u1 = wireHMsg (rAt r0 trialI) msg := by
      rw [hashInput_eq_mkQuery u1 ADDR_HBUF 1 (by decide) hu1_10 hu1_11 (by decide) (by decide)]
      unfold wireHMsg; apply mkQuery_congr; intro k hk
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; left; simp [ADDR_HBUF])).trans hhbuf.1
      · simp only [hu1, SymState.toState_getMem, sgSymHmsgPrep.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
          show (0x1000#64 + 8#64 = 0x1008#64) from rfl, hreg0 .x8 (by simp), h8]
        rw [if_neg (by decide), if_pos trivial]
      · simp only [hu1, SymState.toState_getMem, sgSymHmsgPrep.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
          show (0x1000#64 + 16#64 = 0x1010#64) from rfl, hreg0 .x9 (by simp), h9]
        rw [if_pos trivial]
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hhbuf.2.1
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hhbuf.2.2.1
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hhbuf.2.2.2.1
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hhbuf.2.2.2.2.1
      · exact (hmem01 _ (by intro r hr; simp at hr; subst hr; right; simp [ADDR_HBUF])).trans hhbuf.2.2.2.2.2
    have hstPre : Steps signImage s 9 9 u1 := by
      have hg : sgSymHmsgGuard.res.steps = 1 ∧ sgSymHmsgGuard.res.cycles = 1 := ⟨rfl, rfl⟩
      have hp : sgSymHmsgPrep.res.steps = 8 ∧ sgSymHmsgPrep.res.cycles = 8 := ⟨rfl, rfl⟩
      exact Steps.of_eq (hstG.trans hstP) (by omega) (by omega)
    have hHash := SimRun.steps_then hstPre (SimRun.of_hash (sg_fetch_ecall 54 rfl u1 (by simpa using hu1pc)) hu1_5 hhv hqEq)
    -- Bind `wireHMsg` answer `dig`
    unfold signTryLoopMemo
    dsimp only
    have hBind := hHash.bind
      (ideal₂ := fun dig =>
        match decodeHMsg dig with
        | none => signTryLoopMemo skSeed r0 msg fuel' (trialI + 1) bl bl.length
        | some gd =>
            if badSkip bl gd.pos.val then
              signTryLoopMemo skSeed r0 msg fuel' (trialI + 1) bl bl.length
            else do
              let (children, ftsS1, ftsCh, ftsAuth) ← ftsSignM skSeed gd
              let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
              match htRes with
              | Sum.inl fl =>
                  let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                  if bl.length + 1 > REJ_CAP then pure none
                  else signTryLoopMemo skSeed r0 msg fuel' (trialI + 1) bl' (bl.length + 1)
              | Sum.inr res => pure (some (rAt r0 trialI, ftsS1, ftsCh, ftsAuth, res)))
      (m₂ := fuel' * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length + 1) * SG_ATTEMPT_MAX_STEPS + 180)
      (P₂ := fun _ _ c1 t out c2 =>
        c1.cycles + c2.cycles ≤ (fuel' + 1) * SG_HMSG_CYC_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_REJ_CYC + SG_ATTEMPT_OK_CYC ∧
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        match out with
        | none => t.getReg .x10 = 1#64
        | some res => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = packSignRes res)
      (by
        intro u2 dig c1 ⟨c', ⟨hu2Eq, hc'Eq⟩, _, hc1Eq⟩ _
        subst hu2Eq hc'Eq
        have hblkH : (wireHMsg (rAt r0 trialI) msg).blocks = 1 := wireHMsg_blocks ..
        have hc1Cyc : c1.cycles = 139 := by
          subst hc1Eq; simp [ExecCost.add, hblkH, ORACLE_QUERY_RISCV_CYCLES]
        have hu2pc : (writeHash u1 dig).pc = 0x10dc#64 := by rw [writeHash_pc, hu1pc]; rfl
        have hreg02 : RegsPreserved [.x5, .x10, .x11, .x12] s (writeHash u1 dig) := fun r hr => by
          rw [writeHash_getReg]; exact hreg01 r hr
        have hmem12 : MemEqOutside [(0x1240, 0x1260)] u1 (writeHash u1 dig) :=
          writeHash_memEqOutside u1 dig ADDR_DIG hu1_12 (by decide)
        have hmem02 : MemEqOutside [(0x1008, 0x1018), (0x1240, 0x1260)] s (writeHash u1 dig) := fun a ha =>
          (hmem12 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))).trans
            (hmem01 a (fun r hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self))
        have hdig2 : DigAt (writeHash u1 dig) dig := by
          have hw := writeHash_getMem_words u1 dig ADDR_DIG hu1_12 (by decide) (by decide)
          exact ⟨by simpa [BitVec.add_zero] using hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)⟩
        have henv2 : SgEnvAt (writeHash u1 dig) skSeed skPrf msg bl := sgEnvAt_of_frame henv hmem02 (by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> simp [RODATA_LO])
        have hhbuf2 : HbufHMsgReady (writeHash u1 dig) msg := by
          have hk : ∀ off, off = 0 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56 →
              (writeHash u1 dig).getMem (ADDR_HBUF + BitVec.ofNat 64 off) = s.getMem (ADDR_HBUF + BitVec.ofNat 64 off) := fun off ho =>
            hmem02 _ (by
              intro r hr; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [ADDR_HBUF, BitVec.toNat_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              rcases hr with rfl | rfl
              · rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
              · left; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          exact ⟨by simpa [BitVec.add_zero] using (hk 0 (Or.inl rfl)).trans (by simpa [BitVec.add_zero] using hhbuf.1),
            (hk 24 (Or.inr (Or.inl rfl))).trans hhbuf.2.1,
            (hk 32 (Or.inr (Or.inr (Or.inl rfl)))).trans hhbuf.2.2.1,
            (hk 40 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hhbuf.2.2.2.1,
            (hk 48 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hhbuf.2.2.2.2.1,
            (hk 56 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hhbuf.2.2.2.2.2⟩
        -- 2. `jal check_hmsg` (`55`) + `checkHMsg_spec` (`≤ 27`) + `sgSymBr56` (`56`)
        have hstJalCH := sg_jal_at 55 0x7e0000ef#32 0x7e0#21 rfl rfl (writeHash u1 dig) (by simpa using hu2pc)
        set u3 := ((writeHash u1 dig).setReg .x1 ((writeHash u1 dig).pc + 4#64)).setPC ((writeHash u1 dig).pc + signExtend21 0x7e0#21) with hu3
        have hu3pc : u3.pc = SG_PC_check_hmsg := by rw [hu3, pc_setPC, hu2pc]; decide
        have hu3_1 : u3.getReg .x1 = 0x10e0#64 := by rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc]; rfl
        have hmem23 : ∀ a, u3.getMem a = (writeHash u1 dig).getMem a := fun a => by rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]
        obtain ⟨u4, kCH, hkCHLe, hstCH, hu4pc, hu4_10, hregCH, hmemCH⟩ :=
          checkHMsg_spec Base.codeAt_checkHMsg_sign u3 hu3pc dig ⟨(hmem23 _).trans hdig2.1, (hmem23 _).trans hdig2.2.1, (hmem23 _).trans hdig2.2.2.1, (hmem23 _).trans hdig2.2.2.2⟩
        have hu4pc' : u4.pc = 0x10e0#64 := by rw [hu4pc, hu3_1]; decide
        have hstBr := symRun_steps sgSymBr56 (by simpa using sg_sub 56 1 (by decide)) u4 hu4pc' trivial
        set u5 := sgSymBr56.res.st.toState u4 (sgSymBr56.res.pc.eval u4) with hu5
        have hmem25 : ∀ a, u5.getMem a = (writeHash u1 dig).getMem a := fun a =>
          (SymState.memEq_of_nil sgMemNil_Br56 u4 _ a).trans ((hmemCH a).trans (hmem23 a))
        have hreg05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s u5 := fun r hr => by
          have hr1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
          have hrCH : r ∉ checkHMsgClob := by cases r <;> first | exact False.elim (hr (by decide)) | decide
          have hr02 : r ∉ ([.x5, .x10, .x11, .x12] : List Reg) := by cases r <;> first | exact False.elim (hr (by decide)) | decide
          rw [SymState.regsPreserved sgPres_Br56 u4 _ r (by simp), hregCH r hrCH, hu3, MachineState.getReg_setPC,
            MachineState.getReg_setReg_ne _ _ _ _ hr1.symm, hreg02 r hr02]
        have hstToU5 : Steps signImage (writeHash u1 dig) (kCH + 2) (kCH + 2) u5 := by
          have hbr : sgSymBr56.res.steps = 1 ∧ sgSymBr56.res.cycles = 1 := ⟨rfl, rfl⟩
          exact Steps.of_eq ((hstJalCH.trans hstCH).trans hstBr) (by omega) (by omega)
        have hEnv5 : SgEnvAt u5 skSeed skPrf msg bl := sgEnvAt_of_frame (rs := []) henv2 (fun a _ => hmem25 a) (by intro _ h; cases h)
        have hHbuf5 : HbufHMsgReady u5 msg := ⟨(hmem25 _).trans hhbuf2.1, (hmem25 _).trans hhbuf2.2.1,
          (hmem25 _).trans hhbuf2.2.2.1, (hmem25 _).trans hhbuf2.2.2.2.1,
          (hmem25 _).trans hhbuf2.2.2.2.2.1, (hmem25 _).trans hhbuf2.2.2.2.2.2⟩
        cases hdec : decodeHMsg dig with
        | none =>
          have hu5pc : u5.pc = SG_PC_sg_hmsg_next := by
            simp only [hu5, SymState.toState_pc, sgSymBr56.res, E.eval, CmpOp.eval, hu4_10, hdec, Option.isSome_none]; decide
          obtain ⟨u6, hstNx, hu6pc, hu6_2, hu6_8, hu6_9, hu6_18, hu6_19, hmem56⟩ :=
            sg_hmsg_next_steps (rAt r0 trialI) trialI u5 hu5pc
              ((hreg05 .x2 (by decide)).trans h2) ((hreg05 .x8 (by decide)).trans h8)
              ((hreg05 .x9 (by decide)).trans h9) ((hreg05 .x18 (by decide)).trans h18)
              ((hreg05 .x19 (by decide)).trans h19)
          rw [← rAt_succ r0 trialI] at hu6_8 hu6_9
          have hRec := ih (trialI + 1) (by omega) bl u6 hu6pc hu6_2 hu6_8 hu6_9 hu6_18 hu6_19
            (sgEnvAt_of_frame (rs := []) hEnv5 (fun a _ => hmem56 a) (by intro _ h; cases h))
            ⟨(hmem56 _).trans hHbuf5.1, (hmem56 _).trans hHbuf5.2.1, (hmem56 _).trans hHbuf5.2.2.1,
             (hmem56 _).trans hHbuf5.2.2.2.1, (hmem56 _).trans hHbuf5.2.2.2.2.1, (hmem56 _).trans hHbuf5.2.2.2.2.2⟩
          refine (SimRun.steps_then (hstToU5.trans hstNx) hRec).conseq (by unfold SG_HMSG_STEP_BUDGET; omega) ?_
          rintro t out c2 ⟨cR, ⟨hcycR, hft, ht5, hout⟩, _, hc2eq⟩ _
          exact ⟨by subst hc2eq; simp only [ExecCost.add, hc1Cyc, SG_HMSG_CYC_BUDGET] at *; omega, hft, ht5, hout⟩
        | some gd =>
          have hu5pc : u5.pc = 0x10e4#64 := by
            simp only [hu5, SymState.toState_pc, sgSymBr56.res, E.eval, CmpOp.eval, hu4_10, hdec, Option.isSome_some]; decide
          have hposDig : gd.pos.val = (ansWord dig 0).toNat / 2 ^ 27 := by
            unfold decodeHMsg decodeHMsgWords at hdec; dsimp only at hdec
            split_ifs at hdec; injection hdec with hgd; subst hgd; rfl
          have hposLt37 : gd.pos.val < 2 ^ 37 := by
            have := gd.pos.isLt; unfold HT_INST at this; omega
          -- 3. `sgSymBadPre` (`[57..61)`) + optional `sgBadChk_spec`
          have hstBP := symRun_steps sgSymBadPre (by simpa using sg_sub 57 4 (by decide)) u5 hu5pc trivial
          set u6 := sgSymBadPre.res.st.toState u5 (sgSymBadPre.res.pc.eval u5) with hu6
          have hmem56 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil sgMemNil_BadPre u5 _
          have hreg56 : RegsPreserved sgBadClob u5 u6 := SymState.regsPreserved sgPres_BadPre u5 _
          have hbpEq : sgSymBadPre.res.steps = 4 ∧ sgSymBadPre.res.cycles = 4 := ⟨rfl, rfl⟩
          have hBadDone : ∃ u7 : MachineState, ∃ kB : Nat,
              kB ≤ (if badSkip bl gd.pos.val then 76 else 79) ∧
              Steps signImage u5 kB kB u7 ∧
              u7.pc = (if badSkip bl gd.pos.val then SG_PC_sg_hmsg_next else SG_PC_sg_hmsg_ok) ∧
              RegsPreserved sgBadClob u5 u7 ∧
              (∀ a, u7.getMem a = u5.getMem a) := by
            by_cases hnil : bl.length = 0
            · have hblNil : bl = [] := List.eq_nil_of_length_eq_zero hnil
              have hskipF : badSkip bl gd.pos.val = false := by subst hblNil; rfl
              have hu6pc : u6.pc = SG_PC_sg_hmsg_ok := by
                simp only [hu6, SymState.toState_pc, sgSymBadPre.res, E.eval, CmpOp.eval, Addr.eval,
                  show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, hEnv5.2.2.2.2.2.2.1, hnil]; decide
              refine ⟨u6, 4, by simp [hskipF], Steps.of_eq hstBP hbpEq.1 hbpEq.2, by simp [hskipF, hu6pc], hreg56, hmem56⟩
            · have hposLen : 0 < bl.length := by omega
              have hu6pc : u6.pc = 0x10f4#64 := by
                simp only [hu6, SymState.toState_pc, sgSymBadPre.res, E.eval, CmpOp.eval, Addr.eval,
                  show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, hEnv5.2.2.2.2.2.2.1]
                have hne0 : (BitVec.ofNat 64 bl.length == 0#64) = false := by
                  simp only [beq_eq_false_iff_ne, ne_eq]; intro heq
                  have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at this; unfold REJ_CAP at hbl; omega
                rw [hne0]; rfl
              have hu6_6 : u6.getReg .x6 = BitVec.ofNat 64 bl.length := by
                simp only [hu6, SymState.toState_getReg, sgSymBadPre.res, RegFile.get, E.eval, Addr.eval,
                  show (0x1278#64 : Word) = ADDR_RSTATE + 24#64 from rfl, hEnv5.2.2.2.2.2.2.1]
              have hstBI := symRun_steps sgSymBadInit (by simpa using sg_sub 61 8 (by decide)) u6 hu6pc trivial
              set u6b := sgSymBadInit.res.st.toState u6 (sgSymBadInit.res.pc.eval u6) with hu6b
              have hbiEq : sgSymBadInit.res.steps = 8 ∧ sgSymBadInit.res.cycles = 8 := ⟨rfl, rfl⟩
              have hmem6b : ∀ a, u6b.getMem a = u5.getMem a := fun a => (SymState.memEq_of_nil sgMemNil_BadInit u6 _ a).trans (hmem56 a)
              have hreg56b : RegsPreserved sgBadClob u5 u6b :=
                hreg56.trans (SymState.regsPreserved sgPres_BadInit u6 _) (fun _ h => h) (fun _ h => h)
              have hu6bpc : u6b.pc = SG_PC_sg_bad_chk := by simp only [hu6b, SymState.toState_pc, sgSymBadInit.res, E.eval]; rfl
              have hu6b_7 : u6b.getReg .x7 = BitVec.ofNat 64 gd.pos.val := by
                simp only [hu6b, SymState.toState_getReg, sgSymBadInit.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
                  show (0x1240#64 : Word) = ADDR_DIG from rfl, hmem56, hmem25, hdig2.1,
                  show (27#64 : Word).toNat % 64 = 27 from rfl]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, hposDig,
                  Nat.mod_eq_of_lt (by omega : (ansWord dig 0).toNat / 2 ^ 27 < 2 ^ 64)]
              have hu6b_28 : u6b.getReg .x28 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * 0) := by
                simp only [hu6b, SymState.toState_getReg, sgSymBadInit.res, RegFile.get, E.eval, ADDR_BAD_LIST]; decide
              have hu6b_29 : u6b.getReg .x29 = ADDR_BAD_LIST + BitVec.ofNat 64 (16 * bl.length) := by
                simp only [hu6b, SymState.toState_getReg, sgSymBadInit.res, RegFile.get, E.eval, BinOp.eval, hu6_6,
                  show (4#64 : Word).toNat % 64 = 4 from rfl, show (0x1880#64 : Word) = ADDR_BAD_LIST from rfl]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                simp [ADDR_BAD_LIST]; unfold REJ_CAP at hbl; omega
              have hbad6b : BadListAt u6b bl := ⟨hEnv5.2.2.2.2.2.1, (hmem6b _).trans hEnv5.2.2.2.2.2.2.1,
                fun j hj => ⟨(hEnv5.2.2.2.2.2.2.2 j hj).1, (hEnv5.2.2.2.2.2.2.2 j hj).2.1,
                  (hmem6b _).trans (hEnv5.2.2.2.2.2.2.2 j hj).2.2.1, (hmem6b _).trans (hEnv5.2.2.2.2.2.2.2 j hj).2.2.2⟩⟩
              obtain ⟨u7, kChk, hkChkLe, hstChk, hu7pc, hregChk, hmemChk⟩ :=
                sgBadChk_spec bl gd.pos.val hposLt37 hbl 0 hposLen u6b hu6bpc hu6b_7 hu6b_28 hu6b_29 hbad6b
              have hdrop0 : bl.drop 0 = bl := rfl
              rw [hdrop0] at hkChkLe hu7pc
              have hskipEq : bl.any (fun e => gd.pos.val / 2 ^ htBitOffset e.1 == e.2) = badSkip bl gd.pos.val := rfl
              rw [hskipEq] at hkChkLe hu7pc
              refine ⟨u7, 12 + kChk, ?_, Steps.of_eq ((hstBP.trans hstBI).trans hstChk) (by omega) (by omega),
                hu7pc, hreg56b.trans hregChk (fun _ h => h) (fun _ h => h), fun a => (hmemChk a).trans (hmem6b a)⟩
              unfold REJ_CAP at hbl; split_ifs at hkChkLe ⊢ <;> omega
          obtain ⟨u7, kB, hkBLe, hstB, hu7pc, hreg57, hmem57⟩ := hBadDone
          have hreg07 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s u7 := fun r hr => by
            have hr05 : r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] : List Reg) := by cases r <;> first | exact False.elim (hr (by decide)) | decide
            have hrB : r ∉ sgBadClob := by cases r <;> first | exact False.elim (hr (by decide)) | decide
            rw [hreg57 r hrB, hreg05 r hr05]
          have hEnv7 : SgEnvAt u7 skSeed skPrf msg bl := sgEnvAt_of_frame (rs := []) hEnv5 (fun a _ => hmem57 a) (by intro _ h; cases h)
          by_cases hskip : badSkip bl gd.pos.val = true
          · simp only [hskip, ↓reduceIte] at hkBLe hu7pc ⊢
            obtain ⟨u8, hstNx, hu8pc, hu8_2, hu8_8, hu8_9, hu8_18, hu8_19, hmem78⟩ :=
              sg_hmsg_next_steps (rAt r0 trialI) trialI u7 hu7pc
                ((hreg07 .x2 (by decide)).trans h2) ((hreg07 .x8 (by decide)).trans h8)
                ((hreg07 .x9 (by decide)).trans h9) ((hreg07 .x18 (by decide)).trans h18)
                ((hreg07 .x19 (by decide)).trans h19)
            rw [← rAt_succ r0 trialI] at hu8_8 hu8_9
            have hRec := ih (trialI + 1) (by omega) bl u8 hu8pc hu8_2 hu8_8 hu8_9 hu8_18 hu8_19
              (sgEnvAt_of_frame (rs := []) hEnv7 (fun a _ => hmem78 a) (by intro _ h; cases h))
              ⟨(hmem78 _).trans ((hmem57 _).trans hHbuf5.1), (hmem78 _).trans ((hmem57 _).trans hHbuf5.2.1),
               (hmem78 _).trans ((hmem57 _).trans hHbuf5.2.2.1), (hmem78 _).trans ((hmem57 _).trans hHbuf5.2.2.2.1),
               (hmem78 _).trans ((hmem57 _).trans hHbuf5.2.2.2.2.1), (hmem78 _).trans ((hmem57 _).trans hHbuf5.2.2.2.2.2)⟩
            refine (SimRun.steps_then ((hstToU5.trans hstB).trans hstNx) hRec).conseq (by unfold SG_HMSG_STEP_BUDGET; omega) ?_
            rintro t out c2 ⟨cR, ⟨hcycR, hft, ht5, hout⟩, _, hc2eq⟩ _
            exact ⟨by subst hc2eq; simp only [ExecCost.add, hc1Cyc, SG_HMSG_CYC_BUDGET] at *; omega, hft, ht5, hout⟩
          · have hskipF : badSkip bl gd.pos.val = false := Bool.eq_false_iff.mpr hskip
            simp only [hskipF, Bool.false_eq_true, ↓reduceIte] at hkBLe hu7pc ⊢
            -- 4. `sgSymHmsgOk` (5) + `extract_ranks` (1 + 120 / 222) + `fts_sign_all` (`1 + FTS_SIGN_MAX_STEPS`)
            have hstOk := symRun_steps sgSymHmsgOk (by simpa [SG_PC_sg_hmsg_ok] using sg_sub 83 5 (by decide)) u7
              (by simpa [SG_PC_sg_hmsg_ok] using hu7pc) trivial
            set u8 := sgSymHmsgOk.res.st.toState u7 (sgSymHmsgOk.res.pc.eval u7) with hu8
            have hokEq : sgSymHmsgOk.res.steps = 5 ∧ sgSymHmsgOk.res.cycles = 5 := ⟨rfl, rfl⟩
            have hu8pc : u8.pc = 0x1160#64 := by simp only [hu8, SymState.toState_pc, sgSymHmsgOk.res, E.eval]
            have hmem78 : MemEqOutside [(0x1260, 0x1278)] u7 u8 := memEqOutside_of_const sgMemOut_HmsgOk u7 _
            have hu8_2 : u8.getReg .x2 = sp := (SymState.regsPreserved sgPres_HmsgOk u7 _ .x2 (by decide)).trans ((hreg07 .x2 (by decide)).trans h2)
            have hrst8 : RStateSaved u8 (rAt r0 trialI) trialI := by
              refine ⟨?_, ?_, ?_⟩
              · simp only [hu8, SymState.toState_getMem, sgSymHmsgOk.res, memEval, Addr.eval, E.eval, ADDR_RSTATE,
                  (hreg07 .x8 (by decide)).trans h8]
                repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
              · simp only [hu8, SymState.toState_getMem, sgSymHmsgOk.res, memEval, Addr.eval, E.eval, ADDR_RSTATE,
                  (hreg07 .x9 (by decide)).trans h9]
                repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
              · simp only [hu8, SymState.toState_getMem, sgSymHmsgOk.res, memEval, Addr.eval, E.eval, ADDR_RSTATE,
                  (hreg07 .x18 (by decide)).trans h18]
                repeat first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
            have hdig8 : DigAt u8 dig := digAt_of_frame ⟨(hmem57 _).trans ((hmem25 _).trans hdig2.1),
              (hmem57 _).trans ((hmem25 _).trans hdig2.2.1), (hmem57 _).trans ((hmem25 _).trans hdig2.2.2.1),
              (hmem57 _).trans ((hmem25 _).trans hdig2.2.2.2)⟩ hmem78 (by intro r hr; simp at hr; subst hr; right; decide)
            have hstJalER := sg_jal_at 88 0x7d0000ef#32 0x7d0#21 rfl rfl u8 (by simpa using hu8pc)
            set u9 := (u8.setReg .x1 (u8.pc + 4#64)).setPC (u8.pc + signExtend21 0x7d0#21) with hu9
            have hu9pc : u9.pc = SG_PC_extract_ranks := by rw [hu9, pc_setPC, hu8pc]; decide
            have hu9_1 : u9.getReg .x1 = 0x1164#64 := by rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu8pc]; rfl
            have hmem89 : ∀ a, u9.getMem a = u8.getMem a := fun a => by rw [hu9, MachineState.getMem_setPC, MachineState.getMem_setReg]
            obtain ⟨u10, hstER, hu10pc, hu10rk, hregER, hmemER⟩ :=
              extractRanks_spec Base.codeAt_extractRanks_sign u9 hu9pc dig gd
                ⟨(hmem89 _).trans hdig8.1, (hmem89 _).trans hdig8.2.1, (hmem89 _).trans hdig8.2.2.1, (hmem89 _).trans hdig8.2.2.2⟩ hdec
            have hu10pc' : u10.pc = 0x1164#64 := by rw [hu10pc, hu9_1]; decide
            have hstJalFts := sg_jal_at 89 0x199000ef#32 0x998#21 rfl rfl u10 (by simpa using hu10pc')
            set u11 := (u10.setReg .x1 (u10.pc + 4#64)).setPC (u10.pc + signExtend21 0x998#21) with hu11
            have hu11pc : u11.pc = SG_PC_fts_sign_all := by rw [hu11, pc_setPC, hu10pc']; decide
            have hu11_1 : u11.getReg .x1 = 0x1168#64 := by rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu10pc']; rfl
            have hu11_2 : u11.getReg .x2 = sp := by
              rw [hu11, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hregER .x2 (by decide), hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu8_2]
            have hmem7_11 : MemEqOutside [(0x1260, 0x1278), (0x1280, 0x1298)] u7 u11 := fun a ha => by
              rw [hu11, MachineState.getMem_setPC, MachineState.getMem_setReg,
                hmemER a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp)),
                hmem89 a, hmem78 a (fun r hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self)]
            have hmem8_11 : MemEqOutside [(0x1280, 0x1298)] u8 u11 := fun a ha => by
              rw [hu11, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemER a ha, hmem89 a]
            have hEnv11 : SgEnvAt u11 skSeed skPrf msg bl := sgEnvAt_of_frame hEnv7 hmem7_11 (by
              intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> simp [RODATA_LO])
            have hrst11 : RStateSaved u11 (rAt r0 trialI) trialI := rStateSaved_of_frame hrst8 hmem8_11 (by intro r hr; simp at hr; subst hr; right; decide)
            have hdig11 : DigAt u11 dig := digAt_of_frame hdig8 hmem8_11 (by intro r hr; simp at hr; subst hr; right; decide)
            have hpathDig : gd.path53.toNat = (ansWord dig 1).toNat % 2 ^ 53 := by
              unfold decodeHMsg decodeHMsgWords at hdec; dsimp only at hdec
              split_ifs at hdec; injection hdec with hgd; subst hgd
              simp only [ansWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, PATH_BITS]
            have hdigFts11 : DigFtsAt u11 gd.pos.val gd.path53.toNat := by
              rw [hposDig, hpathDig]
              exact DigFtsAt.of_words u11 (ansWord dig 0) (ansWord dig 1) hdig11.1 hdig11.2.1
            have hrk11 : FtsRanksAt u11 gd.midRanks gd.termRank :=
              ⟨fun r => by simp [MachineState.getByte, hu11, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hu10rk.1 r,
               by simp [MachineState.getByte, hu11, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hu10rk.2⟩
            have hspCond : 0x10000 + 256 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0 := by
              unfold sp RODATA_LO; decide
            have hFts := ftsSignAll_spec skSeed gd.pos.val gd.path53.toNat gd.midRanks gd.termRank sp hspCond
              u11 hu11pc hu11_2 hEnv11.2.2.2.2.1 hEnv11.1 hdigFts11 hrk11
            rw [ftsSignLocal_eq_ftsSignM skSeed gd] at hFts
            have hstToU11 : Steps signImage (writeHash u1 dig) (kCH + kB + 129) (kCH + kB + 231) u11 :=
              Steps.of_eq (((((hstToU5.trans hstB).trans hstOk).trans hstJalER).trans hstER).trans hstJalFts)
                (by omega) (by omega)
            -- Bind `ftsSignM` -> `li gp, 0` -> `sgHtLoop_spec` -> `Sum.inl` / `Sum.inr`
            have hRunFts := SimRun.steps_then hstToU11 hFts
            refine (hRunFts.bind
              (ideal₂ := fun ftsRes =>
                let (children, ftsS1, ftsCh, ftsAuth) := ftsRes
                do
                  let htRes ← signHtLoopE skSeed D_LAYERS gd.pos.val children [] [] [] []
                  match htRes with
                  | Sum.inl fl =>
                      let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                      if bl.length + 1 > REJ_CAP then pure none
                      else signTryLoopMemo skSeed r0 msg fuel' (trialI + 1) bl' (bl.length + 1)
                  | Sum.inr res => pure (some (rAt r0 trialI, ftsS1, ftsCh, ftsAuth, res)))
              (m₂ := sgHtLoopRemSteps 4 + 27500 + fuel' * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_MAX_STEPS)
              (P₂ := fun _ _ cF t out cRest =>
                c1.cycles + (cF.cycles + cRest.cycles) ≤
                  (fuel' + 1) * SG_HMSG_CYC_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_REJ_CYC + SG_ATTEMPT_OK_CYC ∧
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                match out with
                | none => t.getReg .x10 = 1#64
                | some res => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = packSignRes res)
              ?_).conseq (m' := fuel' * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length + 1) * SG_ATTEMPT_MAX_STEPS + 180) (by
                have hA : (REJ_CAP - bl.length + 1) * SG_ATTEMPT_MAX_STEPS =
                    (REJ_CAP - bl.length) * SG_ATTEMPT_MAX_STEPS + SG_ATTEMPT_MAX_STEPS := Nat.succ_mul _ _
                have hB : FTS_SIGN_MAX_STEPS + sgHtLoopRemSteps 4 + 27500 + (kCH + kB + 129) ≤ SG_ATTEMPT_MAX_STEPS + 180 := by
                  unfold SG_ATTEMPT_MAX_STEPS; omega
                rw [hA]; omega) (by
                rintro t out c2 ⟨_, _, cF, cRest, _, _, ⟨hcyc, hft, ht5, hout⟩, _, rfl⟩ _
                exact ⟨by simpa [ExecCost.add] using hcyc, hft, ht5, hout⟩)
            intro u12 ftsRes cF ⟨cF', ⟨hu12pc, hu12_4, hu12ch, hu12s1, hu12chLen, hu12chN, hu12aLen, hu12aN, hu12dom, hregFts, hmemFts, _, hcycF, _⟩, _, hcFeq⟩ _
            rcases ftsRes with ⟨children, ftsS1, ftsCh, ftsAuth⟩
            have hu12pc' : u12.pc = 0x1168#64 := by rw [hu12pc, hu11_1]; decide
            -- `sgSymLiGp0` (`[90..91)`)
            have hstGp := symRun_steps sgSymLiGp0 (by simpa using sg_sub 90 1 (by decide)) u12 hu12pc' trivial
            set u13 := sgSymLiGp0.res.st.toState u12 (sgSymLiGp0.res.pc.eval u12) with hu13
            have hmem12_13 : ∀ a, u13.getMem a = u12.getMem a := SymState.memEq_of_nil sgMemNil_LiGp0 u12 _
            have hgpEq : sgSymLiGp0.res.steps = 1 ∧ sgSymLiGp0.res.cycles = 1 := ⟨rfl, rfl⟩
            have hu13pc : u13.pc = SG_PC_sg_ht_loop := by simp only [hu13, SymState.toState_pc, sgSymLiGp0.res, E.eval]; rfl
            have hu13_2 : u13.getReg .x2 = sp := by
              simp only [hu13, SymState.toState_getReg, sgSymLiGp0.res, RegFile.get, E.eval]
              exact (hregFts .x2 (by decide)).trans hu11_2
            have hu13_3 : u13.getReg .x3 = BitVec.ofNat 64 0 := by
              simp only [hu13, SymState.toState_getReg, sgSymLiGp0.res, RegFile.get, E.eval]
            have hu13_4 : u13.getReg .x4 = BitVec.ofNat 64 gd.pos.val := by
              simp only [hu13, SymState.toState_getReg, sgSymLiGp0.res, RegFile.get, E.eval]; exact hu12_4
            have hmem11_13 : MemEqOutside (ftsSignMemRanges sp) u11 u13 := fun a ha => (hmem12_13 a).trans (hmemFts a ha)
            have hspN13 : sp.toNat = RODATA_LO := by unfold sp RODATA_LO; decide
            have hEnv13 : SgEnvAt u13 skSeed skPrf msg bl := sgEnvAt_of_frame hEnv11 hmem11_13 (by
              intro r hr; simp only [ftsSignMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                ((try simp only [hspN13, RODATA_LO]); omega))
            have hrst13 : RStateSaved u13 (rAt r0 trialI) trialI := rStateSaved_of_frame hrst11 hmem11_13 (by
              intro r hr; simp only [ftsSignMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                ((try simp only [hspN13, RODATA_LO]); omega))
            have hdig13 : DigAt u13 dig := digAt_of_frame hdig11 hmem11_13 (by
              intro r hr; simp only [ftsSignMemRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                ((try simp only [hspN13, RODATA_LO]); omega))
            have hch13 : ChildAt u13 children.1 children.2 :=
              ⟨⟨(hmem12_13 _).trans hu12ch.1.1, (hmem12_13 _).trans hu12ch.1.2.1, (hmem12_13 _).trans hu12ch.1.2.2⟩,
               ⟨(hmem12_13 _).trans hu12ch.2.1, (hmem12_13 _).trans hu12ch.2.2.1, (hmem12_13 _).trans hu12ch.2.2.2⟩⟩
            have hfts13 : FtsNarrOutAt u13 ftsS1 ftsCh ftsAuth :=
              ftsNarrOutAt_of_frame (rs := []) ⟨hu12s1, hu12chLen, hu12chN, hu12aLen, hu12aN, hu12dom⟩ (fun a _ => hmem12_13 a)
                (by intro _ _ _ _ _ h; cases h)
            have hpref0 : HtLayersPrefixAt u13 0 [] [] [] [] := ⟨rfl, rfl, rfl, rfl, fun _ hj => by omega⟩
            have hHt := sgHtLoop_spec skSeed skPrf msg bl (rAt r0 trialI) trialI dig ftsS1 ftsCh ftsAuth
              4 le_rfl gd.pos.val gd.pos.isLt children [] [] [] [] u13 hu13pc hu13_2 hu13_3 hu13_4
              hEnv13 hrst13 hdig13 (fun _ => hch13) hfts13 hpref0
            -- Bind `signHtLoopE` -> `Sum.inl fl` or `Sum.inr res`
            have hRunHt := SimRun.steps_then (Steps.of_eq hstGp hgpEq.1 hgpEq.2) hHt
            refine (hRunHt.bind
              (ideal₂ := fun htRes =>
                match htRes with
                | Sum.inl fl =>
                    let bl' := bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]
                    if bl.length + 1 > REJ_CAP then pure none
                    else signTryLoopMemo skSeed r0 msg fuel' (trialI + 1) bl' (bl.length + 1)
                | Sum.inr res => pure (some (rAt r0 trialI, ftsS1, ftsCh, ftsAuth, res)))
              (m₂ := 27400 + fuel' * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_MAX_STEPS)
              (P₂ := fun _ _ cH t out cTail =>
                c1.cycles + (cF.cycles + (cH.cycles + cTail.cycles)) ≤
                  (fuel' + 1) * SG_HMSG_CYC_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_REJ_CYC + SG_ATTEMPT_OK_CYC ∧
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                match out with
                | none => t.getReg .x10 = 1#64
                | some res => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = packSignRes res)
              ?_).conseq (m' := sgHtLoopRemSteps 4 + 27500 + fuel' * SG_HMSG_STEP_BUDGET + (REJ_CAP - bl.length) * SG_ATTEMPT_MAX_STEPS) (by omega) (by
                rintro t out cRest ⟨_, _, cH, cTail, _, _, ⟨hcyc, hft, ht5, hout⟩, _, rfl⟩ _
                exact ⟨by simpa [ExecCost.add] using hcyc, hft, ht5, hout⟩)
            intro u14 htRes cH ⟨cH', ⟨hEnv14, hrst14, hdig14, hfts14, hOut14⟩, _, hcHeq⟩ _
            cases htRes with
            | inl fl =>
              obtain ⟨_, hfl, hu14pc, hu14_2, hu14_3, hcycH⟩ := hOut14
              have hRej := sg_ht_rej_steps skSeed skPrf msg bl (rAt r0 trialI) trialI dig fl hfl
                u14 hu14pc hu14_2 hu14_3 hEnv14 hrst14 hdig14
              dsimp only at hRej
              rw [← hposDig] at hRej
              by_cases hover : bl.length + 1 > REJ_CAP
              · simp only [hover, ↓reduceIte] at hRej ⊢
                obtain ⟨t, hstF, hft, ht5, ht10⟩ := hRej
                refine (SimRun.of_steps_val none hstF).conseq (by omega) ?_
                rintro t' out cTail ⟨rfl, rfl, rfl⟩ _
                have hrejLeOk : sgHtLoopRemCycRej 4 ≤ sgHtLoopRemCycOk 4 := by
                  unfold sgHtLoopRemCycRej sgHtLoopRemCycOk sgCtrCycBudget sgSubCycles sgLeafMaxCycles htMaxCtr htRadix htL htHeight
                  decide
                refine ⟨?_, hft, ht5, ht10⟩
                subst hcFeq hcHeq
                simp only [ExecCost.add]
                rw [hc1Cyc]
                have hA : SG_ATTEMPT_OK_CYC = SG_FTS_CYC_BUDGET + sgHtLoopRemCycOk 4 + 500000 := rfl
                rw [hA]
                unfold SG_FTS_CYC_BUDGET SG_HMSG_CYC_BUDGET
                omega
              · simp only [hover, ↓reduceIte] at hRej ⊢
                obtain ⟨u15, stR, hstRLe, hstR, hu15pc, hu15_2, hu15_8, hu15_9, hu15_18, hu15_19, hEnv15, hHbuf15⟩ := hRej
                rw [← rAt_succ r0 trialI] at hu15_8 hu15_9
                have hRec := ih (trialI + 1) (by omega) (bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)])
                  u15 hu15pc hu15_2 hu15_8 hu15_9 hu15_18 hu15_19 hEnv15 hHbuf15
                have hlen1 : (bl ++ [(fl, gd.pos.val / 2 ^ htBitOffset fl)]).length = bl.length + 1 := by simp
                rw [hlen1] at hRec
                have hRemDec : (REJ_CAP - bl.length) = (REJ_CAP - (bl.length + 1)) + 1 := by omega
                refine (SimRun.steps_then hstR hRec).conseq (by rw [hRemDec]; omega) ?_
                rintro t out cTail ⟨cT', ⟨hcycT, hft, ht5, hout⟩, _, hcTeq⟩ _
                refine ⟨?_, hft, ht5, hout⟩
                subst hcFeq hcHeq hcTeq
                simp only [ExecCost.add]
                rw [hc1Cyc, hRemDec]
                have hSplit : ((REJ_CAP - (bl.length + 1)) + 1) * SG_ATTEMPT_REJ_CYC =
                    (REJ_CAP - (bl.length + 1)) * SG_ATTEMPT_REJ_CYC + (SG_FTS_CYC_BUDGET + sgHtLoopRemCycRej 4 + 500000) := by
                  rw [Nat.add_mul, Nat.one_mul]; rfl
                rw [hSplit]
                unfold SG_HMSG_CYC_BUDGET at hcycT ⊢
                unfold SG_FTS_CYC_BUDGET
                omega
            | inr tup =>
              rcases tup with ⟨s1s', oths', auths', ctrs'⟩
              obtain ⟨hu14pc, hu14_2, hpref14, hcycH⟩ := hOut14
              -- 5. `sgSymFinPre` (6) + `jal write_narr(177)` (1+8) + `jal pack_sig` (1+27299 / 32996) + `sgSymOk` (2)
              have hstFP := symRun_steps sgSymFinPre (by simpa using sg_sub 172 6 (by decide)) u14 hu14pc trivial
              set u15 := sgSymFinPre.res.st.toState u14 (sgSymFinPre.res.pc.eval u14) with hu15
              have hfpEq : sgSymFinPre.res.steps = 6 ∧ sgSymFinPre.res.cycles = 6 := ⟨rfl, rfl⟩
              have hmem14_15 : ∀ a, u15.getMem a = u14.getMem a := SymState.memEq_of_nil sgMemNil_FinPre u14 _
              have hu15pc : u15.pc = 0x12c8#64 := by simp only [hu15, SymState.toState_pc, sgSymFinPre.res, E.eval]
              have hstJalWN := sg_jal_at 178 0x21c000ef#32 0x21c#21 rfl rfl u15 (by simpa using hu15pc)
              set u16 := (u15.setReg .x1 (u15.pc + 4#64)).setPC (u15.pc + signExtend21 0x21c#21) with hu16
              have hu16pc : u16.pc = SG_PC_write_narr := by rw [hu16, pc_setPC, hu15pc]; decide
              have hu16_1 : u16.getReg .x1 = 0x12cc#64 := by rw [hu16, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu15pc]; rfl
              have hu16_reg : ∀ reg : Reg, reg ≠ .x1 → u16.getReg reg = u15.getReg reg := fun reg hr => by
                rw [hu16, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
              have hmem14_16 : ∀ a, u16.getMem a = u14.getMem a := fun a => by
                rw [hu16, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem14_15]
              have hu16_10 : u16.getReg .x10 = BitVec.ofNat 64 TOTAL_NODES := by
                rw [hu16_reg .x10 (by decide)]; simp only [hu15, SymState.toState_getReg, sgSymFinPre.res, RegFile.get, E.eval, TOTAL_NODES]
              obtain ⟨u17, hstWN, hu17pc, hu17n0, hu17n8, hu17n16, _, hregWN, hmemWN⟩ :=
                writeNarr_spec Base.codeAt_writeNarr_sign u16 hu16pc TOTAL_NODES (by unfold TOTAL_NODES; decide) hu16_10
              have hu17pc' : u17.pc = 0x12cc#64 := by rw [hu17pc, hu16_1]; decide
              have hstJalPS := sg_jal_at 179 0x300000ef#32 0x300#21 rfl rfl u17 (by simpa using hu17pc')
              set u18 := (u17.setReg .x1 (u17.pc + 4#64)).setPC (u17.pc + signExtend21 0x300#21) with hu18
              have hu18pc : u18.pc = SG_PC_pack_sig := by rw [hu18, pc_setPC, hu17pc']; decide
              have hu18_1 : u18.getReg .x1 = 0x12d0#64 := by rw [hu18, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu17pc']; rfl
              have hmem14_18 : MemEqOutside [(0x2000 + 32 * TOTAL_NODES, 0x2000 + 32 * TOTAL_NODES + 32)] u14 u18 := fun a ha => by
                rw [hu18, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWN a ha, hmem14_16 a]
              have hu18_2 : u18.getReg .x2 = sp := by
                rw [hu18, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                  hregWN .x2 (by decide), hu16_reg .x2 (by decide)]
                simp only [hu15, SymState.toState_getReg, sgSymFinPre.res, RegFile.get, E.eval, hu14_2]; rfl
              have hro18 : RoDataAt u18 := RoDataAt.of_memEqOutside hEnv14.2.2.2.2.1 hmem14_18 (by
                intro r hr; simp at hr; subst hr; simp [TOTAL_NODES, RODATA_LO])
              have hsig18 : readBuffer u18 LAYOUT_SIG S_BYTES = 0 := by
                rw [readBuffer_eq_of_memEq u14 u18 LAYOUT_SIG S_BYTES (fun a ha1 ha2 =>
                  hmem14_18 a (by intro r hr; simp at hr; subst hr; left; unfold LAYOUT_SIG at ha1; unfold LAYOUT_SIG S_BYTES at ha2; unfold TOTAL_NODES; omega))]
                exact hEnv14.2.2.2.1
              have hrn18 : NarrAt u18 TOTAL_NODES ((rAt r0 trialI).zeroExtend 129) := by
                have hrn := r97_zeroExtend_node (rAt r0 trialI)
                have hm17_18 : ∀ a, u18.getMem a = u17.getMem a := fun a => by rw [hu18, MachineState.getMem_setPC, MachineState.getMem_setReg]
                refine ⟨?_, ?_, ?_⟩
                · rw [hm17_18, hu17n0, hu16_reg .x14 (by decide)]
                  simp only [hu15, SymState.toState_getReg, sgSymFinPre.res, RegFile.get, E.eval, Addr.eval,
                    show (0x1260#64 : Word) = ADDR_RSTATE from rfl, hrst14.1, hrn.1]
                · rw [hm17_18, hu17n8, hu16_reg .x15 (by decide)]
                  simp only [hu15, SymState.toState_getReg, sgSymFinPre.res, RegFile.get, E.eval, Addr.eval,
                    show (0x1268#64 : Word) = ADDR_RSTATE + 8#64 from rfl, hrst14.2.1, hrn.2.1]
                · rw [hm17_18, hu17n16, hu16_reg .x16 (by decide)]
                  simp only [hu15, SymState.toState_getReg, sgSymFinPre.res, RegFile.get, E.eval, hrn.2.2]
              have hfts18 : FtsNarrOutAt u18 ftsS1 ftsCh ftsAuth := ftsNarrOutAt_of_frame hfts14 hmem14_18 (by
                intro idx hidx off hoff r hr; simp at hr; subst hr; left
                have hlt177 : idx < TOTAL_NODES := by unfold TOTAL_NODES; rcases hidx with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold TOTAL_NODES at hlt177 ⊢; omega)
              have hpref18 : HtLayersPrefixAt u18 4 s1s' oths' auths' ctrs'.reverse := htLayersPrefixAt_of_frame hpref14 hmem14_18
                (fun j hj hjl r hr => by
                  simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_CTRS, TOTAL_NODES]; omega)
                (fun j hj hjl idx hidx off hoff r hr => by
                  simp at hr; subst hr; left
                  have hlt177 : idx < TOTAL_NODES := by
                    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
                    rcases this with rfl | rfl | rfl | rfl <;>
                      (rcases hidx with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
                       · unfold TOTAL_NODES; omega
                       · simp only [NARR_HT_OTH_BASE, htL] at ha hb; unfold TOTAL_NODES; omega
                       · simp only [NARR_HT_AUTH_BASE, htHeight] at ha hb; unfold TOTAL_NODES; omega)
                  rw [BitVec.toNat_add, narrAddr, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; unfold TOTAL_NODES at hlt177 ⊢; omega)
              set p := mkParsedSig (rAt r0 trialI) ftsS1 ftsCh ftsAuth s1s' oths' auths' ctrs'
              obtain ⟨hEncP, hCtrs18, hNarr18⟩ := sg_mkParsedSig_encodable u18 (rAt r0 trialI) ftsS1 ftsCh ftsAuth s1s' oths' auths' ctrs' hfts18 hpref18 hrn18
              obtain ⟨u19, kPS, cycPS, hkPSLe, hcycPSLe, _, hstPS, hu19pc, _, _, _, hu19sig⟩ :=
                packSig_sign_spec u18 hu18pc (by rw [hu18_2]; unfold sp RODATA_LO; decide)
                  (by rw [hu18_2]; unfold sp RODATA_LO; decide) (by rw [hu18_2]; unfold sp RODATA_LO; decide)
                  hro18 p hEncP hCtrs18 hNarr18 hsig18
              have hu19pc' : u19.pc = 0x12d0#64 := by rw [hu19pc, hu18_1]; decide
              have hstOkEnd := symRun_steps sgSymOk (by simpa using sg_sub 180 2 (by decide)) u19 hu19pc' trivial
              set t := sgSymOk.res.st.toState u19 (sgSymOk.res.pc.eval u19) with ht
              have hokEndEq : sgSymOk.res.steps = 2 ∧ sgSymOk.res.cycles = 2 := ⟨rfl, rfl⟩
              have htpc : t.pc = 0x12d8#64 := by simp only [ht, SymState.toState_pc, sgSymOk.res, E.eval]
              have hmem19t : ∀ a, t.getMem a = u19.getMem a := SymState.memEq_of_nil sgMemNil_Ok u19 _
              have hstAll : Steps signImage u14 (18 + kPS) (18 + cycPS) t :=
                Steps.of_eq (((((hstFP.trans hstJalWN).trans hstWN).trans hstJalPS).trans hstPS).trans hstOkEnd) (by omega) (by omega)
              refine (SimRun.of_steps_val (some (rAt r0 trialI, ftsS1, ftsCh, ftsAuth, (s1s', oths', auths', ctrs'))) hstAll).conseq (by omega) ?_
              rintro t' out cTail ⟨rfl, rfl, rfl⟩ _
              refine ⟨?_, sg_fetch_ecall 182 rfl t (by simpa using htpc),
                by simp only [ht, SymState.toState_getReg, sgSymOk.res, RegFile.get, E.eval],
                by simp only [ht, SymState.toState_getReg, sgSymOk.res, RegFile.get, E.eval], ?_⟩
              · subst hcFeq hcHeq
                simp only [ExecCost.add]
                rw [hc1Cyc]
                have hA : SG_ATTEMPT_OK_CYC = SG_FTS_CYC_BUDGET + sgHtLoopRemCycOk 4 + 500000 := rfl
                rw [hA]
                unfold SG_FTS_CYC_BUDGET SG_HMSG_CYC_BUDGET
                omega
              · rw [readBuffer_eq_of_memEq u19 t LAYOUT_SIG S_BYTES (fun a _ _ => hmem19t a), hu19sig]; rfl)
    refine hBind.conseq (by unfold SG_HMSG_STEP_BUDGET; omega) ?_
    rintro t out c ⟨_, _, c1, c2, _, _, ⟨hcyc, hft, ht5, hout⟩, _, rfl⟩ _
    exact ⟨by simpa [ExecCost.add] using hcyc, hft, ht5, hout⟩

/-! ============================================================================
    SECTION 9: Initial State, `sgStart_spec`, `sign_execSim`, & `sign_cycles_lt`
    ============================================================================ -/

private theorem getMem_eq_of_bytes_sg (s : MachineState) (a : Word) (w : Word)
    (hal : a.toNat % 8 = 0) (hbd : a.toNat + 8 < 2 ^ 64)
    (hb : ∀ k < 8, s.getByte (a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8) :
    s.getMem a = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 8 < 8 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  have h1 := getByte_aligned_eq s a hal 0 (i / 8) hk (by omega)
  have haEq : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haEq, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h1
  have h2 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h1.symm.trans (hb (i / 8) hk))
  rw [extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at h2
  simp only [hm, decide_true, Bool.true_and, show i / 8 * 8 + i % 8 = i by omega,
    show 8 * (i / 8) + i % 8 = i by omega] at h2
  exact h2


private theorem initialState_sign_env (sk : SecretKey) (msg : Message) :
    let s0 := initialState submission .sign (sk, msg)
    s0.pc = SG_PC_start ∧
    s0.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
    SkSeedAt s0 (skSeedOf sk) ∧
    SkPrfAt s0 (skPrfOf sk) ∧
    SgMsgAt s0 msg ∧
    SigZeroAt s0 ∧
    RoDataAt s0 := by
  set s0 := initialState submission .sign (sk, msg) with hs0
  have hskLen : (bytes sk).length = 32 := by simp [bytes]
  have hmsgLen : (bytes msg).length = 32 := by simp [bytes]
  have hdataBase : BitVec.ofNat 64 (Riscv.dataBase (submission.image .sign)) = RODATA_BASE := by
    simp [submission, Riscv.dataBase, signImage, roData_length, RODATA_BASE, RODATA_LO, MEMORY_BYTES]
  have hro : RoDataAt s0 := by
    rw [hs0]; unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil, hdataBase]
    exact ((RoDataAt.of_writeBytesAsWords Riscv.initialMachine).writeBytesAsWords_below _ _
      (by rw [hskLen]; unfold submission Images.cubicLayout RODATA_LO; decide)).writeBytesAsWords_below _ _
      (by rw [hmsgLen]; unfold submission Images.cubicLayout RODATA_LO; decide) |>.setReg _ _
  have hskByte : ∀ j < 32, s0.getByte (ADDR_SK_SEED + BitVec.ofNat 64 j) = sk.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs0]; unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil, MachineState.getByte, MachineState.getMem_setReg]
    have hdisjMsg : (alignToDword (ADDR_SK_SEED + BitVec.ofNat 64 j)).toNat < 0x30 := by
      rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_SK_SEED]; omega
    rw [getMem_writeBytesAsWords_ne _ _ (bytes msg) _ (fun k hk heq => by
      have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      simp only [submission, Images.cubicLayout, BitVec.toNat_ofNat] at this; rw [hmsgLen] at hk; omega)]
    change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords ADDR_SK_SEED (bytes sk)).getByte
        (ADDR_SK_SEED + BitVec.ofNat 64 j) = _
    rw [getByte_writeBytesAsWords_eq _ ADDR_SK_SEED (bytes sk) (by decide) (by rw [hskLen]; simp [ADDR_SK_SEED, MEMORY_BYTES]) j (by omega)]
    simp only [bytes, List.getElem_map, List.getElem_range]
  have hmsgByte : ∀ j < 32, s0.getByte (ADDR_MSG + BitVec.ofNat 64 j) = msg.extractLsb' (8 * j) 8 := by
    intro j hj
    rw [hs0]; unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil, MachineState.getByte, MachineState.getMem_setReg]
    change (((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).writeBytesAsWords ADDR_MSG (bytes msg)).getByte
        (ADDR_MSG + BitVec.ofNat 64 j) = _
    rw [getByte_writeBytesAsWords_eq _ ADDR_MSG (bytes msg) (by decide) (by rw [hmsgLen]; simp [ADDR_MSG, MEMORY_BYTES]) j (by omega)]
    simp only [bytes, List.getElem_map, List.getElem_range]
  have hsigZero : SigZeroAt s0 := by
    unfold SigZeroAt
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [readBuffer_getLsbD s0 LAYOUT_SIG S_BYTES i hi, show (0 : BitVec (8 * S_BYTES)) = 0#(8 * S_BYTES) from rfl, BitVec.getLsbD_zero]
    have hmem0 : s0.getMem (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + i / 8))) = 0#64 := by
      have haLo : 0x50 ≤ (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + i / 8))).toNat := by
        rw [alignToDword_toNat, BitVec.toNat_ofNat]; unfold LAYOUT_SIG S_BYTES at *; omega
      have haHi : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + i / 8))).toNat < 0x0b78 := by
        rw [alignToDword_toNat, BitVec.toNat_ofNat]; unfold LAYOUT_SIG S_BYTES at *; omega
      rw [hs0]; unfold initialState inputBuffers
      simp only [List.foldl_cons, List.foldl_nil, MachineState.getMem_setReg, hdataBase]
      rw [getMem_writeBytesAsWords_ne _ _ (bytes msg) _ (fun k hk heq => by
        have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        simp only [submission, Images.cubicLayout, BitVec.toNat_ofNat] at this; rw [hmsgLen] at hk; omega)]
      rw [getMem_writeBytesAsWords_ne _ _ (bytes sk) _ (fun k hk heq => by
        have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        simp only [submission, Images.cubicLayout, BitVec.toNat_ofNat] at this; rw [hskLen] at hk; omega)]
      rw [getMem_writeBytesAsWords_ne _ RODATA_BASE _ _ (fun k hk heq => by
        have := congrArg BitVec.toNat heq; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        have hlen := roData_length; simp [RODATA_BASE, RODATA_LO, submission, signImage] at this hk; omega)]
      rfl
    simp [MachineState.getByte, hmem0, extractByte]
  have hpc0 : s0.pc = SG_PC_start := by
    rw [hs0]; unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil]
    change (((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).writeBytesAsWords _ _).pc = SG_PC_start
    simp only [KeygenProof.pc_writeBytesAsWords]; rfl
  refine ⟨hpc0, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, hsigZero, hro⟩
  · rw [hs0]; unfold initialState; rw [MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ Reg.x0), hdataBase]; rfl
  · apply getMem_eq_of_bytes_sg s0 ADDR_SK_SEED _ (by decide) (by decide); intro k hk
    rw [hskByte k (by omega)]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [bv128Word, skSeedOf, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega, show 8 * k + i < 128 by omega]
  · apply getMem_eq_of_bytes_sg s0 (ADDR_SK_SEED + 8#64) _ (by decide) (by decide); intro k hk
    rw [show (ADDR_SK_SEED + 8#64) + BitVec.ofNat 64 k = ADDR_SK_SEED + BitVec.ofNat 64 (8 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_SK_SEED, BitVec.toNat_add]; omega, hskByte (8 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [bv128Word, skSeedOf, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega,
      show 64 + (8 * k + i) < 128 by omega, show 64 + (8 * k + i) = 8 * (8 + k) + i by omega]
  · apply getMem_eq_of_bytes_sg s0 ADDR_SK_PRF _ (by decide) (by decide); intro k hk
    rw [show ADDR_SK_PRF + BitVec.ofNat 64 k = ADDR_SK_SEED + BitVec.ofNat 64 (16 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_SK_PRF, ADDR_SK_SEED, BitVec.toNat_add]; omega, hskByte (16 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [bv128Word, skPrfOf, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega,
      show 8 * k + i < 128 by omega, show 128 + (8 * k + i) = 8 * (16 + k) + i by omega]
  · apply getMem_eq_of_bytes_sg s0 (ADDR_SK_PRF + 8#64) _ (by decide) (by decide); intro k hk
    rw [show (ADDR_SK_PRF + 8#64) + BitVec.ofNat 64 k = ADDR_SK_SEED + BitVec.ofNat 64 (24 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_SK_PRF, ADDR_SK_SEED, BitVec.toNat_add]; omega, hskByte (24 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [bv128Word, skPrfOf, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega,
      show 64 + (8 * k + i) < 128 by omega, show 128 + (64 + (8 * k + i)) = 8 * (24 + k) + i by omega]
  · apply getMem_eq_of_bytes_sg s0 ADDR_MSG _ (by decide) (by decide); intro k hk
    rw [hmsgByte k (by omega)]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [msgWord, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega]
  · apply getMem_eq_of_bytes_sg s0 (ADDR_MSG + 8#64) _ (by decide) (by decide); intro k hk
    rw [show (ADDR_MSG + 8#64) + BitVec.ofNat 64 k = ADDR_MSG + BitVec.ofNat 64 (8 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_MSG, BitVec.toNat_add]; omega, hmsgByte (8 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [msgWord, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega, show 64 + (8 * k + i) = 8 * (8 + k) + i by omega]
  · apply getMem_eq_of_bytes_sg s0 (ADDR_MSG + 16#64) _ (by decide) (by decide); intro k hk
    rw [show (ADDR_MSG + 16#64) + BitVec.ofNat 64 k = ADDR_MSG + BitVec.ofNat 64 (16 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_MSG, BitVec.toNat_add]; omega, hmsgByte (16 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [msgWord, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega, show 128 + (8 * k + i) = 8 * (16 + k) + i by omega]
  · apply getMem_eq_of_bytes_sg s0 (ADDR_MSG + 24#64) _ (by decide) (by decide); intro k hk
    rw [show (ADDR_MSG + 24#64) + BitVec.ofNat 64 k = ADDR_MSG + BitVec.ofNat 64 (24 + k) from by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_MSG, BitVec.toNat_add]; omega, hmsgByte (24 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [msgWord, BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega, show 192 + (8 * k + i) = 8 * (24 + k) + i by omega]

private theorem sg_prf_pre_steps (sk : SecretKey) (msg : Message) (s0 : MachineState)
    (hpc0 : s0.pc = SG_PC_start)
    (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hprf0 : SkPrfAt s0 (skPrfOf sk))
    (hmsg0 : SgMsgAt s0 msg) :
    ∃ u1 : MachineState,
      Steps signImage s0 21 21 u1 ∧
      u1.pc = 0x1054#64 ∧
      u1.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      u1.getReg .x5 = 0#64 ∧
      u1.getReg .x10 = ADDR_HBUF ∧
      u1.getReg .x11 = 64#64 ∧
      u1.getReg .x12 = ADDR_HOUT ∧
      MemEqOutside [(0x1000, 0x1040)] s0 u1 ∧
      hashArgumentsValid u1 = true ∧
      hashInput u1 = wirePrfMsg (skPrfOf sk) msg := by
  have hstPre := symRun_steps sgSymPrfPre (by simpa [SG_PC_start, sgBlkPrfPre] using sg_sub 0 21 (by decide)) s0
    (by simpa [SG_PC_start] using hpc0) trivial
  set u1 := sgSymPrfPre.res.st.toState s0 (sgSymPrfPre.res.pc.eval s0) with hu1
  have hpreEq : sgSymPrfPre.res.steps = 21 ∧ sgSymPrfPre.res.cycles = 21 := ⟨rfl, rfl⟩
  have hu1pc : u1.pc = 0x1054#64 := by simp only [hu1, SymState.toState_pc, sgSymPrfPre.res, E.eval]
  have hu1_2  : u1.getReg .x2  = BitVec.ofNat 64 RODATA_LO := by simp only [hu1, SymState.toState_getReg, sgSymPrfPre.res, RegFile.get, E.eval, hsp0]
  have hu1_5  : u1.getReg .x5  = 0#64      := by simp only [hu1, SymState.toState_getReg, sgSymPrfPre.res, RegFile.get, E.eval]
  have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by simp only [hu1, SymState.toState_getReg, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu1_11 : u1.getReg .x11 = 64#64     := by simp only [hu1, SymState.toState_getReg, sgSymPrfPre.res, RegFile.get, E.eval]
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by simp only [hu1, SymState.toState_getReg, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem01 : MemEqOutside [(0x1000, 0x1040)] s0 u1 := memEqOutside_of_const sgMemOut_PrfPre s0 _
  have hhv : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hqEq : hashInput u1 = wirePrfMsg (skPrfOf sk) msg := by
    rw [hashInput_eq_mkQuery u1 ADDR_HBUF 1 (by decide) hu1_10 hu1_11 (by decide) (by decide)]
    unfold wirePrfMsg; apply mkQuery_congr; intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 0) : Word) = 0x1000#64 from rfl]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 1) : Word) = 0x1008#64 from rfl,
        show (0x20#64 : Word) = ADDR_SK_PRF from rfl, hprf0.1]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 2) : Word) = 0x1010#64 from rfl,
        show (0x28#64 : Word) = ADDR_SK_PRF + 8#64 from rfl, hprf0.2]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 3) : Word) = 0x1018#64 from rfl,
        show (0x30#64 : Word) = ADDR_MSG from rfl, hmsg0.1]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 4) : Word) = 0x1020#64 from rfl,
        show (0x38#64 : Word) = ADDR_MSG + 8#64 from rfl, hmsg0.2.1]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 5) : Word) = 0x1028#64 from rfl,
        show (0x40#64 : Word) = ADDR_MSG + 16#64 from rfl, hmsg0.2.2.1]
      rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 6) : Word) = 0x1030#64 from rfl,
        show (0x48#64 : Word) = ADDR_MSG + 24#64 from rfl, hmsg0.2.2.2]
      rw [if_neg (by decide), if_pos trivial]
    · simp only [hu1, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF,
        show (0x1000#64 + BitVec.ofNat 64 (8 * 7) : Word) = 0x1038#64 from rfl]
      rw [if_pos trivial]; rfl
  exact ⟨u1, Steps.of_eq hstPre hpreEq.1 hpreEq.2, hu1pc, hu1_2, hu1_5, hu1_10, hu1_11, hu1_12, hmem01, hhv, hqEq⟩

private theorem sg_prf_post_steps (sk : SecretKey) (msg : Message) (prfAns : BitVec 256)
    (s0 u2 : MachineState)
    (hsk0 : SkSeedAt s0 (skSeedOf sk))
    (hprf0 : SkPrfAt s0 (skPrfOf sk))
    (hmsg0 : SgMsgAt s0 msg)
    (hsig0 : SigZeroAt s0)
    (hro0 : RoDataAt s0)
    (hu2pc : u2.pc = 0x1058#64)
    (hu2_2 : u2.getReg .x2 = BitVec.ofNat 64 RODATA_LO)
    (hmem02 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s0 u2)
    (hhout2 : ∀ k (hk : k < 4), u2.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * k)) = ansWord prfAns ⟨k, hk⟩) :
    ∃ u4 : MachineState,
      Steps signImage u2 23 23 u4 ∧
      u4.pc = SG_PC_sg_hmsg_loop ∧
      u4.getReg .x2 = BitVec.ofNat 64 RODATA_LO ∧
      u4.getReg .x8 = BitVec.ofNat 64 ((rAt (rOfAns prfAns) 0).toNat % 2 ^ 64) ∧
      u4.getReg .x9 = BitVec.ofNat 64 ((rAt (rOfAns prfAns) 0).toNat / 2 ^ 64) ∧
      u4.getReg .x18 = BitVec.ofNat 64 0 ∧
      u4.getReg .x19 = BitVec.ofNat 64 M_FTS ∧
      SgEnvAt u4 (skSeedOf sk) (skPrfOf sk) msg [] ∧
      HbufHMsgReady u4 msg := by
  have hstPost := symRun_steps sgSymPrfPost (by simpa using sg_sub 22 10 (by decide)) u2 hu2pc trivial
  set u3 := sgSymPrfPost.res.st.toState u2 (sgSymPrfPost.res.pc.eval u2) with hu3
  have hpostEq : sgSymPrfPost.res.steps = 10 ∧ sgSymPrfPost.res.cycles = 10 := ⟨rfl, rfl⟩
  have hu3pc : u3.pc = SG_PC_sg_hmsg_setup := by simp only [hu3, SymState.toState_pc, sgSymPrfPost.res, E.eval]; rfl
  have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 RODATA_LO := by
    simp only [hu3, SymState.toState_getReg, sgSymPrfPost.res, RegFile.get, E.eval, hu2_2]
  have hr0w := rOfAns_words prfAns
  have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 ((rOfAns prfAns).toNat % 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, sgSymPrfPost.res, RegFile.get, E.eval,
      show (0x1200#64 : Word) = ADDR_HOUT from rfl, by simpa [BitVec.add_zero] using hhout2 0 (by decide)]
    exact hr0w.1.symm
  have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 ((rOfAns prfAns).toNat / 2 ^ 64) := by
    simp only [hu3, SymState.toState_getReg, sgSymPrfPost.res, RegFile.get, E.eval, BinOp.eval,
      show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl, by simpa using hhout2 1 (by decide),
      show (31#64 : Word).toNat % 64 = 31 from rfl]
    exact hr0w.2.symm
  have hu3_18 : u3.getReg .x18 = BitVec.ofNat 64 0 := by
    simp only [hu3, SymState.toState_getReg, sgSymPrfPost.res, RegFile.get, E.eval]
  have hmem23 : MemEqOutside [(0x1278, 0x1280)] u2 u3 := memEqOutside_of_const sgMemOut_PrfPost _ _
  have hmem03 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1278, 0x1280)] s0 u3 := fun a ha =>
    (hmem23 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))).trans
      (hmem02 a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact ha _ (by simp); exact ha _ (by simp)))
  have hEnv3 : SgEnvAt u3 (skSeedOf sk) (skPrfOf sk) msg [] := by
    have hkeepLo : ∀ a : Word, a.toNat < 0x0b78 → u3.getMem a = s0.getMem a := fun a ha =>
      hmem03 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
    refine ⟨⟨(hkeepLo _ (by decide)).trans hsk0.1, (hkeepLo _ (by decide)).trans hsk0.2⟩,
      ⟨(hkeepLo _ (by decide)).trans hprf0.1, (hkeepLo _ (by decide)).trans hprf0.2⟩,
      ⟨(hkeepLo _ (by decide)).trans hmsg0.1, (hkeepLo _ (by decide)).trans hmsg0.2.1,
       (hkeepLo _ (by decide)).trans hmsg0.2.2.1, (hkeepLo _ (by decide)).trans hmsg0.2.2.2⟩,
      by unfold SigZeroAt; rw [readBuffer_eq_of_memEq s0 u3 LAYOUT_SIG S_BYTES (fun a ha1 ha2 => hkeepLo a (by unfold LAYOUT_SIG at ha1; unfold LAYOUT_SIG S_BYTES at ha2; omega))]; exact hsig0,
      RoDataAt.of_memEqOutside hro0 hmem03 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [RODATA_LO]),
      ⟨by simp,
       by simp only [hu3, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval, ADDR_RSTATE,
            show (0x1260#64 + 24#64 : Word) = 0x1278#64 from rfl]
          rw [if_pos trivial]; rfl,
       fun k hk => by simp at hk⟩⟩
  obtain ⟨u4, hstSup, hu4pc, hu4_2, hu4_8, hu4_9, hu4_18, hu4_19, hEnv4, hHbuf4⟩ :=
    sg_hmsg_setup_steps (skSeedOf sk) (skPrfOf sk) msg [] (rOfAns prfAns) 0 u3 hu3pc hu3_2 hu3_8 hu3_9 hu3_18 hEnv3
  have hrAt0 : rAt (rOfAns prfAns) 0 = rOfAns prfAns := by unfold rAt; simp
  rw [← hrAt0] at hu4_8 hu4_9
  exact ⟨u4, Steps.of_eq (hstPost.trans hstSup) (by omega) (by omega),
    hu4pc, hu4_2, hu4_8, hu4_9, hu4_18, hu4_19, hEnv4, hHbuf4⟩

theorem sgStart_spec (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (signIdeal (sk, msg)) SG_MAX_STEPS
      (fun t out c =>
        c.cycles ≤ SG_MAX_CYCLES - 1 ∧
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        match out with
        | none => t.getReg .x10 = 1#64
        | some sig => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = sig) := by
  have hinit := initialState_sign_env sk msg
  generalize initialState submission .sign (sk, msg) = s0 at hinit ⊢
  obtain ⟨hpc0, hsp0, hsk0, hprf0, hmsg0, hsig0, hro0⟩ := hinit
  obtain ⟨u1, hstPre, hu1pc, hu1_2, hu1_5, hu1_10, hu1_11, hu1_12, hmem01, hhv, hqEq⟩ :=
    sg_prf_pre_steps sk msg s0 hpc0 hsp0 hprf0 hmsg0
  have hHash := SimRun.steps_then hstPre
    (SimRun.of_hash (sg_fetch_ecall 21 rfl u1 (by simpa using hu1pc)) hu1_5 hhv hqEq)
  unfold signIdeal
  dsimp only
  have hBind := hHash.bind
    (ideal₂ := fun prfAns => do
      let found ← signTryLoopMemo (skSeedOf sk) (rOfAns prfAns) msg M_FTS 0 [] 0
      pure (found.map packSignRes))
    (m₂ := M_FTS * SG_HMSG_STEP_BUDGET + (REJ_CAP + 1) * SG_ATTEMPT_MAX_STEPS + 40)
    (P₂ := fun _ _ c1 t out c2 =>
      c1.cycles + c2.cycles ≤ SG_MAX_CYCLES - 1 ∧
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      match out with
      | none => t.getReg .x10 = 1#64
      | some sig => t.getReg .x10 = 0#64 ∧ readBuffer t LAYOUT_SIG S_BYTES = sig)
    (by
      intro u2 prfAns c1 ⟨c', ⟨hu2Eq, hc'Eq⟩, _, hc1Eq⟩ _
      subst hu2Eq hc'Eq
      have hblkP : (wirePrfMsg (skPrfOf sk) msg).blocks = 1 := wirePrfMsg_blocks ..
      have hc1Cyc : c1.cycles = 151 := by subst hc1Eq; simp [ExecCost.add, hblkP, ORACLE_QUERY_RISCV_CYCLES]
      have hu2pc : (writeHash u1 prfAns).pc = 0x1058#64 := by rw [writeHash_pc, hu1pc]; rfl
      have hu2_2 : (writeHash u1 prfAns).getReg .x2 = BitVec.ofNat 64 RODATA_LO := by rw [writeHash_getReg, hu1_2]
      have hmem12 : MemEqOutside [(0x1200, 0x1220)] u1 (writeHash u1 prfAns) :=
        writeHash_memEqOutside u1 prfAns ADDR_HOUT hu1_12 (by decide)
      have hmem02 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s0 (writeHash u1 prfAns) := fun a ha =>
        (hmem12 a (fun r hr => by simp at hr; subst hr; exact ha _ (by simp))).trans
          (hmem01 a (fun r hr => by simp at hr; subst hr; exact ha _ List.mem_cons_self))
      have hhout2 := writeHash_getMem_words u1 prfAns ADDR_HOUT hu1_12 (by decide) (by decide)
      obtain ⟨u4, hstPostSup, hu4pc, hu4_2, hu4_8, hu4_9, hu4_18, hu4_19, hEnv4, hHbuf4⟩ :=
        sg_prf_post_steps sk msg prfAns s0 (writeHash u1 prfAns) hsk0 hprf0 hmsg0 hsig0 hro0 hu2pc hu2_2 hmem02 hhout2
      have hLoop := sgTryLoop_spec (skSeedOf sk) (skPrfOf sk) (rOfAns prfAns) msg M_FTS 0 (Nat.zero_add _) []
        u4 hu4pc hu4_2 hu4_8 hu4_9 hu4_18 hu4_19 hEnv4 hHbuf4
      have hlen0 : (([] : BadList).length : Nat) = 0 := rfl
      rw [hlen0] at hLoop
      simp only [Nat.sub_zero] at hLoop
      have hMap := (SimRun.steps_then hstPostSup hLoop).bind
        (ideal₂ := fun found => pure (found.map packSignRes)) (m₂ := 0)
        (P₂ := fun u found _ t out c0 => u = t ∧ out = found.map packSignRes ∧ c0.cycles = 0)
        (fun u found _ _ _ => (SimRun.of_steps_val _ (Steps.refl u)).conseq le_rfl (by rintro _ _ _ ⟨rfl, rfl, rfl⟩ _; exact ⟨rfl, rfl, rfl⟩))
      refine hMap.conseq (m' := M_FTS * SG_HMSG_STEP_BUDGET + (REJ_CAP + 1) * SG_ATTEMPT_MAX_STEPS + 40) (by omega) ?_
      rintro t out c2 ⟨_, found, cL, c0, ⟨cL', ⟨hcycL, hft, ht5, houtL⟩, _, hcLeq⟩, _, ⟨rfl, rfl, hc0eq⟩, _, rfl⟩ _
      refine ⟨?_, hft, ht5, ?_⟩
      · subst hcLeq; simp only [ExecCost.add, hc0eq, hc1Cyc]; unfold SG_MAX_CYCLES; omega
      · cases found with
        | none => exact houtL
        | some res => exact houtL)
  refine hBind.conseq (m' := SG_MAX_STEPS) (by unfold SG_MAX_STEPS; omega) ?_
  rintro t out c ⟨_, _, c1, c2, _, _, ⟨hcyc, hft, ht5, hout⟩, _, rfl⟩ _
  exact ⟨by simpa [ExecCost.add] using hcyc, hft, ht5, hout⟩

theorem sign_execSim (inp : SecretKey × Message) (fuel : Nat) (hfuel : SG_MAX_STEPS + 1 ≤ fuel) :
    ExecSim
      (fun e out blks _ =>
        e.exit ≠ .unfinished ∧
        (if e.exit = .success then some (readOutput submission.sizes submission.layout .sign e.state) else none) = out ∧
        e.cycles ≤ SG_MAX_CYCLES ∧
        e.compressions = blks)
      (Riscv.execute (submission.image .sign) fuel (initialState submission .sign inp))
      (signIdeal inp) := by
  rcases inp with ⟨sk, msg⟩
  have hsim := sgStart_spec sk msg
  have hexec := hsim fuel (by omega) pure
    (fun e out blks _ =>
      e.exit ≠ .unfinished ∧
      (if e.exit = .success then some (readOutput submission.sizes submission.layout .sign e.state) else none) = out ∧
      e.cycles ≤ SG_MAX_CYCLES ∧
      e.compressions = blks)
    (fun t out c ⟨hcycLe, hf, h5, hout⟩ hstLe => by
      have hrem : ∃ rem, fuel - c.steps = rem + 1 := ⟨fuel - c.steps - 1, by omega⟩
      rcases hrem with ⟨rem, hremEq⟩
      rw [hremEq, execute_halt rem hf h5]
      refine .pure ?_
      have hcycPos : 1 ≤ SG_MAX_CYCLES := by unfold SG_MAX_CYCLES; omega
      cases out with
      | none =>
        rw [hout]
        exact ⟨by simp [Execution.charge], by simp [Execution.charge]; rfl, by simp [Execution.charge]; omega, by simp [Execution.charge]⟩
      | some sig =>
        obtain ⟨h10, hbuf⟩ := hout
        rw [h10]
        exact ⟨by simp [Execution.charge],
          by simp [Execution.charge]; exact congrArg some (by simpa [readOutput, submission, Images.cubicLayout, Images.cubicSizes, LAYOUT_SIG, S_BYTES, Output] using hbuf),
          by simp [Execution.charge]; omega, by simp [Execution.charge]⟩)
  rw [bind_pure] at hexec
  exact hexec

private theorem sign_cycles_lt_aux (h : Hash) (inp : Input submission.sizes .sign)
    (fuel lim : Nat) (hf1 : SG_MAX_STEPS + 1 ≤ fuel) (hf2 : fuel ≤ lim)
    (hbd : SG_MAX_CYCLES < lim) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .sign) lim
      (initialState submission .sign inp))).cycles < lim := by
  have hshort := (sign_execSim inp fuel hf1).eval h
  have heq := execute_fuel_mono h (submission.image .sign) fuel
    (initialState submission .sign inp) hshort.1 lim hf2
  rw [heq]
  exact lt_of_le_of_lt hshort.2.2.1 hbd

theorem sign_cycles_lt (h : Hash) (inp : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign inp)).cycles < CYCLE_LIMIT := by
  rw [(KeygenProof.run_eval_fields h submission .sign inp).2.2]
  exact sign_cycles_lt_aux h inp (SG_MAX_STEPS + 1) CYCLE_LIMIT le_rfl
    sg_max_steps_lt_limit sg_max_cycles_lt_limit

end ShrincsGolfCandidate.Cubic3S.Machine.SignProof

