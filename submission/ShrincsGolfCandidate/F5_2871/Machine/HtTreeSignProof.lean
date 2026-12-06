import ShrincsGolfCandidate.F5_2871.Machine.WotsLeafSignProof

/-!
# F5_2871 RV64IM `ht_sign` XMSS Stack-Tree Refinement Proof (`HtTreeSignProof.lean`)

Proves exact query-for-query lockstep bisimulation for the XMSS stack-tree loop
`SG_CODE_ht_sign[92..176]` (`0x23f4#64`) against `htTreeIdeal`, establishing:
- `evalWithAnswerFn_htTreeIdeal`: computes the layer's WOTS+C signature chains, cleared-carry
  authentication path `auth[0..htH l - 1]`, and 256-bit `xmssRoot256F`.
- `htTreeIdeal_bounded`: `AllQueriesBounded (htTreeIdeal skSeed l lf ta auth0 dig)`.
- `ht_tree_spec`: `SimRun signImage` refinement from `[92]` to `[177]` with exact block count
  `(htN l - 1) * wotsLeafBlocks l + (htN l - 1)`, exact `ADDR_NARR` writes, and `ClaimAt` root.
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

/-- Memory invariant for `ADDR_CLAIM` (definitionally equal to `BgsSignProof.ClaimAt`). -/
abbrev ClaimAt (s : MachineState) (v : BitVec 256) : Prop :=
  s.getMem ADDR_CLAIM = v.extractLsb' 0 64 ∧
  s.getMem (ADDR_CLAIM + 8#64) = v.extractLsb' 64 64 ∧
  s.getMem (ADDR_CLAIM + 16#64) = v.extractLsb' 128 64 ∧
  s.getMem (ADDR_CLAIM + 24#64) = v.extractLsb' 192 64

abbrev SG_HS_BASE : Word := 0x2664#64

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

/-! ### Section 1: Monadic Ideals `htSubtreeIdeal` & `htTreeIdeal` -/

structure HtSubRes (l : Fin 4) where
  node : NodeM
  wots : Fin (htL l) → NodeC
  auth : Fin (htH l) → NodeM

def htSubtreeIdeal (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth0 : NodeM) (dig : Fin (htL l) → Nat) :
    Nat → Nat → OracleComp HashSpec (HtSubRes l)
  | 0, p =>
    if p = lf ^^^ 1 then
      pure { node := auth0, wots := fun _ => zeroNodeC, auth := fun _ => zeroNodeM }
    else
      wotsLeafSignIdeal skSeed l p ta (decide (p = lf)) dig >>= fun res =>
      pure { node := res.1,
             wots := if p = lf then res.2 else fun _ => zeroNodeC,
             auth := fun _ => zeroNodeM }
  | k + 1, p =>
    htSubtreeIdeal skSeed l lf ta auth0 dig k (2 * p) >>= fun rL =>
    htSubtreeIdeal skSeed l lf ta auth0 dig k (2 * p + 1) >>= fun rR =>
    qQuery (reqXmssNode l.val (k + 1) p ta rL.node rR.node) >>= fun ans =>
    let inL := decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k)
    pure {
      node := loNodeM ans
      wots := if inL then rL.wots else rR.wots
      auth := fun j =>
        if j.val = k then
          let sib := if inL then rR.node else rL.node
          if k = 0 then carryClear l sib else sib
        else
          if inL then rL.auth j else rR.auth j
    }

def htTreeIdeal (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth0 : NodeM) (dig : Fin (htL l) → Nat) :
    OracleComp HashSpec ((Fin (htL l) → NodeC) × (Fin (htH l) → NodeM) × BitVec 256) :=
  let h1 := htH l - 1
  htSubtreeIdeal skSeed l lf ta auth0 dig h1 0 >>= fun rL =>
  htSubtreeIdeal skSeed l lf ta auth0 dig h1 1 >>= fun rR =>
  qQuery (reqXmssNode l.val (htH l) 0 ta rL.node rR.node) >>= fun root256 =>
  let inL := decide (lf < 2 ^ h1)
  pure (
    (if inL then rL.wots else rR.wots),
    (fun j : Fin (htH l) =>
      if j.val = h1 then (if inL then rR.node else rL.node)
      else (if inL then rL.auth j else rR.auth j)),
    root256)

private theorem nat_ne_xor_one (n : Nat) : n ≠ n ^^^ 1 := by
  intro h
  have h0 := congrArg (fun x => Nat.testBit x 0) h
  rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl] at h0
  cases hbit : Nat.testBit n 0 <;> simp [hbit] at h0

private theorem nat_div_eq_of_bounds {a b q : Nat} (hb : 0 < b)
    (hlo : q * b ≤ a) (hhi : a < (q + 1) * b) : a / b = q := by
  have hge : q ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr hlo
  have hlt : a / b < q + 1 := (Nat.div_lt_iff_lt_mul hb).mpr hhi
  omega

private theorem evalWithAnswerFn_htSubtreeIdeal (h : Hash) (skSeed : Node) (l : Fin 4)
    (lf : Nat) (ta : Word) (auth0 : NodeM) (dig : Fin (htL l) → Nat)
    (hauth0 : auth0 = wotsLeafF h skSeed l ta (lf ^^^ 1))
    (hdig : ∀ c, dig c ≤ htW l - 1) :
    ∀ k p,
      let r := evalWithAnswerFn h (htSubtreeIdeal skSeed l lf ta auth0 dig k p)
      r.node = xmssNodeMF h skSeed l ta k p ∧
      (p * 2 ^ k ≤ lf → lf < (p + 1) * 2 ^ k →
        (∀ c : Fin (htL l), r.wots c =
          wotsChainF h l lf c.val ta 0 (loNodeC (h (reqPrfWots l.val lf c.val ta skSeed))) (dig c)) ∧
        (∀ j : Fin (htH l), j.val < k →
          r.auth j =
            if j.val = 0 then carryClear l (xmssAuthF h skSeed l ta lf j)
            else xmssAuthF h skSeed l ta lf j)) := by
  intro k; induction k with
  | zero =>
    intro p; unfold htSubtreeIdeal
    by_cases hpx : p = lf ^^^ 1
    · rw [if_pos hpx, evalWithAnswerFn_pure]
      refine ⟨by rw [hauth0, hpx]; rfl, fun h1 h2 => ?_⟩
      have hpl : p = lf := by simp at h1 h2; omega
      exact absurd (hpl.symm.trans hpx) (nat_ne_xor_one lf)
    · rw [if_neg hpx, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      obtain ⟨h1, h2⟩ := evalWithAnswerFn_wotsLeafSignIdeal h skSeed l p ta (decide (p = lf)) dig (fun _ => hdig)
      refine ⟨h1, fun hlo hhi => ?_⟩
      have hpl : p = lf := by simp at hlo hhi; omega
      subst hpl
      refine ⟨fun c => by rw [if_pos rfl]; exact h2 (decide_eq_true rfl) c, fun _ hj => by omega⟩
  | succ k ih =>
    intro p; unfold htSubtreeIdeal
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    obtain ⟨hL_n, hL_in⟩ := ih (2 * p)
    obtain ⟨hR_n, hR_in⟩ := ih (2 * p + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    refine ⟨by unfold xmssNodeMF; rw [hL_n, hR_n], fun hlo hhi => ?_⟩
    have hmid_lo : (2 * p) * 2 ^ k ≤ lf := by rw [hpow] at hlo; nlinarith
    have hmid_hi : lf < (2 * p + 2) * 2 ^ k := by rw [hpow] at hhi; nlinarith
    by_cases hinL : (2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k
    · have hdec : decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k) = true := decide_eq_true hinL
      obtain ⟨hLw, hLa⟩ := hL_in hinL.1 hinL.2
      refine ⟨fun c => by simp only [hdec, ↓reduceIte]; exact hLw c, fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · simp only [hjk, ↓reduceIte, hdec, hR_n]
        have hdiv : lf / 2 ^ k = 2 * p :=
          nat_div_eq_of_bounds (by positivity) hinL.1 hinL.2
        have hxor : (lf / 2 ^ k) ^^^ 1 = 2 * p + 1 := by
          rw [hdiv]
          apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ m =>
            have h1 : Nat.testBit 1 (m + 1) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
              simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1))]
            have heq : (2 * p + 1) / 2 ^ (m + 1) = (2 * p) / 2 ^ (m + 1) := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
            rw [h1, Bool.xor_false]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
        unfold xmssAuthF; rw [hjk, hxor]
      · simp only [hjk, ↓reduceIte, hdec]; exact hLa j (by omega)
    · have hinR : (2 * p + 1) * 2 ^ k ≤ lf ∧ lf < (2 * p + 2) * 2 ^ k := ⟨by omega, hmid_hi⟩
      have hdec : decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k) = false := decide_eq_false hinL
      obtain ⟨hRw, hRa⟩ := hR_in hinR.1 (by simpa only [show 2 * p + 1 + 1 = 2 * p + 2 by omega] using hinR.2)
      refine ⟨fun c => by simp only [hdec, Bool.false_eq_true, ↓reduceIte]; exact hRw c, fun j hj => ?_⟩
      by_cases hjk : j.val = k
      · simp only [hjk, ↓reduceIte, hdec, Bool.false_eq_true, hL_n]
        have hdiv : lf / 2 ^ k = 2 * p + 1 :=
          nat_div_eq_of_bounds (by positivity) hinR.1 (by simpa [show 2 * p + 1 + 1 = 2 * p + 2 by omega] using hinR.2)
        have hxor : (lf / 2 ^ k) ^^^ 1 = 2 * p := by
          rw [hdiv]
          have hx0 : (2 * p) ^^^ 1 = 2 * p + 1 := by
            apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor]
            cases i with
            | zero => simp [Nat.testBit_zero]
            | succ m =>
              have h1 : Nat.testBit 1 (m + 1) = false := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
                have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
                simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1))]
              have heq : (2 * p + 1) / 2 ^ (m + 1) = (2 * p) / 2 ^ (m + 1) := by
                rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
              rw [h1, Bool.xor_false]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
          have := congrArg (· ^^^ 1) hx0
          simpa [Nat.xor_assoc] using this.symm
        unfold xmssAuthF; rw [hjk, hxor]
      · simp only [hjk, ↓reduceIte, hdec, Bool.false_eq_true]; exact hRa j (by omega)

theorem evalWithAnswerFn_htTreeIdeal (h : Hash) (skSeed : Node) (l : Fin 4)
    (lf : Nat) (hlf : lf < 2 ^ htH l) (ta : Word) (auth0 : NodeM) (dig : Fin (htL l) → Nat)
    (hauth0 : auth0 = wotsLeafF h skSeed l ta (lf ^^^ 1))
    (hdig : ∀ c, dig c ≤ htW l - 1) :
    let res := evalWithAnswerFn h (htTreeIdeal skSeed l lf ta auth0 dig)
    (∀ c : Fin (htL l), res.1 c =
      wotsChainF h l lf c.val ta 0 (loNodeC (h (reqPrfWots l.val lf c.val ta skSeed))) (dig c)) ∧
    (∀ j : Fin (htH l), res.2.1 j =
      if j.val = 0 then carryClear l (xmssAuthF h skSeed l ta lf j)
      else xmssAuthF h skSeed l ta lf j) ∧
    res.2.2 = xmssRoot256F h skSeed l ta := by
  intro res; dsimp only [res]; unfold htTreeIdeal
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
  set h1 := htH l - 1
  have hh_pos : 1 < htH l := by fin_cases l <;> decide
  have hpow : 2 ^ htH l = 2 * 2 ^ h1 := by
    have : htH l = h1 + 1 := by omega
    rw [this]; ring
  obtain ⟨hL_n, hL_in⟩ := evalWithAnswerFn_htSubtreeIdeal h skSeed l lf ta auth0 dig hauth0 hdig h1 0
  obtain ⟨hR_n, hR_in⟩ := evalWithAnswerFn_htSubtreeIdeal h skSeed l lf ta auth0 dig hauth0 hdig h1 1
  refine ⟨?_, ?_, by unfold xmssRoot256F; rw [hL_n, hR_n]⟩
  · by_cases hinL : lf < 2 ^ h1
    · simp only [hinL, decide_true, ↓reduceIte]
      exact (hL_in (by simp) (by simpa using hinL)).1
    · simp only [hinL, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (hR_in (by simp; omega) (by rw [hpow] at hlf; simp; omega)).1
  · intro j; have hjlt := j.isLt
    by_cases hjh1 : j.val = h1
    · simp only [hjh1, ↓reduceIte, show h1 ≠ 0 by omega]
      unfold xmssAuthF; rw [hjh1]
      by_cases hinL : lf < 2 ^ h1
      · simp only [hinL, decide_true, ↓reduceIte, hR_n]
        rw [Nat.div_eq_of_lt hinL]; rfl
      · simp only [hinL, decide_false, Bool.false_eq_true, ↓reduceIte, hL_n]
        have hdiv : lf / 2 ^ h1 = 1 :=
          nat_div_eq_of_bounds (by positivity) (by omega) (by rw [hpow] at hlf; omega)
        rw [hdiv]; rfl
    · simp only [hjh1, ↓reduceIte]
      by_cases hinL : lf < 2 ^ h1
      · simp only [hinL, decide_true, ↓reduceIte]
        exact (hL_in (by simp) (by simpa using hinL)).2 j (by omega)
      · simp only [hinL, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (hR_in (by simp; omega) (by rw [hpow] at hlf; simp; omega)).2 j (by omega)

theorem htSubtreeIdeal_bounded (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth0 : NodeM) (dig : Fin (htL l) → Nat) :
    ∀ k p, AllQueriesBounded (htSubtreeIdeal skSeed l lf ta auth0 dig k p) := by
  intro k; induction k with
  | zero =>
    intro p; unfold htSubtreeIdeal; split
    · exact trivial
    · exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => trivial
  | succ k ih =>
    intro p; unfold htSubtreeIdeal
    exact allQueriesBounded_bind (ih (2 * p)) fun _ =>
      allQueriesBounded_bind (ih (2 * p + 1)) fun _ =>
        allQueriesBounded_bind ⟨by simp [reqXmssNode, qBlock1], fun _ => trivial⟩ fun _ => trivial

theorem htTreeIdeal_bounded (skSeed : Node) (l : Fin 4) (lf : Nat) (ta : Word)
    (auth0 : NodeM) (dig : Fin (htL l) → Nat) :
    AllQueriesBounded (htTreeIdeal skSeed l lf ta auth0 dig) := by
  unfold htTreeIdeal
  exact allQueriesBounded_bind (htSubtreeIdeal_bounded ..) fun _ =>
    allQueriesBounded_bind (htSubtreeIdeal_bounded ..) fun _ =>
      allQueriesBounded_bind ⟨by simp [reqXmssNode, qBlock1], fun _ => trivial⟩ fun _ => trivial

/-! ### Section 2: Symbolic Basic Blocks of `SG_CODE_ht_sign[92..176]` -/

theorem hsSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_ht_sign.drop k).take n) (hle : k + n ≤ 244) :
    CodeAt signImage (SG_HS_BASE + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_ht_sign k n hle

private def hsBlkLfChk : List (BitVec 32) := (SG_CODE_ht_sign.drop 105).take 2
private def hsBlkLfReuse : List (BitVec 32) := (SG_CODE_ht_sign.drop 107).take 6
private def hsBlkLfCall : List (BitVec 32) := (SG_CODE_ht_sign.drop 113).take 5
private def hsBlkLfRet : List (BitVec 32) := (SG_CODE_ht_sign.drop 119).take 3
private def hsBlkStInit : List (BitVec 32) := (SG_CODE_ht_sign.drop 122).take 2
private def hsBlkAuthChk : List (BitVec 32) := (SG_CODE_ht_sign.drop 124).take 3
private def hsBlkAuthPrep : List (BitVec 32) := (SG_CODE_ht_sign.drop 127).take 7
private def hsBlkAuthClr : List (BitVec 32) := (SG_CODE_ht_sign.drop 134).take 3
private def hsBlkAuthSt : List (BitVec 32) := (SG_CODE_ht_sign.drop 137).take 3
private def hsBlkParChk : List (BitVec 32) := (SG_CODE_ht_sign.drop 140).take 2
private def hsBlkPush : List (BitVec 32) := (SG_CODE_ht_sign.drop 142).take 8
private def hsBlkMergePre : List (BitVec 32) := (SG_CODE_ht_sign.drop 150).take 19
private def hsBlkRootChk : List (BitVec 32) := (SG_CODE_ht_sign.drop 170).take 1
private def hsBlkMergeCont : List (BitVec 32) := (SG_CODE_ht_sign.drop 172).take 4
private def hsBlkRootCp0 : List (BitVec 32) := (SG_CODE_ht_sign.drop 176).take 6
private def hsBlkRootCp1 : List (BitVec 32) := (SG_CODE_ht_sign.drop 182).take 2
private def hsBlkRootCp2 : List (BitVec 32) := (SG_CODE_ht_sign.drop 184).take 2
private def hsBlkRootCp3 : List (BitVec 32) := (SG_CODE_ht_sign.drop 186).take 2
private def hsBlkLfNext : List (BitVec 32) := (SG_CODE_ht_sign.drop 188).take 2

shrincs_block hsSymLfChk := symRun {} hsBlkLfChk 0x1000#64 4
shrincs_block hsSymLfReuse := symRun {} hsBlkLfReuse 0x1000#64 8
shrincs_block hsSymLfCall := symRun {} hsBlkLfCall 0x1000#64 8
shrincs_block hsSymLfRet := symRun {} hsBlkLfRet 0x1000#64 6
shrincs_block hsSymStInit := symRun {} hsBlkStInit 0x1000#64 4
shrincs_block hsSymAuthChk := symRun {} hsBlkAuthChk 0x1000#64 6
shrincs_block hsSymAuthPrep := symRun {} hsBlkAuthPrep 0x1000#64 10
shrincs_block hsSymAuthClr := symRun {} hsBlkAuthClr 0x1000#64 6
shrincs_block hsSymAuthSt := symRun {} hsBlkAuthSt 0x1000#64 6
shrincs_block hsSymParChk := symRun {} hsBlkParChk 0x1000#64 4
shrincs_block hsSymPush := symRun {} hsBlkPush 0x1000#64 10
shrincs_block hsSymMergePre := symRun {} hsBlkMergePre 0x1000#64 22
shrincs_block hsSymRootChk := symRun {} hsBlkRootChk 0x1000#64 4
shrincs_block hsSymMergeCont := symRun {} hsBlkMergeCont 0x1000#64 6
shrincs_block hsSymRootCp0 := symRun {} hsBlkRootCp0 0x1000#64 8
shrincs_block hsSymRootCp1 := symRun {} hsBlkRootCp1 0x1000#64 4
shrincs_block hsSymRootCp2 := symRun {} hsBlkRootCp2 0x1000#64 4
shrincs_block hsSymRootCp3 := symRun {} hsBlkRootCp3 0x1000#64 4
shrincs_block hsSymLfNext := symRun {} hsBlkLfNext 0x1000#64 4

private theorem hsIndepLfChk : allPcIndep hsBlkLfChk = true := rfl
private theorem hsIndepLfReuse : allPcIndep hsBlkLfReuse = true := rfl
private theorem hsIndepLfCall : allPcIndep hsBlkLfCall = true := rfl
private theorem hsIndepLfRet : allPcIndep hsBlkLfRet = true := rfl
private theorem hsIndepStInit : allPcIndep hsBlkStInit = true := rfl
private theorem hsIndepAuthChk : allPcIndep hsBlkAuthChk = true := rfl
private theorem hsIndepAuthPrep : allPcIndep hsBlkAuthPrep = true := rfl
private theorem hsIndepAuthClr : allPcIndep hsBlkAuthClr = true := rfl
private theorem hsIndepAuthSt : allPcIndep hsBlkAuthSt = true := rfl
private theorem hsIndepParChk : allPcIndep hsBlkParChk = true := rfl
private theorem hsIndepPush : allPcIndep hsBlkPush = true := rfl
private theorem hsIndepMergePre : allPcIndep hsBlkMergePre = true := rfl
private theorem hsIndepRootChk : allPcIndep hsBlkRootChk = true := rfl
private theorem hsIndepMergeCont : allPcIndep hsBlkMergeCont = true := rfl
private theorem hsIndepRootCp0 : allPcIndep hsBlkRootCp0 = true := rfl
private theorem hsIndepRootCp1 : allPcIndep hsBlkRootCp1 = true := rfl
private theorem hsIndepRootCp2 : allPcIndep hsBlkRootCp2 = true := rfl
private theorem hsIndepRootCp3 : allPcIndep hsBlkRootCp3 = true := rfl
private theorem hsIndepLfNext : allPcIndep hsBlkLfNext = true := rfl

private theorem hsMemNilLfChk : hsSymLfChk.res.st.mem = [] := rfl
private theorem hsMemNilLfReuse : hsSymLfReuse.res.st.mem = [] := rfl
private theorem hsMemNilLfCall : hsSymLfCall.res.st.mem = [] := rfl
private theorem hsMemNilLfRet : hsSymLfRet.res.st.mem = [] := rfl
private theorem hsMemNilStInit : hsSymStInit.res.st.mem = [] := rfl
private theorem hsMemNilAuthChk : hsSymAuthChk.res.st.mem = [] := rfl
private theorem hsMemNilAuthPrep : hsSymAuthPrep.res.st.mem = [] := rfl
private theorem hsMemNilAuthClr : hsSymAuthClr.res.st.mem = [] := rfl
private theorem hsMemNilParChk : hsSymParChk.res.st.mem = [] := rfl
private theorem hsMemNilMergePre : hsSymMergePre.res.st.mem = [] := rfl
private theorem hsMemNilRootChk : hsSymRootChk.res.st.mem = [] := rfl
private theorem hsMemNilMergeCont : hsSymMergeCont.res.st.mem = [] := rfl
private theorem hsMemNilLfNext : hsSymLfNext.res.st.mem = [] := rfl

/-! ### Section 3: Helper Predicates, BitVec Lemmas & Auth-Tap Step (`[111..126]`) -/

def Auth0InMem (s : MachineState) (v : NodeM) : Prop :=
  s.getMem ADDR_AUTH0 = v.1 ∧
  s.getMem (ADDR_AUTH0 + 8#64) = v.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_AUTH0 + 16#64) = quint64 v.2.2

theorem Auth0InMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {v : NodeM}
    (h : Auth0InMem s v) (hm : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_AUTH0.toNat ∨ ADDR_AUTH0.toNat + 32 ≤ rng.1) :
    Auth0InMem t v := by
  have hget : ∀ off : Nat, off < 24 → t.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) = s.getMem (ADDR_AUTH0 + BitVec.ofNat 64 off) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_AUTH0 + BitVec.ofNat 64 off).toNat = ADDR_AUTH0.toNat + off := by
        simp only [ADDR_AUTH0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨by simpa using (hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

def MStackSlot (s : MachineState) (k : Nat) (v : NodeM) : Prop :=
  s.getMem (ADDR_MSTACK + BitVec.ofNat 64 (32 * k)) = v.1 ∧
  s.getMem (ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 8)) = v.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 16)) = quint64 v.2.2

private theorem mstack_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {k : Nat} {v : NodeM} (h : MStackSlot s k v) (hm : MemEqOutside ranges s t) (hk : k < 16)
    (hr : ∀ rng ∈ ranges, rng.2 ≤ ADDR_MSTACK.toNat + 32 * k ∨ ADDR_MSTACK.toNat + 32 * (k + 1) ≤ rng.1) :
    MStackSlot t k v := by
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_MSTACK + BitVec.ofNat 64 (32 * k + off)) = s.getMem (ADDR_MSTACK + BitVec.ofNat 64 (32 * k + off)) :=
    fun off hoff => hm _ (fun rng hrng => by
      have hto : (ADDR_MSTACK + BitVec.ofNat 64 (32 * k + off)).toNat = ADDR_MSTACK.toNat + 32 * k + off := by
        simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; rcases hr rng hrng with h1 | h2 <;> omega)
  exact ⟨(hget 0 (by decide)).trans h.1, (hget 8 (by decide)).trans h.2.1, (hget 16 (by decide)).trans h.2.2⟩

private theorem narrNodeC_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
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

private theorem narrNodeM_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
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

private theorem hs_mstack_addr_fold (k : Nat) (_hk : k < 16) (off : Nat) (_hoff : off < 32) :
    (BitVec.ofNat 64 k <<< 5) + BitVec.ofNat 64 (0x1b00 + off) =
      ADDR_MSTACK + BitVec.ofNat 64 (32 * k + off) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem hs_auth_addr (l : Fin 4) (k : Nat) (hk : k < htH l) :
    ((BitVec.ofNat 64 (htAuthBase l) + BitVec.ofNat 64 k) <<< 5) + 0x2000#64 =
      ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) := by
  have hlt : htAuthBase l + k < 178 := by fin_cases l <;> (simp [htAuthBase, htH] at hk ⊢; omega)
  rw [bv_ofNat_add]; apply BitVec.eq_of_toNat_eq
  simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem carryClear_rv64 (l : Fin 4) (x : Word) :
    (x >>> htP l) <<< htP l = (carryClear l (x, 0#59, ⟨0, by decide⟩)).1 := by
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

private theorem w0XmssNode_rv64 (l ht p : Nat) (hl : l < 4) (hht : ht < 16) (hp : p < 1024) :
    ((BitVec.ofNat 64 l <<< 8) ||| 32#64) ||| (BitVec.ofNat 64 ht <<< 12) ||| (BitVec.ofNat 64 p <<< 16) =
      w0XmssNode l ht p := by
  have h1 : (BitVec.ofNat 64 l <<< 8) ||| 32#64 = BitVec.ofNat 64 (32 + 2 ^ 8 * l) := by
    rw [BitVec.or_comm, bv_or_shift_eq_add (by decide : 32 < 2 ^ 8) (by decide) (by omega)]; congr 1; omega
  have h2 : BitVec.ofNat 64 (32 + 2 ^ 8 * l) ||| (BitVec.ofNat 64 ht <<< 12) =
      BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht) := by
    rw [bv_or_shift_eq_add (by omega : 32 + 2 ^ 8 * l < 2 ^ 12) (by decide) (by omega)]; congr 1; omega
  have h3 : BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht) ||| (BitVec.ofNat 64 p <<< 16) =
      BitVec.ofNat 64 (32 + 2 ^ 8 * l + 2 ^ 12 * ht + 2 ^ 16 * p) := by
    rw [bv_or_shift_eq_add (by omega : 32 + 2 ^ 8 * l + 2 ^ 12 * ht < 2 ^ 16) (by decide) (by omega)]; congr 1; omega
  rw [h1, h2, h3]; unfold w0XmssNode
  rw [Nat.mod_eq_of_lt (by omega : l < 16), Nat.mod_eq_of_lt hht, Nat.mod_eq_of_lt (by omega : p < 4096)]

private theorem hs_sltiu1_sub (a b : Nat) (ha : a < 1024) (hb : b < 1024) :
    (if (BitVec.ofNat 64 a - BitVec.ofNat 64 b).ult 1#64 then (1#64 : Word) else 0#64) =
      if decide (a = b) then 1#64 else 0#64 := by
  by_cases h : a = b
  · subst h; simp only [BitVec.sub_self, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hne : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0#64 := by
      intro hz
      have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 b := sub_eq_zero.mp hz
      have := congrArg BitVec.toNat h1
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    have hpos : 0 < (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat :=
      Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
    have hultF : (BitVec.ofNat 64 a - BitVec.ofNat 64 b).ult 1#64 = false := by
      rw [bv_ult_eq]; simp [show (1#64 : Word).toNat = 1 from rfl]; omega
    simp [hultF]

/-- Execute `[111..126]` (`hs_auth_tap`): if `p = (lf / 2^k) ^^^ 1`, store `cur` (clearing low
    `htP l` bits at `k = 0`) into `NARR[htAuthBase l + k]`; otherwise jump straight to `[127]`. -/
private theorem hs_auth_tap_spec (l : Fin 4) (lf k p : Nat) (hlf : lf < 2 ^ htH l)
    (hk : k < htH l) (hp : p < 2 ^ (htH l - k)) (cur : NodeM) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124))
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h22 : s.getReg .x22 = cur.1)
    (h23 : s.getReg .x23 = cur.2.1.zeroExtend 64)
    (h24 : s.getReg .x24 = quint64 cur.2.2)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 k)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 p)
    (hro : RodataAt s) :
    ∃ st cyc t,
      st ≤ 16 ∧ cyc ≤ 16 ∧
      Steps signImage s st cyc t ∧
      t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 140) ∧
      (p = (lf / 2 ^ k) ^^^ 1 → NarrNodeM t (htAuthBase l + k) (if k = 0 then carryClear l cur else cur)) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside (if p = (lf / 2 ^ k) ^^^ 1 then
        [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] else []) s t := by
  have hh_le10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf (Nat.pow_le_pow_right (by decide) hh_le10)
  have hp1024 : p < 1024 :=
    lt_of_lt_of_le hp (show 2 ^ (htH l - k) ≤ 2 ^ 10 from Nat.pow_le_pow_right (by decide) (by omega))
  have hsh_k : (BitVec.ofNat 64 k).toNat % 64 = k := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hshr : BitVec.ofNat 64 lf >>> k = BitVec.ofNat 64 (lf / 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat lf k (by omega), bv_ofNat_toNat_of_lt (by have := Nat.div_le_self lf (2 ^ k); omega)]
  have hxor_lt : (lf / 2 ^ k) ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) (by have := Nat.div_le_self lf (2 ^ k); omega) (by decide)
  have hxor : BitVec.ofNat 64 (lf / 2 ^ k) ^^^ 1#64 = BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by have := Nat.div_le_self lf (2 ^ k); omega),
      show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  have hstChk := symRun_reloc hsSymAuthChk hsIndepAuthChk (hsSub 124 3 hsBlkAuthChk rfl (by decide)) s hpc
    (by simp [Result.obligs, hsSymAuthChk.res, Oblig.all])
  set s1 := hsSymAuthChk.res.st.toState s (hsSymAuthChk.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 124)) - 0x1000#64)) with hs1
  have hregChk : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
  have hmemChk : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilAuthChk s _
  by_cases hmatch : p = (lf / 2 ^ k) ^^^ 1
  · have hneF : (BitVec.ofNat 64 p != BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) = false := by simp [hmatch]
    have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 127) := by
      rw [hs1, SymState.toState_pc]
      simp only [hsSymAuthChk.res, E.eval, BinOp.eval, CmpOp.eval, h18, h25, h26, hsh_k, hshr, hxor, hneF, Bool.false_eq_true, ↓reduceIte]; decide
    have hs1_9 : s1.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregChk .x9 (by decide)).trans h9
    have hs1_22 : s1.getReg .x22 = cur.1 := (hregChk .x22 (by decide)).trans h22
    have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 k := (hregChk .x25 (by decide)).trans h25
    have hoff120 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 120#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 15) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hoff88 : DATA_BASE + BitVec.ofNat 64 (128 * l.val) + 88#64 = DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hauthBase_mem : s1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 15)) = BitVec.ofNat 64 (htAuthBase l) := by
      rw [hmemChk]; simpa [htParamField] using hro.htParam l ⟨15, by decide⟩
    have hP_mem : s1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 8 * 11)) = BitVec.ofNat 64 (htP l) := by
      rw [hmemChk]; simpa [htParamField] using hro.htParam l ⟨11, by decide⟩
    have hstPrep := symRun_reloc hsSymAuthPrep hsIndepAuthPrep (hsSub 127 7 hsBlkAuthPrep rfl (by decide)) s1 hs1_pc
      (by simp only [Result.obligs, hsSymAuthPrep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_9, hoff120]
          fin_cases l <;> decide)
    set s2 := hsSymAuthPrep.res.st.toState s1 (hsSymAuthPrep.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 127)) - 0x1000#64)) with hs2
    have hregPrep : RegsPreserved [.x6, .x7, .x28] s1 s2 := SymState.regsPreserved (by decide) s1 _
    have hmemPrep : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilAuthPrep s1 _
    have hs2_6 : s2.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) := by
      rw [hs2, SymState.toState_getReg]
      simp only [hsSymAuthPrep.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs1_9, hs1_25, hoff120, hauthBase_mem,
        show (5#64 : Word).toNat % 64 = 5 from rfl]
      exact hs_auth_addr l k hk
    have hs2_28 : s2.getReg .x28 = cur.1 := by
      rw [hs2, SymState.toState_getReg]; simp [hsSymAuthPrep.res, RegFile.get, E.eval, hs1_22]
    have hclrStep : ∃ stC cycC s3, stC ≤ 3 ∧ cycC ≤ 3 ∧ Steps signImage s2 stC cycC s3 ∧
        s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 137) ∧
        s3.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) ∧
        s3.getReg .x28 = (if k = 0 then carryClear l cur else cur).1 ∧
        RegsPreserved [.x28, .x29] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 134) := by
          rw [hs2, SymState.toState_pc]; simp only [hsSymAuthPrep.res, E.eval, CmpOp.eval, hs1_25]; decide
        have hs2_9 : s2.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) := (hregPrep .x9 (by decide)).trans hs1_9
        have hstClr := symRun_reloc hsSymAuthClr hsIndepAuthClr (hsSub 134 3 hsBlkAuthClr rfl (by decide)) s2 hs2_pc
          (by simp only [Result.obligs, hsSymAuthClr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_9, hoff88]
              fin_cases l <;> decide)
        set s3 := hsSymAuthClr.res.st.toState s2 (hsSymAuthClr.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 134)) - 0x1000#64)) with hs3
        have hregClr : RegsPreserved [.x28, .x29] s2 s3 := SymState.regsPreserved (by decide) s2 _
        have hsh_P : (BitVec.ofNat 64 (htP l)).toNat % 64 = htP l := by fin_cases l <;> decide
        refine ⟨3, 3, s3, le_rfl, le_rfl, Steps.of_eq hstClr rfl rfl,
          by rw [hs3, SymState.toState_pc]; simp only [hsSymAuthClr.res, E.eval]; decide,
          (hregClr .x6 (by decide)).trans hs2_6,
          by rw [hs3, SymState.toState_getReg]
             simp only [hsSymAuthClr.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs2_9, hs2_28, hoff88, hmemPrep, hP_mem, hsh_P, ↓reduceIte]
             exact carryClear_rv64 l cur.1,
          SymState.regsPreserved (by decide) s2 _, SymState.memEq_of_nil hsMemNilAuthClr s2 _⟩
      · have hne0 : (BitVec.ofNat 64 k != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 137) := by
          rw [hs2, SymState.toState_pc]; simp only [hsSymAuthPrep.res, E.eval, CmpOp.eval, hs1_25, hne0, ↓reduceIte]; decide
        exact ⟨0, 0, s2, by omega, by omega, Steps.refl s2, hs2_pc, hs2_6, by simp [hk0, hs2_28],
          RegsPreserved.refl _ _, fun _ => rfl⟩
    obtain ⟨stC, cycC, s3, hstC_le, hcycC_le, hstC, hs3_pc, hs3_6, hs3_28, hregC, hmemC⟩ := hclrStep
    have hlt178 : htAuthBase l + k < 178 := by fin_cases l <;> (simp [htAuthBase, htH] at hk ⊢; omega)
    have ha8 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) + 8#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have ha16 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) + 16#64 = ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
      rw [BitVec.add_assoc, bv_ofNat_add]
    have hstSt := symRun_reloc hsSymAuthSt hsIndepAuthSt (hsSub 137 3 hsBlkAuthSt rfl (by decide)) s3 hs3_pc
      (by simp only [Result.obligs, hsSymAuthSt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_6, ha8, ha16, BitVec.add_zero]
          refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
    set t := hsSymAuthSt.res.st.toState s3 (hsSymAuthSt.res.pc.eval s3 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 137)) - 0x1000#64)) with ht
    have ht_pc : t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 140) := by rw [ht, SymState.toState_pc]; simp only [hsSymAuthSt.res, E.eval]; decide
    have hregSt : ∀ r, t.getReg r = s3.getReg r := fun r => by rw [ht, SymState.toState_getReg]; cases r <;> rfl
    have hmemSt : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] s3 t := by
      rw [ht]; apply SymState.memEqOutside s3 _
      intro kv hkv a ha; have h0 := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1)) (by simp)
      simp only [hsSymAuthSt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, hs3_6, ha8, ha16, BitVec.add_zero] at heq
         have hto := congrArg BitVec.toNat heq; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
    have hne08 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hne016 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k)) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hne816 : ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 8) ≠ ADDR_NARR + BitVec.ofNat 64 (32 * (htAuthBase l + k) + 16) := by
      intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
    have hs3_23 : s3.getReg .x23 = (if k = 0 then carryClear l cur else cur).2.1.zeroExtend 64 := by
      rw [hregC .x23 (by decide), hregPrep .x23 (by decide), hregChk .x23 (by decide), h23]; split <;> rfl
    have hs3_24 : s3.getReg .x24 = quint64 (if k = 0 then carryClear l cur else cur).2.2 := by
      rw [hregC .x24 (by decide), hregPrep .x24 (by decide), hregChk .x24 (by decide), h24]; split <;> rfl
    refine ⟨_, _, t, by simp [hsSymAuthChk.res, hsSymAuthPrep.res, hsSymAuthSt.res]; omega,
      by simp [hsSymAuthChk.res, hsSymAuthPrep.res, hsSymAuthSt.res]; omega,
      ((hstChk.trans hstPrep).trans hstC).trans hstSt, ht_pc,
      fun _ => ⟨by rw [ht, SymState.toState_getMem]; simp only [hsSymAuthSt.res, memEval, Addr.eval, E.eval, hs3_6, ha8, ha16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, hs3_28],
        by rw [ht, SymState.toState_getMem]; simp only [hsSymAuthSt.res, memEval, Addr.eval, E.eval, hs3_6, ha8, ha16, BitVec.add_zero, if_neg hne816, ↓reduceIte, hs3_23],
        by rw [ht, SymState.toState_getMem]; simp only [hsSymAuthSt.res, memEval, Addr.eval, E.eval, hs3_6, ha8, ha16, BitVec.add_zero, ↓reduceIte, hs3_24]⟩,
      fun r hr => by
        rw [hregSt, hregC r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregPrep r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregChk r (fun hm => hr (reg_mem_of_subset rfl hm))],
      fun a ha => by
        rw [if_pos hmatch] at ha
        rw [hmemSt a ha, hmemC a, hmemPrep a, hmemChk a]⟩
  · have hneT : (BitVec.ofNat 64 p != BitVec.ofNat 64 ((lf / 2 ^ k) ^^^ 1)) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; apply hmatch
      have := congrArg BitVec.toNat h
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 140) := by
      rw [hs1, SymState.toState_pc]
      simp only [hsSymAuthChk.res, E.eval, BinOp.eval, CmpOp.eval, h18, h25, h26, hsh_k, hshr, hxor, hneT, ↓reduceIte]; decide
    refine ⟨3, 3, s1, by decide, by decide, Steps.of_eq hstChk rfl rfl, hs1_pc,
      fun h => absurd h hmatch,
      fun r hr => hregChk r (fun hm => hr (reg_mem_of_subset rfl hm)),
      fun a _ => hmemChk a⟩

/-! ### Section 4: XMSS Stack-Tree Induction `ht_subtree_spec` & `ht_tree_spec` -/

private def hsSubClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x20, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def hsSubWorkRanges (l : Fin 4) (k p lf : Nat) : List (Nat × Nat) :=
  (if p * 2 ^ k ≤ lf ∧ lf < (p + 1) * 2 ^ k then
    [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
     (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + k))]
   else []) ++
  [(0x1000, 0x1060), (0x1600, 0x1780),
   (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * k),
   (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)]

private def hsSubBlocks (l : Fin 4) (k p lf : Nat) : Nat :=
  (2 ^ k - (if p * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ k then 1 else 0)) * wotsLeafBlocks l + (2 ^ k - 1)

private def hsSubCalls (l : Fin 4) (k p lf : Nat) : Nat :=
  (2 ^ k - (if p * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ k then 1 else 0)) * wotsLeafCalls l + (2 ^ k - 1)

private def hsSubSteps (l : Fin 4) (k : Nat) : Nat :=
  2 ^ k * (wotsLeafSteps l + 25) + (2 ^ k - 1) * 120

private def hsSubCycles (l : Fin 4) (k : Nat) : Nat :=
  2 ^ k * (wotsLeafCycles l + 25) + (2 ^ k - 1) * (120 + ORACLE_QUERY_RISCV_CYCLES)

def htTreeBlocks (l : Fin 4) : Nat := (htN l - 1) * wotsLeafBlocks l + (htN l - 1)
def htTreeCalls (l : Fin 4) : Nat := (htN l - 1) * wotsLeafCalls l + (htN l - 1)
def htTreeSteps (l : Fin 4) : Nat := htN l * (wotsLeafSteps l + 25) + htN l * 120 + 20
def htTreeCycles (l : Fin 4) : Nat := htN l * (wotsLeafCycles l + 25) + htN l * (120 + ORACLE_QUERY_RISCV_CYCLES) + 20

private theorem hsSubWorkRanges_disj (l : Fin 4) (k p lf : Nat) (hk : k < htH l) :
    ∀ rng ∈ hsSubWorkRanges l k p lf,
      16 ≤ rng.1 ∧ rng.2 ≤ RODATA_LO ∧
      (rng.2 ≤ 0x1500 ∨ 0x1600 ≤ rng.1) ∧
      (rng.2 ≤ ADDR_AUTH0.toNat ∨ ADDR_AUTH0.toNat + 32 ≤ rng.1) ∧
      (rng.2 ≤ ADDR_MSTACK.toNat + 32 * k ∨ ADDR_MSTACK.toNat + 32 * 16 ≤ rng.1) := by
  have hwb : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  have hab : htAuthBase l + htH l ≤ 178 := by fin_cases l <;> decide
  have hh10 : htH l ≤ 10 := by fin_cases l <;> decide
  intro rng hrng; unfold hsSubWorkRanges at hrng
  by_cases hin : p * 2 ^ k ≤ lf ∧ lf < (p + 1) * 2 ^ k
  · rw [if_pos hin] at hrng
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_NARR, ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega)
  · rw [if_neg hin] at hrng
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_AUTH0, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega)

private theorem ht_subtree_spec (skSeed : Node) (l : Fin 4) (lf : Nat) (hlf : lf < 2 ^ htH l)
    (ta : Word) (hta : ta.toNat < 2 ^ 40) (auth0 : NodeM) (dig : Fin (htL l) → Nat)
    (hdig_le : ∀ c, dig c ≤ htW l - 1) :
    ∀ (k : Nat) (_hk : k < htH l) (p : Nat) (_hp : p < 2 ^ (htH l - k)) (s : MachineState),
      s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 105) →
      s.getReg .x2 = HS_SP_FRAME →
      s.getReg .x8 = BitVec.ofNat 64 l.val →
      s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val) →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x19 = ta →
      s.getReg .x20 = BitVec.ofNat 64 (p * 2 ^ k) →
      s.getReg .x21 = BitVec.ofNat 64 (htN l) →
      s.getReg .x27 = BitVec.ofNat 64 (htH l) →
      SkSeedAt s skSeed →
      RodataAt s →
      Auth0InMem s auth0 →
      (∀ ch : Fin (htL l), s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) = BitVec.ofNat 64 (dig ch)) →
      SimRun signImage s
        (htSubtreeIdeal skSeed l lf ta auth0 dig k p)
        (hsSubSteps l k)
        (fun t res c =>
          t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124) ∧
          t.getReg .x2 = HS_SP_FRAME ∧
          t.getReg .x20 = BitVec.ofNat 64 ((p + 1) * 2 ^ k - 1) ∧
          t.getReg .x22 = res.node.1 ∧
          t.getReg .x23 = res.node.2.1.zeroExtend 64 ∧
          t.getReg .x24 = quint64 res.node.2.2 ∧
          t.getReg .x25 = BitVec.ofNat 64 k ∧
          t.getReg .x26 = BitVec.ofNat 64 p ∧
          (p * 2 ^ k ≤ lf → lf < (p + 1) * 2 ^ k →
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (res.wots ch)) ∧
            (∀ j : Fin (htH l), j.val < k → NarrNodeM t (htAuthBase l + j.val) (res.auth j))) ∧
          RegsPreserved hsSubClob s t ∧
          MemEqOutside (hsSubWorkRanges l k p lf) s t ∧
          c.steps ≤ hsSubSteps l k ∧
          c.cycles ≤ hsSubCycles l k ∧
          c.blocks = hsSubBlocks l k p lf ∧
          c.calls = hsSubCalls l k p lf) := by
  have hh10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hN_eq : htN l = 2 ^ htH l := htN_eq_pow l
  have hlf1024 : lf < 1024 := lt_of_lt_of_le hlf (Nat.pow_le_pow_right (by decide) hh10)
  have hL23 : htL l ≤ 23 := htL_le_23 l
  have hwb_le : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  have hab_ge : 141 ≤ htAuthBase l := by fin_cases l <;> decide
  have hab_le : htAuthBase l + htH l ≤ 178 := by fin_cases l <;> decide
  intro k; induction k with
  | zero =>
    intro hk p hp s hpc hsp h8 h9 h18 h19 h20 h21 h27 hsk hro hauth0 hwdig
    have hp_ltN : p < 2 ^ htH l := by simpa using hp
    have hp1024 : p < 1024 := lt_of_lt_of_le hp_ltN (Nat.pow_le_pow_right (by decide) hh10)
    have hlf_xor_lt : lf ^^^ 1 < 1024 := Nat.xor_lt_two_pow (n := 10) hlf1024 (by decide)
    have hxor1 : BitVec.ofNat 64 lf ^^^ 1#64 = BitVec.ofNat 64 (lf ^^^ 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt (by omega)]
    have h20' : s.getReg .x20 = BitVec.ofNat 64 p := by simpa using h20
    have hstChk := symRun_reloc hsSymLfChk hsIndepLfChk (hsSub 105 2 hsBlkLfChk rfl (by decide)) s hpc
      (by simp [Result.obligs, hsSymLfChk.res, Oblig.all])
    set s1 := hsSymLfChk.res.st.toState s (hsSymLfChk.res.pc.eval s + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 105)) - 0x1000#64)) with hs1
    have hregChk : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
    have hmemChk : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hsMemNilLfChk s _
    unfold htSubtreeIdeal
    by_cases hpx : p = lf ^^^ 1
    · -- Reuse `ADDR_AUTH0` (`[94..99]` + `[109..110]`), ZERO hash queries
      rw [if_pos hpx]
      have hneF : (BitVec.ofNat 64 p != BitVec.ofNat 64 (lf ^^^ 1)) = false := by simp [hpx]
      have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 107) := by
        rw [hs1, SymState.toState_pc]; simp only [hsSymLfChk.res, E.eval, BinOp.eval, CmpOp.eval, h18, h20', hxor1, hneF, Bool.false_eq_true, ↓reduceIte]; decide
      have hstRe := symRun_reloc hsSymLfReuse hsIndepLfReuse (hsSub 107 6 hsBlkLfReuse rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, hsSymLfReuse.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s2 := hsSymLfReuse.res.st.toState s1 (hsSymLfReuse.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 107)) - 0x1000#64)) with hs2
      have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 122) := by rw [hs2, SymState.toState_pc]; simp only [hsSymLfReuse.res, E.eval]; decide
      have hregRe : RegsPreserved [.x5, .x22, .x23, .x24] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmemRe : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilLfReuse s1 _
      have hstSI := symRun_reloc hsSymStInit hsIndepStInit (hsSub 122 2 hsBlkStInit rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, hsSymStInit.res, Oblig.all])
      set t := hsSymStInit.res.st.toState s2 (hsSymStInit.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 122)) - 0x1000#64)) with ht
      have ht_pc : t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124) := by rw [ht, SymState.toState_pc]; simp only [hsSymStInit.res, E.eval]; decide
      have hregSI : RegsPreserved [.x25, .x26] s2 t := SymState.regsPreserved (by decide) s2 _
      have hmemSI : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemNilStInit s2 _
      have hne_lf : p ≠ lf := fun heq => nat_ne_xor_one lf (heq.symm.trans hpx)
      refine (SimRun.of_steps_val ({ node := auth0, wots := fun _ => zeroNodeC, auth := fun _ => zeroNodeM } : HtSubRes l)
        ((hstChk.trans hstRe).trans hstSI)).conseq
        (by simp only [hsSymLfChk.res, hsSymLfReuse.res, hsSymStInit.res, hsSubSteps, Nat.pow_zero, Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; omega) ?_
      rintro t' res' c0 ⟨rfl, rfl, rfl⟩ _
      refine ⟨ht_pc,
        (hregSI .x2 (by decide)).trans ((hregRe .x2 (by decide)).trans ((hregChk .x2 (by decide)).trans hsp)),
        by rw [hregSI .x20 (by decide), hregRe .x20 (by decide), hregChk .x20 (by decide), h20']; simp,
        by rw [hregSI .x22 (by decide), hs2, SymState.toState_getReg]
           simp only [hsSymLfReuse.res, RegFile.get, E.eval, Addr.eval, hmemChk, show (0x1a00#64 : Word) = ADDR_AUTH0 from rfl, BitVec.add_zero, hauth0.1],
        by rw [hregSI .x23 (by decide), hs2, SymState.toState_getReg]
           simp only [hsSymLfReuse.res, RegFile.get, E.eval, Addr.eval, hmemChk, show (0x1a08#64 : Word) = ADDR_AUTH0 + 8#64 from rfl, hauth0.2.1],
        by rw [hregSI .x24 (by decide), hs2, SymState.toState_getReg]
           simp only [hsSymLfReuse.res, RegFile.get, E.eval, Addr.eval, hmemChk, show (0x1a10#64 : Word) = ADDR_AUTH0 + 16#64 from rfl, hauth0.2.2],
        by rw [ht, SymState.toState_getReg]; simp [hsSymStInit.res, RegFile.get, E.eval],
        by rw [ht, SymState.toState_getReg]; simp [hsSymStInit.res, RegFile.get, E.eval, hregRe .x20 (by decide), hregChk .x20 (by decide), h20'],
        fun hlo hhi => absurd (by simp at hlo hhi; omega : p = lf) hne_lf,
        fun r hr => by
          rw [hregSI r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregRe r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregChk r (fun hm => hr (reg_mem_of_subset rfl hm))],
        fun a _ => by rw [hmemSI, hmemRe, hmemChk],
        by simp only [hsSymLfChk.res, hsSymLfReuse.res, hsSymStInit.res, hsSubSteps]; omega,
        by simp only [hsSymLfChk.res, hsSymLfReuse.res, hsSymStInit.res, hsSubCycles]; omega,
        by simp [hsSubBlocks, hpx],
        by simp [hsSubCalls, hpx]⟩
    · -- Call `wots_leaf_sign(l, p, ta, p == lf)` (`[100..108]` + `[109..110]`)
      rw [if_neg hpx]
      have hneT : (BitVec.ofNat 64 p != BitVec.ofNat 64 (lf ^^^ 1)) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; apply hpx
        have := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      have hs1_pc : s1.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 113) := by
        rw [hs1, SymState.toState_pc]; simp only [hsSymLfChk.res, E.eval, BinOp.eval, CmpOp.eval, h18, h20', hxor1, hneT, ↓reduceIte]; decide
      have hstCall := symRun_reloc hsSymLfCall hsIndepLfCall (hsSub 113 5 hsBlkLfCall rfl (by decide)) s1 hs1_pc
        (by simp [Result.obligs, hsSymLfCall.res, Oblig.all])
      set s2 := hsSymLfCall.res.st.toState s1 (hsSymLfCall.res.pc.eval s1 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 113)) - 0x1000#64)) with hs2
      have hs2_pc : s2.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 118) := by rw [hs2, SymState.toState_pc]; simp only [hsSymLfCall.res, E.eval]; decide
      have hregCall : RegsPreserved [.x10, .x11, .x12, .x13] s1 s2 := SymState.regsPreserved (by decide) s1 _
      have hmemCall : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hsMemNilLfCall s1 _
      have hfjWL : fetch signImage s2 = some (.base (.JAL .x1 (-1416#21))) := by
        rw [CodeAt.fetch_at codeAt_SG_ht_sign 118 0xa79ff0ef#32 rfl s2 hs2_pc]; rfl
      have hstJWL := Steps.of_jal_ra hfjWL
      set s2a := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 (-1416#21)) with hs2a
      have hwl := wotsLeafSign_spec skSeed l p hp1024 ta hta (decide (p = lf)) dig (fun _ => hdig_le) s2a
        (by change s2.pc + _ = _; rw [hs2_pc]; decide)
        (by rw [hs2a, jal_getReg_ne _ _ _ (by decide), hregCall .x2 (by decide), hregChk .x2 (by decide), hsp])
        (by rw [hs2a, jal_getReg_ne _ _ _ (by decide), hs2, SymState.toState_getReg]; simp [hsSymLfCall.res, RegFile.get, E.eval, hregChk .x8 (by decide), h8])
        (by rw [hs2a, jal_getReg_ne _ _ _ (by decide), hs2, SymState.toState_getReg]; simp [hsSymLfCall.res, RegFile.get, E.eval, hregChk .x20 (by decide), h20'])
        (by rw [hs2a, jal_getReg_ne _ _ _ (by decide), hs2, SymState.toState_getReg]; simp [hsSymLfCall.res, RegFile.get, E.eval, hregChk .x19 (by decide), h19])
        (by rw [hs2a, jal_getReg_ne _ _ _ (by decide), hs2, SymState.toState_getReg]
            simp only [hsSymLfCall.res, RegFile.get, E.eval, BinOp.eval, hregChk .x20 (by decide), hregChk .x18 (by decide), h20', h18]
            exact hs_sltiu1_sub p lf hp1024 hlf1024)
        ⟨by rw [hs2a, jal_getMem, hmemCall, hmemChk]; exact hsk.1, by rw [hs2a, jal_getMem, hmemCall, hmemChk]; exact hsk.2⟩
        (hro.of_memEqOutside (ranges := []) (fun a _ => by rw [hs2a, jal_getMem, hmemCall, hmemChk]) (fun _ h => by cases h))
        (fun _ ch => by rw [hs2a, jal_getMem, hmemCall, hmemChk]; exact hwdig ch)
      refine ((SimRun.bind_pure (fun res : NodeM × (Fin (htL l) → NodeC) =>
          ({ node := res.1, wots := if p = lf then res.2 else fun _ => zeroNodeC, auth := fun _ => zeroNodeM } : HtSubRes l))
          (SimRun.steps_then ((hstChk.trans hstCall).trans hstJWL) hwl)).then_steps_var (M := 5) ?_).conseq
        (by simp only [hsSymLfChk.res, hsSymLfCall.res, hsSubSteps]; omega) (fun _ _ _ h _ => h)
      rintro s3 res' c1 ⟨res, ⟨c1', ⟨hs3_pc, hs3_sp, hs3_10, hs3_11, hs3_12, hs3_narr, hregWL, hmemWL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩, rfl⟩ _
      have hs3_pc' : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 119) := by rw [hs3_pc, hs2a, jal_getReg_x1, hs2_pc]; decide
      have hstRet := symRun_reloc hsSymLfRet hsIndepLfRet (hsSub 119 3 hsBlkLfRet rfl (by decide)) s3 hs3_pc'
        (by simp [Result.obligs, hsSymLfRet.res, Oblig.all])
      set s4 := hsSymLfRet.res.st.toState s3 (hsSymLfRet.res.pc.eval s3 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with hs4
      have hs4_pc : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 122) := by rw [hs4, SymState.toState_pc]; simp only [hsSymLfRet.res, E.eval]; decide
      have hregRet : RegsPreserved [.x22, .x23, .x24] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemRet : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hsMemNilLfRet s3 _
      have hstSI := symRun_reloc hsSymStInit hsIndepStInit (hsSub 122 2 hsBlkStInit rfl (by decide)) s4 hs4_pc
        (by simp [Result.obligs, hsSymStInit.res, Oblig.all])
      set t := hsSymStInit.res.st.toState s4 (hsSymStInit.res.pc.eval s4 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 122)) - 0x1000#64)) with ht
      have ht_pc : t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124) := by rw [ht, SymState.toState_pc]; simp only [hsSymStInit.res, E.eval]; decide
      have hregSI : RegsPreserved [.x25, .x26] s4 t := SymState.regsPreserved (by decide) s4 _
      have hmemSI : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil hsMemNilStInit s4 _
      have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 p := by
        rw [hregWL .x20 (by decide), hs2a, jal_getReg_ne _ _ _ (by decide), hregCall .x20 (by decide), hregChk .x20 (by decide), h20']
      have hmem3t : ∀ a, t.getMem a = s3.getMem a := fun a => by rw [hmemSI, hmemRet]
      refine ⟨5, 5, t, le_rfl, Steps.of_eq (hstRet.trans hstSI) (by simp [hsSymLfRet.res, hsSymStInit.res]) (by simp [hsSymLfRet.res, hsSymStInit.res]),
        ht_pc,
        (hregSI .x2 (by decide)).trans ((hregRet .x2 (by decide)).trans hs3_sp),
        by rw [hregSI .x20 (by decide), hregRet .x20 (by decide), hs3_20]; simp,
        by rw [hregSI .x22 (by decide), hs4, SymState.toState_getReg]; simp [hsSymLfRet.res, RegFile.get, E.eval, hs3_10],
        by rw [hregSI .x23 (by decide), hs4, SymState.toState_getReg]; simp [hsSymLfRet.res, RegFile.get, E.eval, hs3_11],
        by rw [hregSI .x24 (by decide), hs4, SymState.toState_getReg]; simp [hsSymLfRet.res, RegFile.get, E.eval, hs3_12],
        by rw [ht, SymState.toState_getReg]; simp [hsSymStInit.res, RegFile.get, E.eval],
        by rw [ht, SymState.toState_getReg]; simp [hsSymStInit.res, RegFile.get, E.eval, hregRet .x20 (by decide), hs3_20],
        fun hlo hhi => by
          have hpl : p = lf := by simp at hlo hhi; omega
          refine ⟨fun ch => ?_, fun _ hj => by omega⟩
          rw [if_pos hpl]
          have hn := hs3_narr (decide_eq_true hpl) ch
          exact ⟨(hmem3t _).trans hn.1, (hmem3t _).trans hn.2.1, (hmem3t _).trans hn.2.2⟩,
        fun r hr => by
          rw [hregSI r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregRet r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hs2a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregCall r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregChk r (fun hm => hr (reg_mem_of_subset rfl hm))],
        fun a ha => by
          rw [hmem3t a, hmemWL a (fun rng hrng => by
            unfold wotsLeafSignMemRanges wotsLeafSignMemRangesAt at hrng; rw [show (HS_SP_FRAME - 0x70#64 : Word) = WL_SP_FRAME by decide] at hrng; unfold hsSubWorkRanges at ha
            by_cases hpl : p = lf
            · have hin : p * 2 ^ 0 ≤ lf ∧ lf < (p + 1) * 2 ^ 0 := by simp; omega
              simp only [hpl, decide_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
              simp only [hin, ↓reduceIte, List.cons_append, List.nil_append] at ha
              rcases hrng with rfl | rfl | rfl | rfl
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · exact ha _ (by simp)
            · have hnin : ¬ (p * 2 ^ 0 ≤ lf ∧ lf < (p + 1) * 2 ^ 0) := by simp; omega
              simp only [hpl, decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
              simp only [hnin, ↓reduceIte, List.nil_append] at ha
              rcases hrng with rfl | rfl | rfl
              · exact ha _ (by simp)
              · exact ha _ (by simp)
              · exact ha _ (by simp)),
            hs2a, jal_getMem, hmemCall a, hmemChk a],
        by rw [hc1_eq]; simp only [ExecCost.add, hsSymLfChk.res, hsSymLfCall.res, hsSubSteps] at hc1_st ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hsSymLfChk.res, hsSymLfCall.res, hsSubCycles] at hc1_cyc ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk, hsSubBlocks, Nat.pow_zero, Nat.mul_one, show ¬ (p ≤ lf ^^^ 1 ∧ lf ^^^ 1 < p + 1) by omega, ↓reduceIte]; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_cal, hsSubCalls, Nat.pow_zero, Nat.mul_one, show ¬ (p ≤ lf ^^^ 1 ∧ lf ^^^ 1 < p + 1) by omega, ↓reduceIte]; omega⟩
  | succ k ih =>
    intro hk p hp s hpc hsp h8 h9 h18 h19 h20 h21 h27 hsk hro hauth0 hwdig
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h2p_lt : 2 * p < 2 ^ (htH l - k) := by
      have h1 : 2 ^ (htH l - k) = 2 * 2 ^ (htH l - (k + 1)) := by
        have : htH l - k = (htH l - (k + 1)) + 1 := by omega
        rw [this]; ring
      omega
    have h2p1_lt : 2 * p + 1 < 2 ^ (htH l - k) := by
      have h1 : 2 ^ (htH l - k) = 2 * 2 ^ (htH l - (k + 1)) := by
        have : htH l - k = (htH l - (k + 1)) + 1 := by omega
        rw [this]; ring
      omega
    have hp1024 : p < 1024 :=
      lt_of_lt_of_le hp (show 2 ^ (htH l - (k + 1)) ≤ 2 ^ 10 from Nat.pow_le_pow_right (by decide) (by omega))
    have h2p_pow : (2 * p) * 2 ^ k = p * 2 ^ (k + 1) := by rw [hpow]; ring
    have hL := ih (by omega) (2 * p) h2p_lt s hpc hsp h8 h9 h18 h19 (by rw [h2p_pow]; exact h20) h21 h27 hsk hro hauth0 hwdig
    unfold htSubtreeIdeal
    have hstep : SimRun signImage s
        (htSubtreeIdeal skSeed l lf ta auth0 dig k (2 * p) >>= fun rL =>
          htSubtreeIdeal skSeed l lf ta auth0 dig k (2 * p + 1) >>= fun rR =>
          qQuery (reqXmssNode l.val (k + 1) p ta rL.node rR.node) >>= fun ans =>
          let inL := decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k)
          pure ({
            node := loNodeM ans
            wots := if inL then rL.wots else rR.wots
            auth := fun j =>
              if j.val = k then
                let sib := if inL then rR.node else rL.node
                if k = 0 then carryClear l sib else sib
              else
                if inL then rL.auth j else rR.auth j
          } : HtSubRes l))
        (hsSubSteps l k + (hsSubSteps l k + 120))
        (fun t res c =>
          t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124) ∧
          t.getReg .x2 = HS_SP_FRAME ∧
          t.getReg .x20 = BitVec.ofNat 64 ((p + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x22 = res.node.1 ∧
          t.getReg .x23 = res.node.2.1.zeroExtend 64 ∧
          t.getReg .x24 = quint64 res.node.2.2 ∧
          t.getReg .x25 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x26 = BitVec.ofNat 64 p ∧
          (p * 2 ^ (k + 1) ≤ lf → lf < (p + 1) * 2 ^ (k + 1) →
            (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (res.wots ch)) ∧
            (∀ j : Fin (htH l), j.val < k + 1 → NarrNodeM t (htAuthBase l + j.val) (res.auth j))) ∧
          RegsPreserved hsSubClob s t ∧
          MemEqOutside (hsSubWorkRanges l (k + 1) p lf) s t ∧
          c.steps ≤ hsSubSteps l (k + 1) ∧
          c.cycles ≤ hsSubCycles l (k + 1) ∧
          c.blocks = hsSubBlocks l (k + 1) p lf ∧
          c.calls = hsSubCalls l (k + 1) p lf) :=
      SimRun.bind_flat hL (m₂ := hsSubSteps l k + 120) (fun s1 rL c1 hP1 _ => by
        obtain ⟨hs1_pc, hs1_sp, hs1_20, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_in, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
        have hdisj1 := hsSubWorkRanges_disj l k (2 * p) lf (by omega)
        have hro1 : RodataAt s1 := hro.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).2.1)
        -- 1. Auth tap for left child `(k, 2 * p)`
        obtain ⟨stAL, cycAL, s2, hstAL_le, hcycAL_le, hstAL, hs2_pc, hs2_authL, hregAL, hmemAL⟩ :=
          hs_auth_tap_spec l lf k (2 * p) hlf (by omega) h2p_lt rL.node s1 hs1_pc
            ((hreg1 .x9 (by decide)).trans h9) ((hreg1 .x18 (by decide)).trans h18)
            hs1_22 hs1_23 hs1_24 hs1_25 hs1_26 hro1
        -- 2. Parity check `[127..128]` (even -> `[129]`) + push `rL.node` to `MSTACK[k]` (`[129..136]`) + `[175..176]` next leaf
        have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (2 * p) := (hregAL .x26 (by decide)).trans hs1_26
        have hstParL := symRun_reloc hsSymParChk hsIndepParChk (hsSub 140 2 hsBlkParChk rfl (by decide)) s2 hs2_pc
          (by simp [Result.obligs, hsSymParChk.res, Oblig.all])
        set s2a := hsSymParChk.res.st.toState s2 (hsSymParChk.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs2a
        have heven : (BitVec.ofNat 64 (2 * p) &&& 1#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_toNat _ 1 (by decide),
            bv_ofNat_toNat_of_lt (by omega)]; simp
        have hs2a_pc : s2a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 142) := by
          rw [hs2a, SymState.toState_pc]; simp only [hsSymParChk.res, E.eval, BinOp.eval, CmpOp.eval, hs2_26, heven]; decide
        have hregParL : RegsPreserved [.x5] s2 s2a := SymState.regsPreserved (by decide) s2 _
        have hmemParL : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemNilParChk s2 _
        have hs2a_25 : s2a.getReg .x25 = BitVec.ofNat 64 k := (hregParL .x25 (by decide)).trans ((hregAL .x25 (by decide)).trans hs1_25)
        have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
        have hm0 := hs_mstack_addr_fold k (by omega) 0 (by decide); simp only [Nat.add_zero] at hm0
        have hm8 := hs_mstack_addr_fold k (by omega) 8 (by decide)
        have hm16 := hs_mstack_addr_fold k (by omega) 16 (by decide)
        have hstPush := symRun_reloc hsSymPush hsIndepPush (hsSub 142 8 hsBlkPush rfl (by decide)) s2a hs2a_pc
          (by simp only [Result.obligs, hsSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s3 := hsSymPush.res.st.toState s2a (hsSymPush.res.pc.eval s2a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 142)) - 0x1000#64)) with hs3
        have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hs3, SymState.toState_pc]; simp only [hsSymPush.res, E.eval]; decide
        have hregPush : RegsPreserved [.x5, .x6] s2a s3 := SymState.regsPreserved (by decide) s2a _
        have hmemPush : MemEqOutside [(ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * (k + 1))] s2a s3 := by
          rw [hs3]; apply SymState.memEqOutside s2a _
          intro kv hkv a ha; have h0 := ha (ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * (k + 1)) (by simp)
          simp only [hsSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;>
            (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero] at heq
             have hto := congrArg BitVec.toNat heq; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
        have hms3 : MStackSlot s3 k rL.node := by
          have hne08 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 8) := by
            intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
          have hne016 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
            intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
          have hne816 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 8) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
            intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
          have h22a : s2a.getReg .x22 = rL.node.1 := (hregParL .x22 (by decide)).trans ((hregAL .x22 (by decide)).trans hs1_22)
          have h23a : s2a.getReg .x23 = rL.node.2.1.zeroExtend 64 := (hregParL .x23 (by decide)).trans ((hregAL .x23 (by decide)).trans hs1_23)
          have h24a : s2a.getReg .x24 = quint64 rL.node.2.2 := (hregParL .x24 (by decide)).trans ((hregAL .x24 (by decide)).trans hs1_24)
          refine ⟨?_, ?_, ?_⟩
          · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, h22a]
          · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, if_neg hne816, ↓reduceIte, h23a]
          · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, ↓reduceIte, h24a]
        have hstNext := symRun_reloc hsSymLfNext hsIndepLfNext (hsSub 188 2 hsBlkLfNext rfl (by decide)) s3 hs3_pc
          (by simp [Result.obligs, hsSymLfNext.res, Oblig.all])
        set s4 := hsSymLfNext.res.st.toState s3 (hsSymLfNext.res.pc.eval s3 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with hs4
        have hregNext : RegsPreserved [.x20] s3 s4 := SymState.regsPreserved (by decide) s3 _
        have hmemNext : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hsMemNilLfNext s3 _
        have h2k_pos : 1 ≤ (2 * p + 1) * 2 ^ k := Nat.mul_pos (by omega) (by positivity)
        have hnext_lt : (2 * p + 1) * 2 ^ k < htN l := by
          rw [hN_eq]; calc (2 * p + 1) * 2 ^ k < (2 ^ (htH l - k)) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h2p1_lt (by positivity)
            _ = 2 ^ htH l := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hadd1 : BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) + 1#64 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) := by
          rw [bv_ofNat_add, Nat.sub_add_cancel h2k_pos]
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) :=
          (hregPush .x20 (by decide)).trans ((hregParL .x20 (by decide)).trans ((hregAL .x20 (by decide)).trans hs1_20))
        have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (htN l) :=
          (hregPush .x21 (by decide)).trans ((hregParL .x21 (by decide)).trans ((hregAL .x21 (by decide)).trans ((hreg1 .x21 (by decide)).trans h21)))
        have hN1024 : htN l ≤ 1024 := by fin_cases l <;> decide
        have hultT : (BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k)).ult (BitVec.ofNat 64 (htN l)) = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega)]
          simp [hnext_lt]
        have hs4_pc : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 105) := by
          rw [hs4, SymState.toState_pc]; simp only [hsSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_20, hs3_21, hadd1, hultT, ↓reduceIte]; decide
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) := by
          rw [hs4, SymState.toState_getReg]; simp only [hsSymLfNext.res, RegFile.get, E.eval, BinOp.eval, hs3_20, hadd1]
        have hreg04 : RegsPreserved hsSubClob s s4 := fun r hr => by
          rw [hregNext r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPush r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregParL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregAL r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg1 r hr]
        have hmem14 : MemEqOutside ((if 2 * p = (lf / 2 ^ k) ^^^ 1 then
            [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] else []) ++
            [(ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * (k + 1))]) s1 s4 := fun a ha => by
          have hM := ha (ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * (k + 1)) (by cases decide (2 * p = (lf / 2 ^ k) ^^^ 1) <;> simp)
          rw [hmemNext a, hmemPush a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hM),
            hmemParL a, hmemAL a (fun rng hrng => ha rng (List.mem_append_left _ hrng))]
        have hdisj14 : ∀ rng ∈ ((if 2 * p = (lf / 2 ^ k) ^^^ 1 then
            [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] else []) ++
            [(ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * (k + 1))]),
            16 ≤ rng.1 ∧ rng.2 ≤ RODATA_LO ∧ (rng.2 ≤ 0x1500 ∨ 0x1600 ≤ rng.1) ∧
            (rng.2 ≤ ADDR_AUTH0.toNat ∨ ADDR_AUTH0.toNat + 32 ≤ rng.1) := by
          intro rng hrng; by_cases hm : 2 * p = (lf / 2 ^ k) ^^^ 1
          · rw [if_pos hm] at hrng
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
            rcases hrng with rfl | rfl <;> (simp only [ADDR_NARR, ADDR_AUTH0, ADDR_MSTACK, RODATA_LO, BitVec.toNat_ofNat]; omega)
          · rw [if_neg hm] at hrng
            simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng
            simp only [ADDR_AUTH0, ADDR_MSTACK, RODATA_LO, BitVec.toNat_ofNat]; omega
        -- 3. Right child subtree `ht_subtree_spec(k, 2 * p + 1)`
        have hR := ih (by omega) (2 * p + 1) h2p1_lt s4 hs4_pc
          ((hreg04 .x2 (by decide)).trans hsp) ((hreg04 .x8 (by decide)).trans h8)
          ((hreg04 .x9 (by decide)).trans h9) ((hreg04 .x18 (by decide)).trans h18)
          ((hreg04 .x19 (by decide)).trans h19) hs4_20 ((hreg04 .x21 (by decide)).trans h21)
          ((hreg04 .x27 (by decide)).trans h27)
          ((hsk.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).1)).of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).1))
          (hro1.of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.1))
          ((hauth0.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).2.2.2.1)).of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.2.2))
          (fun ch => by
            have hch := ch.isLt
            rw [hmem14 _ (fun rng hrng => by have h2 := (hdisj14 rng hrng).2.2.1; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
              hmem1 _ (fun rng hrng => by have h2 := (hdisj1 rng hrng).2.2.1; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
            exact hwdig ch)
        have hstMid := ((hstAL.trans hstParL).trans hstPush).trans hstNext
        refine (SimRun.bind_flat (SimRun.steps_then hstMid hR) (m₂ := 80) (fun s5 rR c2 hP2 _ => by
          obtain ⟨c2', ⟨hs5_pc, hs5_sp, hs5_20, hs5_22, hs5_23, hs5_24, hs5_25, hs5_26, hs5_in, hreg5, hmem5, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
          have hdisj5 := hsSubWorkRanges_disj l k (2 * p + 1) lf (by omega)
          have hro5 : RodataAt s5 := (hro1.of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.1)).of_memEqOutside hmem5 (fun rng hrng => (hdisj5 rng hrng).2.1)
          -- 4. Auth tap for right child `(k, 2 * p + 1)`
          obtain ⟨stAR, cycAR, s6, hstAR_le, hcycAR_le, hstAR, hs6_pc, hs6_authR, hregAR, hmemAR⟩ :=
            hs_auth_tap_spec l lf k (2 * p + 1) hlf (by omega) h2p1_lt rR.node s5 hs5_pc
              ((hreg5 .x9 (by decide)).trans ((hreg04 .x9 (by decide)).trans h9))
              ((hreg5 .x18 (by decide)).trans ((hreg04 .x18 (by decide)).trans h18))
              hs5_22 hs5_23 hs5_24 hs5_25 hs5_26 hro5
          -- 5. Parity check `[127..128]` (odd -> `[137]`) + `[137..155]` pop `MSTACK[k]` + `[156]` JAL `hash_merge_m`
          have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 (2 * p + 1) := (hregAR .x26 (by decide)).trans hs5_26
          have hstParR := symRun_reloc hsSymParChk hsIndepParChk (hsSub 140 2 hsBlkParChk rfl (by decide)) s6 hs6_pc
            (by simp [Result.obligs, hsSymParChk.res, Oblig.all])
          set s6a := hsSymParChk.res.st.toState s6 (hsSymParChk.res.pc.eval s6 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs6a
          have hodd : (BitVec.ofNat 64 (2 * p + 1) &&& 1#64) = 1#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_toNat _ 1 (by decide),
              bv_ofNat_toNat_of_lt (by omega)]; simp
          have hs6a_pc : s6a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 150) := by
            rw [hs6a, SymState.toState_pc]; simp only [hsSymParChk.res, E.eval, BinOp.eval, CmpOp.eval, hs6_26, hodd]; decide
          have hregParR : RegsPreserved [.x5] s6 s6a := SymState.regsPreserved (by decide) s6 _
          have hmemParR : ∀ a, s6a.getMem a = s6.getMem a := SymState.memEq_of_nil hsMemNilParChk s6 _
          have hs6a_25 : s6a.getReg .x25 = BitVec.ofNat 64 k := (hregParR .x25 (by decide)).trans ((hregAR .x25 (by decide)).trans hs5_25)
          have hstMP := symRun_reloc hsSymMergePre hsIndepMergePre (hsSub 150 19 hsBlkMergePre rfl (by decide)) s6a hs6a_pc
            (by simp only [Result.obligs, hsSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                  hs6a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero]
                refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
          set s7 := hsSymMergePre.res.st.toState s6a (hsSymMergePre.res.pc.eval s6a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 150)) - 0x1000#64)) with hs7
          have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 169) := by rw [hs7, SymState.toState_pc]; simp only [hsSymMergePre.res, E.eval]; decide
          have hregMP : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x26] s6a s7 :=
            SymState.regsPreserved (by decide) s6a _
          have hmemMP : ∀ a, s7.getMem a = s6a.getMem a := SymState.memEq_of_nil hsMemNilMergePre s6a _
          have hms6a : MStackSlot s6a k rL.node := by
            have hms4 : MStackSlot s4 k rL.node := ⟨(hmemNext _).trans hms3.1, (hmemNext _).trans hms3.2.1, (hmemNext _).trans hms3.2.2⟩
            have hms5 : MStackSlot s5 k rL.node := mstack_of_memEqOutside hms4 hmem5 (by omega)
              (fun rng hrng => by rcases (hdisj5 rng hrng).2.2.2.2 with h1' | h2'; exact Or.inl h1'; exact Or.inr (by omega))
            have hms6 : MStackSlot s6 k rL.node := mstack_of_memEqOutside hms5 hmemAR (by omega) (fun rng hrng => by
              by_cases hm : 2 * p + 1 = (lf / 2 ^ k) ^^^ 1
              · rw [if_pos hm] at hrng; simp only [List.mem_singleton] at hrng; subst hrng
                right; simp only [ADDR_NARR, ADDR_MSTACK, BitVec.toNat_ofNat]; omega
              · rw [if_neg hm] at hrng; simp only [List.not_mem_nil] at hrng)
            exact ⟨(hmemParR _).trans hms6.1, (hmemParR _).trans hms6.2.1, (hmemParR _).trans hms6.2.2⟩
          have hfjM : fetch signImage s7 = some (.base (.JAL .x1 (-5988#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_ht_sign 169 0x89dfe0ef#32 rfl s7 hs7_pc]; rfl
          have hstJM := Steps.of_jal_ra hfjM
          set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-5988#21)) with hs7a
          have hshr1 : BitVec.ofNat 64 (2 * p + 1) >>> 1 = BitVec.ofNat 64 p := by
            apply BitVec.eq_of_toNat_eq
            rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
          have haddk : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
          have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s7a (by change s7.pc + _ = _; rw [hs7_pc]; decide)
            (w0XmssNode l.val (k + 1) p) ta rL.node rR.node
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                  (hregParR .x8 (by decide)).trans ((hregAR .x8 (by decide)).trans ((hreg5 .x8 (by decide)).trans ((hreg04 .x8 (by decide)).trans h8))),
                  hs6a_25, (hregParR .x26 (by decide)).trans hs6_26,
                  show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1, haddk,
                  show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
                  show (16#64 : Word).toNat % 64 = 16 from rfl]
                exact w0XmssNode_rv64 l.val (k + 1) p l.isLt (by omega) hp1024)
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp [hsSymMergePre.res, RegFile.get, E.eval,
                  (hregParR .x19 (by decide)).trans ((hregAR .x19 (by decide)).trans ((hreg5 .x19 (by decide)).trans ((hreg04 .x19 (by decide)).trans h19)))])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm0, BitVec.add_zero, hms6a.1])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm8, hms6a.2.1])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm16, hms6a.2.2])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x22 (by decide)).trans ((hregAR .x22 (by decide)).trans hs5_22)])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x23 (by decide)).trans ((hregAR .x23 (by decide)).trans hs5_23)])
            (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
                simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x24 (by decide)).trans ((hregAR .x24 (by decide)).trans hs5_24)])
          -- 6. `[157]` `beq s9, s11` (not taken since `k + 1 < htH l`) -> `[158]` JAL `hout_nodem` -> `[159..162]` jump to `[111]`
          refine ((SimRun.bind_pure (fun ans : BitVec 256 =>
              let inL := decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k)
              ({ node := loNodeM ans,
                 wots := if inL then rL.wots else rR.wots,
                 auth := fun j =>
                   if j.val = k then
                     let sib := if inL then rR.node else rL.node
                     if k = 0 then carryClear l sib else sib
                   else if inL then rL.auth j else rR.auth j } : HtSubRes l))
              (SimRun.steps_then (((hstAR.trans hstParR).trans hstMP).trans hstJM) hhm)).then_steps_var (M := 20) ?_).conseq
            (by simp only [hsSymParChk.res, hsSymMergePre.res]; omega) (fun _ _ _ h _ => h)
          rintro s8 res' c3 ⟨ans, ⟨c3', ⟨hs8_pc, hm0', hm8', hm16', hm24', hregHM, hmemHM, rfl⟩, _, hc3_eq⟩, rfl⟩ _
          have hs8_pc' : s8.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 170) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc]; decide
          have hs7_25 : s7.getReg .x25 = BitVec.ofNat 64 (k + 1) := by
            rw [hs7, SymState.toState_getReg]; simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs6a_25, haddk]
          have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 p := by
            rw [hs7, SymState.toState_getReg]; simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, (hregParR .x26 (by decide)).trans hs6_26,
              show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1]
          have hs8_25 : s8.getReg .x25 = BitVec.ofNat 64 (k + 1) := by
            rw [hregHM .x25 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hs7_25]
          have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (htH l) := by
            rw [hregHM .x27 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregMP .x27 (by decide),
              hregParR .x27 (by decide), hregAR .x27 (by decide), hreg5 .x27 (by decide), hreg04 .x27 (by decide), h27]
          have hstRC := symRun_reloc hsSymRootChk hsIndepRootChk (hsSub 170 1 hsBlkRootChk rfl (by decide)) s8 hs8_pc'
            (by simp [Result.obligs, hsSymRootChk.res, Oblig.all])
          set s8a := hsSymRootChk.res.st.toState s8 (hsSymRootChk.res.pc.eval s8 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with hs8a
          have hne_ht : (BitVec.ofNat 64 (k + 1) == BitVec.ofNat 64 (htH l)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
          have hs8a_pc : s8a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 171) := by
            rw [hs8a, SymState.toState_pc]; simp only [hsSymRootChk.res, E.eval, CmpOp.eval, hs8_25, hs8_27, hne_ht, Bool.false_eq_true, ↓reduceIte]; decide
          have hregRC : ∀ r, s8a.getReg r = s8.getReg r := fun r => by rw [hs8a, SymState.toState_getReg]; cases r <;> rfl
          have hmemRC : ∀ a, s8a.getMem a = s8.getMem a := SymState.memEq_of_nil hsMemNilRootChk s8 _
          have hfjH : fetch signImage s8a = some (.base (.JAL .x1 (-6100#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_ht_sign 171 0x82dfe0ef#32 rfl s8a hs8a_pc]; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s8b := (s8a.setReg .x1 (s8a.pc + 4#64)).setPC (s8a.pc + signExtend21 (-6100#21)) with hs8b
          obtain ⟨s9, hstH, hs9_pc, hs9_10, hs9_11, hs9_12, hregH, hmemH⟩ :=
            houtNodeM_spec codeAt_SG_hout_nodem s8b (by change s8a.pc + _ = _; rw [hs8a_pc]; decide) ans
              (by rw [hs8b, jal_getMem, hmemRC]; exact hm0') (by rw [hs8b, jal_getMem, hmemRC]; exact hm8')
              (by rw [hs8b, jal_getMem, hmemRC]; exact hm16') (by rw [hs8b, jal_getMem, hmemRC]; exact hm24')
          have hs9_pc' : s9.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 172) := by rw [hs9_pc, hs8b, jal_getReg_x1, hs8a_pc]; decide
          have hstCont := symRun_reloc hsSymMergeCont hsIndepMergeCont (hsSub 172 4 hsBlkMergeCont rfl (by decide)) s9 hs9_pc'
            (by simp [Result.obligs, hsSymMergeCont.res, Oblig.all])
          set t := hsSymMergeCont.res.st.toState s9 (hsSymMergeCont.res.pc.eval s9 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 172)) - 0x1000#64)) with ht
          have ht_pc : t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 124) := by rw [ht, SymState.toState_pc]; simp only [hsSymMergeCont.res, E.eval]; decide
          have hregCont : RegsPreserved [.x22, .x23, .x24] s9 t := SymState.regsPreserved (by decide) s9 _
          have hmemCont : ∀ a, t.getMem a = s9.getMem a := SymState.memEq_of_nil hsMemNilMergeCont s9 _
          have hmem6t : MemEqOutside hashBufRange s6 t := fun a ha => by
            rw [hmemCont a, hmemH a, hs8b, jal_getMem, hmemRC a, hmemHM a ha, hs7a, jal_getMem, hmemMP a, hmemParR a]
          have hmem5t : MemEqOutside ((if 2 * p + 1 = (lf / 2 ^ k) ^^^ 1 then
              [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1))] else []) ++
              [(0x1000, 0x1060)]) s5 t := fun a ha => by
            have hH := ha (0x1000, 0x1060) (by cases decide (2 * p + 1 = (lf / 2 ^ k) ^^^ 1) <;> simp)
            rw [hmem6t a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
              hmemAR a (fun rng hrng => ha rng (List.mem_append_left _ hrng))]
          have hreg5t : RegsPreserved hsSubClob s5 t := fun r hr => by
            rw [hregCont r (fun hm => hr (reg_mem_of_subset rfl hm)), hregH r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hs8b, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)), hregRC,
              hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
              hregMP r (fun hm => hr (reg_mem_of_subset rfl hm)), hregParR r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregAR r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hmul_eq : (2 * p + 1 + 1) * 2 ^ k = (p + 1) * 2 ^ (k + 1) := by rw [hpow]; ring
          have hle_L : (2 * p) * 2 ^ k + 2 ^ k = (2 * p + 1) * 2 ^ k := by ring
          have hle_R : (2 * p + 1) * 2 ^ k + 2 ^ k = (2 * p + 1 + 1) * 2 ^ k := by ring
          have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
          -- Indicator decomposition for `lf` and `lf ^^^ 1` across left (`2 * p`) and right (`2 * p + 1`) halves
          have hind_x : (if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0) +
              (if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0) =
              if p * 2 ^ (k + 1) ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ (k + 1) then 1 else 0 := by
            rw [← h2p_pow, ← hmul_eq]; split_ifs <;> omega
          refine ⟨16, 19, t, by decide,
            Steps.of_eq (((hstRC.trans hstJH).trans hstH).trans hstCont) (by simp [hsSymRootChk.res, hsSymMergeCont.res]) (by simp [hsSymRootChk.res, hsSymMergeCont.res]),
            ht_pc,
            (hreg5t .x2 (by decide)).trans hs5_sp,
            by rw [hregCont .x20 (by decide), hregH .x20 (by decide), hs8b, jal_getReg_ne _ _ _ (by decide), hregRC,
                 hregHM .x20 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregMP .x20 (by decide),
                 hregParR .x20 (by decide), hregAR .x20 (by decide), hs5_20, hmul_eq],
            by rw [ht, SymState.toState_getReg]; simp [hsSymMergeCont.res, RegFile.get, E.eval, hs9_10],
            by rw [ht, SymState.toState_getReg]; simp [hsSymMergeCont.res, RegFile.get, E.eval, hs9_11],
            by rw [ht, SymState.toState_getReg]; simp [hsSymMergeCont.res, RegFile.get, E.eval, hs9_12],
            by rw [hregCont .x25 (by decide), hregH .x25 (by decide), hs8b, jal_getReg_ne _ _ _ (by decide), hregRC, hs8_25],
            by rw [hregCont .x26 (by decide), hregH .x26 (by decide), hs8b, jal_getReg_ne _ _ _ (by decide), hregRC,
                 hregHM .x26 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hs7_26],
            ?_, fun r hr => (hreg5t r hr).trans ((hreg5 r hr).trans (hreg04 r hr)), ?_,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymParChk.res, hsSymPush.res, hsSymLfNext.res, hsSymMergePre.res, hsSubSteps] at hc1_st hc2_st ⊢
               rw [hpow]
               have hm : 2 * 2 ^ k * (wotsLeafSteps l + 25) = 2 ^ k * (wotsLeafSteps l + 25) + 2 ^ k * (wotsLeafSteps l + 25) := by ring
               have hsub : 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 := by omega
               rw [hm, hsub]; omega,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymParChk.res, hsSymPush.res, hsSymLfNext.res, hsSymMergePre.res, hsSubCycles] at hc1_cyc hc2_cyc ⊢
               rw [hpow]
               have hm : 2 * 2 ^ k * (wotsLeafCycles l + 25) = 2 ^ k * (wotsLeafCycles l + 25) + 2 ^ k * (wotsLeafCycles l + 25) := by ring
               have hsub : 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 := by omega
               have hm2 : (2 * (2 ^ k - 1) + 1) * (120 + ORACLE_QUERY_RISCV_CYCLES) =
                   (2 ^ k - 1) * (120 + ORACLE_QUERY_RISCV_CYCLES) + (2 ^ k - 1) * (120 + ORACLE_QUERY_RISCV_CYCLES) + (120 + ORACLE_QUERY_RISCV_CYCLES) := by ring
               rw [hm, hsub, hm2]; omega,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, hsSubBlocks]
               have hsub_eq : (2 ^ k - (if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0)) +
                 (2 ^ k - (if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0)) =
                 2 ^ (k + 1) - (if p * 2 ^ (k + 1) ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ (k + 1) then 1 else 0) := by
                   have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [hpow]; ring
                   set a := if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0
                   set b := if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0
                   set c := if p * 2 ^ (k + 1) ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ (k + 1) then 1 else 0
                   have ha : a ≤ 1 := by dsimp only [a]; split_ifs <;> omega
                   have hb : b ≤ 1 := by dsimp only [b]; split_ifs <;> omega
                   omega
               have hsub1 : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by rw [hpow]; omega
               calc _ = ((2 ^ k - (if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0)) +
                         (2 ^ k - (if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0))) * wotsLeafBlocks l +
                         ((2 ^ k - 1) + (2 ^ k - 1) + 1) := by ring
                 _ = _ := by rw [hsub_eq, hsub1],
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, hsSubCalls]
               have hsub_eq : (2 ^ k - (if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0)) +
                 (2 ^ k - (if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0)) =
                 2 ^ (k + 1) - (if p * 2 ^ (k + 1) ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ (k + 1) then 1 else 0) := by
                   have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [hpow]; ring
                   set a := if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0
                   set b := if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0
                   set c := if p * 2 ^ (k + 1) ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (p + 1) * 2 ^ (k + 1) then 1 else 0
                   have ha : a ≤ 1 := by dsimp only [a]; split_ifs <;> omega
                   have hb : b ≤ 1 := by dsimp only [b]; split_ifs <;> omega
                   omega
               have hsub1 : (2 ^ k - 1) + (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by rw [hpow]; omega
               calc _ = ((2 ^ k - (if (2 * p) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1) * 2 ^ k then 1 else 0)) +
                         (2 ^ k - (if (2 * p + 1) * 2 ^ k ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (2 * p + 1 + 1) * 2 ^ k then 1 else 0))) * wotsLeafCalls l +
                         ((2 ^ k - 1) + (2 ^ k - 1) + 1) := by ring
                 _ = _ := by rw [hsub_eq, hsub1]⟩
          · -- Tapped `WOTS` and `AUTH[0..k]` in `NARR` when `lf` is inside `[p * 2^(k+1), (p+1) * 2^(k+1))`
            intro hlo hhi; dsimp only
            have hmid_lo : (2 * p) * 2 ^ k ≤ lf := by rw [h2p_pow]; exact hlo
            have hmid_hi : lf < (2 * p + 1 + 1) * 2 ^ k := by rw [hmul_eq]; exact hhi
            have hx_even : (2 * p) ^^^ 1 = 2 * p + 1 := by
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor]
              cases i with
              | zero => simp [Nat.testBit_zero]
              | succ m =>
                have h1 : Nat.testBit 1 (m + 1) = false := by
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
                  simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1))]
                have heq : (2 * p + 1) / 2 ^ (m + 1) = (2 * p) / 2 ^ (m + 1) := by
                  rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
                rw [h1, Bool.xor_false]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
            by_cases hinL : (2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k
            · have hdec : decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k) = true := decide_eq_true hinL
              have hdiv : lf / 2 ^ k = 2 * p := nat_div_eq_of_bounds (by positivity) hinL.1 hinL.2
              have hsibR : 2 * p + 1 = (lf / 2 ^ k) ^^^ 1 := by rw [hdiv, hx_even]
              have hsibL_ne : 2 * p ≠ (lf / 2 ^ k) ^^^ 1 := by rw [← hsibR]; omega
              have hninR : ¬ ((2 * p + 1) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1 + 1) * 2 ^ k) := by omega
              obtain ⟨hLw1, hLa1⟩ := hs1_in hinL.1 hinL.2
              have hmem1t : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1)),
                  (0x1000, 0x1060), (0x1600, 0x1780), (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)),
                  (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s1 t := fun a ha => by
                have hN := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + k), ADDR_NARR.toNat + 32 * (htAuthBase l + k + 1)) (by simp)
                have hH := ha (0x1000, 0x1060) (by simp)
                have hW := ha (0x1600, 0x1780) (by simp)
                have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)) (by simp)
                have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
                rw [hmem5t a (fun rng hrng => by
                      rw [if_pos hsibR] at hrng
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                      rcases hrng with rfl | rfl <;> [exact hN; exact hH]),
                    hmem5 a (fun rng hrng => by
                      unfold hsSubWorkRanges at hrng; rw [if_neg hninR] at hrng
                      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS]),
                    hmem14 a (fun rng hrng => by
                      rw [if_neg hsibL_ne] at hrng
                      simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; omega)]
              refine ⟨fun ch => ?_, fun j hj => ?_⟩
              · simp only [hdec, ↓reduceIte]
                exact narrNodeC_of_memEqOutside (hLw1 ch) hmem1t (by have := ch.isLt; omega) (fun rng hrng => by
                  have := ch.isLt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
                    (simp only [ADDR_NARR, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
              · by_cases hjk : j.val = k
                · simp only [hjk, ↓reduceIte, hdec]
                  exact narrNodeM_of_memEqOutside (hs6_authR hsibR) hmem6t (by omega) (fun rng hrng => by
                    simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
                · simp only [hjk, ↓reduceIte, hdec]
                  exact narrNodeM_of_memEqOutside (hLa1 j (by omega)) hmem1t (by omega) (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
                      (simp only [ADDR_NARR, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
            · have hinR : (2 * p + 1) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1 + 1) * 2 ^ k := ⟨by omega, hmid_hi⟩
              have hdec : decide ((2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k) = false := decide_eq_false hinL
              have hdiv : lf / 2 ^ k = 2 * p + 1 := nat_div_eq_of_bounds (by positivity) hinR.1 hinR.2
              have hsibL : 2 * p = (lf / 2 ^ k) ^^^ 1 := by
                rw [hdiv]; have := congrArg (· ^^^ 1) hx_even; simpa [Nat.xor_assoc] using this
              have hsibR_ne : 2 * p + 1 ≠ (lf / 2 ^ k) ^^^ 1 := by rw [← hsibL]; omega
              obtain ⟨hRw5, hRa5⟩ := hs5_in hinR.1 hinR.2
              have hmem5t' : MemEqOutside hashBufRange s5 t := fun a ha =>
                hmem5t a (fun rng hrng => by rw [if_neg hsibR_ne] at hrng; simp only [List.nil_append] at hrng; exact ha rng hrng)
              refine ⟨fun ch => ?_, fun j hj => ?_⟩
              · simp only [hdec, Bool.false_eq_true, ↓reduceIte]
                exact narrNodeC_of_memEqOutside (hRw5 ch) hmem5t' (by have := ch.isLt; omega) (fun rng hrng => by
                  simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
              · by_cases hjk : j.val = k
                · simp only [hjk, ↓reduceIte, hdec, Bool.false_eq_true]
                  have hmem2t : MemEqOutside [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
                      (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + k)),
                      (0x1000, 0x1060), (0x1600, 0x1780), (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)),
                      (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s2 t := fun a ha => by
                    have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by simp)
                    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + k)) (by simp)
                    have hH := ha (0x1000, 0x1060) (by simp)
                    have hW := ha (0x1600, 0x1780) (by simp)
                    have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)) (by simp)
                    have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
                    rw [hmem5t' a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
                      hmem5 a (fun rng hrng => by
                        unfold hsSubWorkRanges at hrng; rw [if_pos hinR] at hrng
                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                        rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; exact hNA; exact hH; exact hW; omega; exact hS]),
                      hmemNext a, hmemPush a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmemParL a]
                  exact narrNodeM_of_memEqOutside (hs2_authL hsibL) hmem2t (by omega) (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (simp only [ADDR_NARR, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
                · simp only [hjk, ↓reduceIte, hdec, Bool.false_eq_true]
                  exact narrNodeM_of_memEqOutside (hRa5 j (by omega)) hmem5t' (by omega) (fun rng hrng => by
                    simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; left; simp only [ADDR_NARR, BitVec.toNat_ofNat]; omega)
          · -- `MemEqOutside (hsSubWorkRanges l (k + 1) p lf) s t`
            intro a ha
            have hH := ha (0x1000, 0x1060) (by unfold hsSubWorkRanges; split_ifs <;> simp)
            have hW := ha (0x1600, 0x1780) (by unfold hsSubWorkRanges; split_ifs <;> simp)
            have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)) (by unfold hsSubWorkRanges; split_ifs <;> simp)
            have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by unfold hsSubWorkRanges; split_ifs <;> simp)
            have hsub_in : ∀ (q : Nat), (q = 2 * p ∨ q = 2 * p + 1) →
                (q * 2 ^ k ≤ lf ∧ lf < (q + 1) * 2 ^ k) → p * 2 ^ (k + 1) ≤ lf ∧ lf < (p + 1) * 2 ^ (k + 1) := by
              intro q hq h; rcases hq with rfl | rfl <;> (rw [← h2p_pow, ← hmul_eq]; omega)
            have hsib_in : ∀ (q : Nat), (q = 2 * p ∨ q = 2 * p + 1) →
                q = (lf / 2 ^ k) ^^^ 1 → p * 2 ^ (k + 1) ≤ lf ∧ lf < (p + 1) * 2 ^ (k + 1) := by
              intro q hq h
              have hdiv_eq : lf / 2 ^ k = q ^^^ 1 := by
                have := congrArg (· ^^^ 1) h; simpa [Nat.xor_assoc] using this.symm
              have hq1 : q ^^^ 1 = 2 * p ∨ q ^^^ 1 = 2 * p + 1 := by
                have hx_even : (2 * p) ^^^ 1 = 2 * p + 1 := by
                  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_xor]
                  cases i with
                  | zero => simp [Nat.testBit_zero]
                  | succ m =>
                    have h1 : Nat.testBit 1 (m + 1) = false := by
                      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
                      have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
                      simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (m + 1))]
                    have heq : (2 * p + 1) / 2 ^ (m + 1) = (2 * p) / 2 ^ (m + 1) := by
                      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
                    rw [h1, Bool.xor_false]; simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
                rcases hq with rfl | rfl
                · exact Or.inr hx_even
                · left; have := congrArg (· ^^^ 1) hx_even; simpa [Nat.xor_assoc] using this.symm
              have hdm := Nat.div_add_mod lf (2 ^ k)
              have hmod : lf % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
              rw [hdiv_eq, Nat.mul_comm (2 ^ k)] at hdm
              rcases hq1 with hq' | hq' <;> (rw [hq'] at hdm; rw [← h2p_pow, ← hmul_eq]; omega)
            rw [hmem5t a (fun rng hrng => by
                  by_cases hm : 2 * p + 1 = (lf / 2 ^ k) ^^^ 1
                  · have hinP := hsib_in _ (Or.inr rfl) hm
                    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + (k + 1)))
                      (by unfold hsSubWorkRanges; simp [hinP])
                    rw [if_pos hm] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl <;> [omega; exact hH]
                  · rw [if_neg hm] at hrng
                    simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; exact hH),
                hmem5 a (fun rng hrng => by
                  unfold hsSubWorkRanges at hrng
                  by_cases hinR : (2 * p + 1) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1 + 1) * 2 ^ k
                  · have hinP := hsub_in _ (Or.inr rfl) hinR
                    have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold hsSubWorkRanges; simp [hinP])
                    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + (k + 1))) (by unfold hsSubWorkRanges; simp [hinP])
                    rw [if_pos hinR] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; omega; exact hH; exact hW; omega; exact hS]
                  · rw [if_neg hinR] at hrng
                    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS]),
                hmem14 a (fun rng hrng => by
                  by_cases hm : 2 * p = (lf / 2 ^ k) ^^^ 1
                  · have hinP := hsib_in _ (Or.inl rfl) hm
                    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + (k + 1)))
                      (by unfold hsSubWorkRanges; simp [hinP])
                    rw [if_pos hm] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl <;> omega
                  · rw [if_neg hm] at hrng
                    simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; omega),
                hmem1 a (fun rng hrng => by
                  unfold hsSubWorkRanges at hrng
                  by_cases hinL : (2 * p) * 2 ^ k ≤ lf ∧ lf < (2 * p + 1) * 2 ^ k
                  · have hinP := hsub_in _ (Or.inl rfl) hinL
                    have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold hsSubWorkRanges; simp [hinP])
                    have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + (k + 1))) (by unfold hsSubWorkRanges; simp [hinP])
                    rw [if_pos hinL] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; omega; exact hH; exact hW; omega; exact hS]
                  · rw [if_neg hinL] at hrng
                    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS])])).conseq
          (by simp only [hsSymParChk.res, hsSymPush.res, hsSymLfNext.res]; omega) (fun _ _ _ h _ => h))
    exact hstep.conseq (by
      unfold hsSubSteps; rw [hpow]
      have hm : 2 * 2 ^ k * (wotsLeafSteps l + 25) = 2 ^ k * (wotsLeafSteps l + 25) + 2 ^ k * (wotsLeafSteps l + 25) := by ring
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
      have hsub : 2 * 2 ^ k - 1 = 2 * (2 ^ k - 1) + 1 := by omega
      rw [hm, hsub]; omega) (fun _ _ _ h _ => h)

def htTreeMemRanges (l : Fin 4) : List (Nat × Nat) :=
  [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
   (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)),
   (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1600, 0x1780),
   (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * htH l),
   (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)]

/-- Full specification of the XMSS tree build (`SG_CODE_ht_sign[92..176]` -> `[177]`). -/
theorem ht_tree_spec (skSeed : Node) (l : Fin 4) (lf : Nat) (hlf : lf < 2 ^ htH l)
    (ta : Word) (hta : ta.toNat < 2 ^ 40) (auth0 : NodeM) (dig : Fin (htL l) → Nat)
    (hdig_le : ∀ c, dig c ≤ htW l - 1) (s : MachineState)
    (hpc : s.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 105))
    (hsp : s.getReg .x2 = HS_SP_FRAME)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (h9 : s.getReg .x9 = DATA_BASE + BitVec.ofNat 64 (128 * l.val))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h19 : s.getReg .x19 = ta)
    (h20 : s.getReg .x20 = 0#64)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (htN l))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (htH l))
    (hsk : SkSeedAt s skSeed) (hro : RodataAt s) (hauth0 : Auth0InMem s auth0)
    (hwdig : ∀ ch : Fin (htL l), s.getMem (ADDR_WOTS_DIG + BitVec.ofNat 64 (8 * ch.val)) = BitVec.ofNat 64 (dig ch)) :
    SimRun signImage s (htTreeIdeal skSeed l lf ta auth0 dig) (htTreeSteps l)
      (fun t res c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (res.1 ch)) ∧
        (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (res.2.1 j)) ∧
        ClaimAt t res.2.2 ∧
        RegsPreserved hsSubClob s t ∧
        MemEqOutside (htTreeMemRanges l) s t ∧
        c.steps ≤ htTreeSteps l ∧
        c.cycles ≤ htTreeCycles l ∧
        c.blocks = htTreeBlocks l ∧
        c.calls = htTreeCalls l) := by
  set h1 := htH l - 1
  have hh_gt1 : 1 < htH l := by fin_cases l <;> decide
  have hh10 : htH l ≤ 10 := by fin_cases l <;> decide
  have hN_eq : htN l = 2 ^ htH l := htN_eq_pow l
  have hpow : 2 ^ htH l = 2 * 2 ^ h1 := by
    have h1eq : htH l = h1 + 1 := by omega
    rw [h1eq]; ring
  have hL23 : htL l ≤ 23 := htL_le_23 l
  have hwb_le : htWotsBase l + htL l ≤ 135 := by fin_cases l <;> decide
  have hab_ge : 141 ≤ htAuthBase l := by fin_cases l <;> decide
  have hab_le : htAuthBase l + htH l ≤ 178 := by fin_cases l <;> decide
  have hsub1 : htH l - h1 = 1 := by omega
  have hL := ht_subtree_spec skSeed l lf hlf ta hta auth0 dig hdig_le h1 (by omega) 0 (by rw [hsub1]; decide) s
    hpc hsp h8 h9 h18 h19 (by simpa using h20) h21 h27 hsk hro hauth0 hwdig
  unfold htTreeIdeal
  have hstep : SimRun signImage s
      (htSubtreeIdeal skSeed l lf ta auth0 dig h1 0 >>= fun rL =>
        htSubtreeIdeal skSeed l lf ta auth0 dig h1 1 >>= fun rR =>
        qQuery (reqXmssNode l.val (htH l) 0 ta rL.node rR.node) >>= fun root256 =>
        let inL := decide (lf < 2 ^ h1)
        pure ((if inL then rL.wots else rR.wots),
          (fun j : Fin (htH l) => if j.val = h1 then (if inL then rR.node else rL.node) else (if inL then rL.auth j else rR.auth j)),
          root256))
      (hsSubSteps l h1 + (hsSubSteps l h1 + 120))
      (fun t res c =>
        t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) ∧
        t.getReg .x2 = HS_SP_FRAME ∧
        (∀ ch : Fin (htL l), NarrNodeC t (htWotsBase l + ch.val) (res.1 ch)) ∧
        (∀ j : Fin (htH l), NarrNodeM t (htAuthBase l + j.val) (res.2.1 j)) ∧
        ClaimAt t res.2.2 ∧
        RegsPreserved hsSubClob s t ∧
        MemEqOutside (htTreeMemRanges l) s t ∧
        c.steps ≤ htTreeSteps l ∧
        c.cycles ≤ htTreeCycles l ∧
        c.blocks = htTreeBlocks l ∧
        c.calls = htTreeCalls l) :=
    SimRun.bind_flat hL (m₂ := hsSubSteps l h1 + 120) (fun s1 rL c1 hP1 _ => by
      obtain ⟨hs1_pc, hs1_sp, hs1_20, hs1_22, hs1_23, hs1_24, hs1_25, hs1_26, hs1_in, hreg1, hmem1, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
      have hdisj1 := hsSubWorkRanges_disj l h1 0 lf (by omega)
      have hro1 : RodataAt s1 := hro.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).2.1)
      obtain ⟨stAL, cycAL, s2, hstAL_le, hcycAL_le, hstAL, hs2_pc, hs2_authL, hregAL, hmemAL⟩ :=
        hs_auth_tap_spec l lf h1 0 hlf (by omega) (by rw [hsub1]; decide) rL.node s1 hs1_pc
          ((hreg1 .x9 (by decide)).trans h9) ((hreg1 .x18 (by decide)).trans h18)
          hs1_22 hs1_23 hs1_24 hs1_25 hs1_26 hro1
      have hs2_26 : s2.getReg .x26 = 0#64 := (hregAL .x26 (by decide)).trans hs1_26
      have hstParL := symRun_reloc hsSymParChk hsIndepParChk (hsSub 140 2 hsBlkParChk rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, hsSymParChk.res, Oblig.all])
      set s2a := hsSymParChk.res.st.toState s2 (hsSymParChk.res.pc.eval s2 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs2a
      have hs2a_pc : s2a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 142) := by
        rw [hs2a, SymState.toState_pc]; simp only [hsSymParChk.res, E.eval, BinOp.eval, CmpOp.eval, hs2_26]; decide
      have hregParL : RegsPreserved [.x5] s2 s2a := SymState.regsPreserved (by decide) s2 _
      have hmemParL : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil hsMemNilParChk s2 _
      have hs2a_25 : s2a.getReg .x25 = BitVec.ofNat 64 h1 := (hregParL .x25 (by decide)).trans ((hregAL .x25 (by decide)).trans hs1_25)
      have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have hm0 := hs_mstack_addr_fold h1 (by omega) 0 (by decide); simp only [Nat.add_zero] at hm0
      have hm8 := hs_mstack_addr_fold h1 (by omega) 8 (by decide)
      have hm16 := hs_mstack_addr_fold h1 (by omega) 16 (by decide)
      have hstPush := symRun_reloc hsSymPush hsIndepPush (hsSub 142 8 hsBlkPush rfl (by decide)) s2a hs2a_pc
        (by simp only [Result.obligs, hsSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero]
            refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
      set s3 := hsSymPush.res.st.toState s2a (hsSymPush.res.pc.eval s2a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 142)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hs3, SymState.toState_pc]; simp only [hsSymPush.res, E.eval]; decide
      have hregPush : RegsPreserved [.x5, .x6] s2a s3 := SymState.regsPreserved (by decide) s2a _
      have hmemPush : MemEqOutside [(ADDR_MSTACK.toNat + 32 * h1, ADDR_MSTACK.toNat + 32 * (h1 + 1))] s2a s3 := by
        rw [hs3]; apply SymState.memEqOutside s2a _
        intro kv hkv a ha; have h0 := ha (ADDR_MSTACK.toNat + 32 * h1, ADDR_MSTACK.toNat + 32 * (h1 + 1)) (by simp)
        simp only [hsSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero] at heq
           have hto := congrArg BitVec.toNat heq; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 hto; omega)
      have hms3 : MStackSlot s3 h1 rL.node := by
        have hne08 : ADDR_MSTACK + BitVec.ofNat 64 (32 * h1) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * h1 + 8) := by
          intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        have hne016 : ADDR_MSTACK + BitVec.ofNat 64 (32 * h1) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * h1 + 16) := by
          intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        have hne816 : ADDR_MSTACK + BitVec.ofNat 64 (32 * h1 + 8) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * h1 + 16) := by
          intro h; have hto := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        have h22a : s2a.getReg .x22 = rL.node.1 := (hregParL .x22 (by decide)).trans ((hregAL .x22 (by decide)).trans hs1_22)
        have h23a : s2a.getReg .x23 = rL.node.2.1.zeroExtend 64 := (hregParL .x23 (by decide)).trans ((hregAL .x23 (by decide)).trans hs1_23)
        have h24a : s2a.getReg .x24 = quint64 rL.node.2.2 := (hregParL .x24 (by decide)).trans ((hregAL .x24 (by decide)).trans hs1_24)
        refine ⟨?_, ?_, ?_⟩
        · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, if_neg hne016, if_neg hne08, ↓reduceIte, h22a]
        · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, if_neg hne816, ↓reduceIte, h23a]
        · rw [hs3, SymState.toState_getMem]; simp only [hsSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval, hs2a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero, ↓reduceIte, h24a]
      have hstNext := symRun_reloc hsSymLfNext hsIndepLfNext (hsSub 188 2 hsBlkLfNext rfl (by decide)) s3 hs3_pc
        (by simp [Result.obligs, hsSymLfNext.res, Oblig.all])
      set s4 := hsSymLfNext.res.st.toState s3 (hsSymLfNext.res.pc.eval s3 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with hs4
      have hregNext : RegsPreserved [.x20] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemNext : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hsMemNilLfNext s3 _
      have h2h1_pos : 1 ≤ 2 ^ h1 := Nat.one_le_pow _ 2 (by decide)
      have hadd1 : BitVec.ofNat 64 (2 ^ h1 - 1) + 1#64 = BitVec.ofNat 64 (2 ^ h1) := by
        rw [bv_ofNat_add, Nat.sub_add_cancel h2h1_pos]
      have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 (2 ^ h1 - 1) := by
        simpa using (hregPush .x20 (by decide)).trans ((hregParL .x20 (by decide)).trans ((hregAL .x20 (by decide)).trans hs1_20))
      have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 (htN l) :=
        (hregPush .x21 (by decide)).trans ((hregParL .x21 (by decide)).trans ((hregAL .x21 (by decide)).trans ((hreg1 .x21 (by decide)).trans h21)))
      have hultT : (BitVec.ofNat 64 (2 ^ h1)).ult (BitVec.ofNat 64 (htN l)) = true := by
        fin_cases l <;> decide
      have hs4_pc : s4.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 105) := by
        rw [hs4, SymState.toState_pc]; simp only [hsSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_20, hs3_21, hadd1, hultT, ↓reduceIte]; decide
      have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (1 * 2 ^ h1) := by
        rw [hs4, SymState.toState_getReg]; simp only [hsSymLfNext.res, RegFile.get, E.eval, BinOp.eval, hs3_20, hadd1, Nat.one_mul]
      have hreg04 : RegsPreserved hsSubClob s s4 := fun r hr => by
        rw [hregNext r (fun hm => hr (reg_mem_of_subset rfl hm)), hregPush r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregParL r (fun hm => hr (reg_mem_of_subset rfl hm)), hregAL r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg1 r hr]
      have hmem14 : MemEqOutside ((if 0 = (lf / 2 ^ h1) ^^^ 1 then
          [(ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1))] else []) ++
          [(ADDR_MSTACK.toNat + 32 * h1, ADDR_MSTACK.toNat + 32 * (h1 + 1))]) s1 s4 := fun a ha => by
        have hM := ha (ADDR_MSTACK.toNat + 32 * h1, ADDR_MSTACK.toNat + 32 * (h1 + 1)) (by cases decide (0 = (lf / 2 ^ h1) ^^^ 1) <;> simp)
        rw [hmemNext a, hmemPush a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hM),
          hmemParL a, hmemAL a (fun rng hrng => ha rng (List.mem_append_left _ hrng))]
      have hdisj14 : ∀ rng ∈ ((if 0 = (lf / 2 ^ h1) ^^^ 1 then
          [(ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1))] else []) ++
          [(ADDR_MSTACK.toNat + 32 * h1, ADDR_MSTACK.toNat + 32 * (h1 + 1))]),
          16 ≤ rng.1 ∧ rng.2 ≤ RODATA_LO ∧ (rng.2 ≤ 0x1500 ∨ 0x1600 ≤ rng.1) ∧
          (rng.2 ≤ ADDR_AUTH0.toNat ∨ ADDR_AUTH0.toNat + 32 ≤ rng.1) := by
        intro rng hrng; by_cases hm : 0 = (lf / 2 ^ h1) ^^^ 1
        · simp only [hm, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (simp only [ADDR_NARR, ADDR_AUTH0, ADDR_MSTACK, RODATA_LO, BitVec.toNat_ofNat]; omega)
        · simp only [hm, ↓reduceIte, List.nil_append, List.mem_singleton] at hrng; subst hrng
          simp only [ADDR_AUTH0, ADDR_MSTACK, RODATA_LO, BitVec.toNat_ofNat]; omega
      -- Right half `ht_subtree_spec(h1, 1)`
      have hR := ht_subtree_spec skSeed l lf hlf ta hta auth0 dig hdig_le h1 (by omega) 1 (by rw [hsub1]; decide) s4 hs4_pc
        ((hreg04 .x2 (by decide)).trans hsp) ((hreg04 .x8 (by decide)).trans h8)
        ((hreg04 .x9 (by decide)).trans h9) ((hreg04 .x18 (by decide)).trans h18)
        ((hreg04 .x19 (by decide)).trans h19) hs4_20 ((hreg04 .x21 (by decide)).trans h21)
        ((hreg04 .x27 (by decide)).trans h27)
        ((hsk.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).1)).of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).1))
        (hro1.of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.1))
        ((hauth0.of_memEqOutside hmem1 (fun rng hrng => (hdisj1 rng hrng).2.2.2.1)).of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.2.2))
        (fun ch => by
          have hch := ch.isLt
          rw [hmem14 _ (fun rng hrng => by have h2 := (hdisj14 rng hrng).2.2.1; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem1 _ (fun rng hrng => by have h2 := (hdisj1 rng hrng).2.2.1; simp only [ADDR_WOTS_DIG, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          exact hwdig ch)
      have hstMid := ((hstAL.trans hstParL).trans hstPush).trans hstNext
      refine (SimRun.bind_flat (SimRun.steps_then hstMid hR) (m₂ := 90) (fun s5 rR c2 hP2 _ => by
        obtain ⟨c2', ⟨hs5_pc, hs5_sp, hs5_20, hs5_22, hs5_23, hs5_24, hs5_25, hs5_26, hs5_in, hreg5, hmem5, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
        have hdisj5 := hsSubWorkRanges_disj l h1 1 lf (by omega)
        have hro5 : RodataAt s5 := (hro1.of_memEqOutside hmem14 (fun rng hrng => (hdisj14 rng hrng).2.1)).of_memEqOutside hmem5 (fun rng hrng => (hdisj5 rng hrng).2.1)
        obtain ⟨stAR, cycAR, s6, hstAR_le, hcycAR_le, hstAR, hs6_pc, hs6_authR, hregAR, hmemAR⟩ :=
          hs_auth_tap_spec l lf h1 1 hlf (by omega) (by rw [hsub1]; decide) rR.node s5 hs5_pc
            ((hreg5 .x9 (by decide)).trans ((hreg04 .x9 (by decide)).trans h9))
            ((hreg5 .x18 (by decide)).trans ((hreg04 .x18 (by decide)).trans h18))
            hs5_22 hs5_23 hs5_24 hs5_25 hs5_26 hro5
        have hs6_26 : s6.getReg .x26 = 1#64 := (hregAR .x26 (by decide)).trans hs5_26
        have hstParR := symRun_reloc hsSymParChk hsIndepParChk (hsSub 140 2 hsBlkParChk rfl (by decide)) s6 hs6_pc
          (by simp [Result.obligs, hsSymParChk.res, Oblig.all])
        set s6a := hsSymParChk.res.st.toState s6 (hsSymParChk.res.pc.eval s6 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 140)) - 0x1000#64)) with hs6a
        have hs6a_pc : s6a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 150) := by
          rw [hs6a, SymState.toState_pc]; simp only [hsSymParChk.res, E.eval, BinOp.eval, CmpOp.eval, hs6_26]; decide
        have hregParR : RegsPreserved [.x5] s6 s6a := SymState.regsPreserved (by decide) s6 _
        have hmemParR : ∀ a, s6a.getMem a = s6.getMem a := SymState.memEq_of_nil hsMemNilParChk s6 _
        have hs6a_25 : s6a.getReg .x25 = BitVec.ofNat 64 h1 := (hregParR .x25 (by decide)).trans ((hregAR .x25 (by decide)).trans hs5_25)
        have hstMP := symRun_reloc hsSymMergePre hsIndepMergePre (hsSub 150 19 hsBlkMergePre rfl (by decide)) s6a hs6a_pc
          (by simp only [Result.obligs, hsSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs6a_25, hsh5, hm0, hm8, hm16, BitVec.add_zero]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s7 := hsSymMergePre.res.st.toState s6a (hsSymMergePre.res.pc.eval s6a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 150)) - 0x1000#64)) with hs7
        have hs7_pc : s7.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 169) := by rw [hs7, SymState.toState_pc]; simp only [hsSymMergePre.res, E.eval]; decide
        have hregMP : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x26] s6a s7 :=
          SymState.regsPreserved (by decide) s6a _
        have hmemMP : ∀ a, s7.getMem a = s6a.getMem a := SymState.memEq_of_nil hsMemNilMergePre s6a _
        have hms6a : MStackSlot s6a h1 rL.node := by
          have hms4 : MStackSlot s4 h1 rL.node := ⟨(hmemNext _).trans hms3.1, (hmemNext _).trans hms3.2.1, (hmemNext _).trans hms3.2.2⟩
          have hms5 : MStackSlot s5 h1 rL.node := mstack_of_memEqOutside hms4 hmem5 (by omega)
            (fun rng hrng => by rcases (hdisj5 rng hrng).2.2.2.2 with h1' | h2'; exact Or.inl h1'; exact Or.inr (by omega))
          have hms6 : MStackSlot s6 h1 rL.node := mstack_of_memEqOutside hms5 hmemAR (by omega) (fun rng hrng => by
            by_cases hm : 1 = (lf / 2 ^ h1) ^^^ 1
            · rw [if_pos hm] at hrng; simp only [List.mem_singleton] at hrng; subst hrng
              right; simp only [ADDR_NARR, ADDR_MSTACK, BitVec.toNat_ofNat]; omega
            · rw [if_neg hm] at hrng; simp only [List.not_mem_nil] at hrng)
          exact ⟨(hmemParR _).trans hms6.1, (hmemParR _).trans hms6.2.1, (hmemParR _).trans hms6.2.2⟩
        have hfjM : fetch signImage s7 = some (.base (.JAL .x1 (-5988#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_ht_sign 169 0x89dfe0ef#32 rfl s7 hs7_pc]; rfl
        have hstJM := Steps.of_jal_ra hfjM
        set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-5988#21)) with hs7a
        have haddh : BitVec.ofNat 64 h1 + 1#64 = BitVec.ofNat 64 (htH l) := by
          rw [bv_ofNat_add]; congr 1; omega
        have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s7a (by change s7.pc + _ = _; rw [hs7_pc]; decide)
          (w0XmssNode l.val (htH l) 0) ta rL.node rR.node
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval,
                (hregParR .x8 (by decide)).trans ((hregAR .x8 (by decide)).trans ((hreg5 .x8 (by decide)).trans ((hreg04 .x8 (by decide)).trans h8))),
                hs6a_25, (hregParR .x26 (by decide)).trans hs6_26,
                show (1#64 : Word).toNat % 64 = 1 from rfl, show (1#64 : Word) >>> 1 = 0#64 from rfl, haddh,
                show (8#64 : Word).toNat % 64 = 8 from rfl, show (12#64 : Word).toNat % 64 = 12 from rfl,
                show (16#64 : Word).toNat % 64 = 16 from rfl]
              exact w0XmssNode_rv64 l.val (htH l) 0 l.isLt (by omega) (by decide))
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp [hsSymMergePre.res, RegFile.get, E.eval,
                (hregParR .x19 (by decide)).trans ((hregAR .x19 (by decide)).trans ((hreg5 .x19 (by decide)).trans ((hreg04 .x19 (by decide)).trans h19)))])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm0, BitVec.add_zero, hms6a.1])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm8, hms6a.2.1])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs6a_25, hsh5, hm16, hms6a.2.2])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x22 (by decide)).trans ((hregAR .x22 (by decide)).trans hs5_22)])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x23 (by decide)).trans ((hregAR .x23 (by decide)).trans hs5_23)])
          (by rw [hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
              simp [hsSymMergePre.res, RegFile.get, E.eval, (hregParR .x24 (by decide)).trans ((hregAR .x24 (by decide)).trans hs5_24)])
        -- `[157]` `beq s9, s11` TAKEN -> `[163..174]` copy `ADDR_HOUT -> ADDR_CLAIM` -> `[175..176]` exit to `[177]`
        refine ((SimRun.bind_pure (fun root256 : BitVec 256 =>
            let inL := decide (lf < 2 ^ h1)
            ((if inL then rL.wots else rR.wots),
             (fun j : Fin (htH l) => if j.val = h1 then (if inL then rR.node else rL.node) else (if inL then rL.auth j else rR.auth j)),
             root256))
            (SimRun.steps_then (((hstAR.trans hstParR).trans hstMP).trans hstJM) hhm)).then_steps_var (M := 16) ?_).conseq
          (by simp only [hsSymParChk.res, hsSymMergePre.res]; omega) (fun _ _ _ h _ => h)
        rintro s8 res' c3 ⟨root256, ⟨c3', ⟨hs8_pc, hm0', hm8', hm16', hm24', hregHM, hmemHM, rfl⟩, _, hc3_eq⟩, rfl⟩ _
        have hs8_pc' : s8.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 170) := by rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc]; decide
        have hs8_25 : s8.getReg .x25 = BitVec.ofNat 64 (htH l) := by
          rw [hregHM .x25 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hs7, SymState.toState_getReg]
          simp only [hsSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs6a_25, haddh]
        have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (htH l) := by
          rw [hregHM .x27 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregMP .x27 (by decide),
            hregParR .x27 (by decide), hregAR .x27 (by decide), hreg5 .x27 (by decide), hreg04 .x27 (by decide), h27]
        have hstRC := symRun_reloc hsSymRootChk hsIndepRootChk (hsSub 170 1 hsBlkRootChk rfl (by decide)) s8 hs8_pc'
          (by simp [Result.obligs, hsSymRootChk.res, Oblig.all])
        set s8a := hsSymRootChk.res.st.toState s8 (hsSymRootChk.res.pc.eval s8 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 170)) - 0x1000#64)) with hs8a
        have hs8a_pc : s8a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 176) := by
          rw [hs8a, SymState.toState_pc]; simp only [hsSymRootChk.res, E.eval, CmpOp.eval, hs8_25, hs8_27, beq_self_eq_true, ↓reduceIte]; decide
        have hregRC : ∀ r, s8a.getReg r = s8.getReg r := fun r => by rw [hs8a, SymState.toState_getReg]; cases r <;> rfl
        have hmemRC : ∀ a, s8a.getMem a = s8.getMem a := SymState.memEq_of_nil hsMemNilRootChk s8 _
        have hstCp0 := symRun_reloc hsSymRootCp0 hsIndepRootCp0 (hsSub 176 6 hsBlkRootCp0 rfl (by decide)) s8a hs8a_pc
          (by simp [Result.obligs, hsSymRootCp0.res, Oblig.all])
        set s9a := hsSymRootCp0.res.st.toState s8a (hsSymRootCp0.res.pc.eval s8a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 176)) - 0x1000#64)) with hs9a
        have hs9a_pc : s9a.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 182) := by rw [hs9a, SymState.toState_pc]; simp only [hsSymRootCp0.res, E.eval]; decide
        have hregCp0 : RegsPreserved [.x5, .x6, .x7] s8a s9a := SymState.regsPreserved (by decide) s8a _
        have hs9a_5 : s9a.getReg .x5 = ADDR_HOUT := by rw [hs9a, SymState.toState_getReg]; simp [hsSymRootCp0.res, RegFile.get, E.eval, ADDR_HOUT]
        have hs9a_6 : s9a.getReg .x6 = ADDR_CLAIM := by rw [hs9a, SymState.toState_getReg]; simp [hsSymRootCp0.res, RegFile.get, E.eval, ADDR_CLAIM]
        have hmemCp0 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s8a s9a := by
          rw [hs9a]; apply SymState.memEqOutside s8a _
          intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
          simp only [hsSymRootCp0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
          intro heq; simp only [Addr.eval, E.eval, BitVec.add_zero] at heq; subst heq; simp [ADDR_CLAIM] at h0
        have hstCp1 := symRun_reloc hsSymRootCp1 hsIndepRootCp1 (hsSub 182 2 hsBlkRootCp1 rfl (by decide)) s9a hs9a_pc
          (by simp [Result.obligs, hsSymRootCp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9a_5, hs9a_6]; decide)
        set s9b := hsSymRootCp1.res.st.toState s9a (hsSymRootCp1.res.pc.eval s9a + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 182)) - 0x1000#64)) with hs9b
        have hs9b_pc : s9b.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 184) := by rw [hs9b, SymState.toState_pc]; simp only [hsSymRootCp1.res, E.eval]; decide
        have hregCp1 : RegsPreserved [.x7] s9a s9b := SymState.regsPreserved (by decide) s9a _
        have hmemCp1 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s9a s9b := by
          rw [hs9b]; apply SymState.memEqOutside s9a _
          intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
          simp only [hsSymRootCp1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
          intro heq; simp only [Addr.eval, E.eval, hs9a_6] at heq; subst heq; simp [ADDR_CLAIM] at h0
        have hs9b_5 : s9b.getReg .x5 = ADDR_HOUT := (hregCp1 .x5 (by decide)).trans hs9a_5
        have hs9b_6 : s9b.getReg .x6 = ADDR_CLAIM := (hregCp1 .x6 (by decide)).trans hs9a_6
        have hstCp2 := symRun_reloc hsSymRootCp2 hsIndepRootCp2 (hsSub 184 2 hsBlkRootCp2 rfl (by decide)) s9b hs9b_pc
          (by simp [Result.obligs, hsSymRootCp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9b_5, hs9b_6]; decide)
        set s9c := hsSymRootCp2.res.st.toState s9b (hsSymRootCp2.res.pc.eval s9b + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 184)) - 0x1000#64)) with hs9c
        have hs9c_pc : s9c.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 186) := by rw [hs9c, SymState.toState_pc]; simp only [hsSymRootCp2.res, E.eval]; decide
        have hregCp2 : RegsPreserved [.x7] s9b s9c := SymState.regsPreserved (by decide) s9b _
        have hmemCp2 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s9b s9c := by
          rw [hs9c]; apply SymState.memEqOutside s9b _
          intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
          simp only [hsSymRootCp2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
          intro heq; simp only [Addr.eval, E.eval, hs9b_6] at heq; subst heq; simp [ADDR_CLAIM] at h0
        have hs9c_5 : s9c.getReg .x5 = ADDR_HOUT := (hregCp2 .x5 (by decide)).trans hs9b_5
        have hs9c_6 : s9c.getReg .x6 = ADDR_CLAIM := (hregCp2 .x6 (by decide)).trans hs9b_6
        have hstCp3 := symRun_reloc hsSymRootCp3 hsIndepRootCp3 (hsSub 186 2 hsBlkRootCp3 rfl (by decide)) s9c hs9c_pc
          (by simp [Result.obligs, hsSymRootCp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9c_5, hs9c_6]; decide)
        set s9 := hsSymRootCp3.res.st.toState s9c (hsSymRootCp3.res.pc.eval s9c + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 186)) - 0x1000#64)) with hs9
        have hs9_pc : s9.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 188) := by rw [hs9, SymState.toState_pc]; simp only [hsSymRootCp3.res, E.eval]; decide
        have hregCp3 : RegsPreserved [.x7] s9c s9 := SymState.regsPreserved (by decide) s9c _
        have hmemCp3 : MemEqOutside [(ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s9c s9 := by
          rw [hs9]; apply SymState.memEqOutside s9c _
          intro kv hkv a ha; have h0 := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
          simp only [hsSymRootCp3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
          intro heq; simp only [Addr.eval, E.eval, hs9c_6] at heq; subst heq; simp [ADDR_CLAIM] at h0
        have hclaim9 : ClaimAt s9 root256 := by
          have hc0 : s9a.getMem ADDR_CLAIM = root256.extractLsb' 0 64 := by
            rw [hs9a, SymState.toState_getMem]; simp [hsSymRootCp0.res, memEval, Addr.eval, E.eval, ADDR_CLAIM, hmemRC, hm0']
          have hc1 : s9b.getMem (ADDR_CLAIM + 8#64) = root256.extractLsb' 64 64 := by
            rw [hs9b, SymState.toState_getMem]; simp only [hsSymRootCp1.res, memEval, Addr.eval, E.eval, hs9a_5, hs9a_6, ↓reduceIte]
            rw [hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hmemRC]; exact hm8'
          have hc2 : s9c.getMem (ADDR_CLAIM + 16#64) = root256.extractLsb' 128 64 := by
            rw [hs9c, SymState.toState_getMem]; simp only [hsSymRootCp2.res, memEval, Addr.eval, E.eval, hs9b_5, hs9b_6, ↓reduceIte]
            rw [hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
              hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hmemRC]; exact hm16'
          have hc3 : s9.getMem (ADDR_CLAIM + 24#64) = root256.extractLsb' 192 64 := by
            rw [hs9, SymState.toState_getMem]; simp only [hsSymRootCp3.res, memEval, Addr.eval, E.eval, hs9c_5, hs9c_6, ↓reduceIte]
            rw [hmemCp2 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
              hmemCp1 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide),
              hmemCp0 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hmemRC]; exact hm24'
          refine ⟨?_, ?_, ?_, hc3⟩
          · rw [hs9, SymState.toState_getMem]; simp only [hsSymRootCp3.res, memEval, Addr.eval, E.eval, hs9c_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]
            rw [hs9c, SymState.toState_getMem]; simp only [hsSymRootCp2.res, memEval, Addr.eval, E.eval, hs9b_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 16#64 by decide, ↓reduceIte]
            rw [hs9b, SymState.toState_getMem]; simp only [hsSymRootCp1.res, memEval, Addr.eval, E.eval, hs9a_6, show ADDR_CLAIM ≠ ADDR_CLAIM + 8#64 by decide, ↓reduceIte]; exact hc0
          · rw [hs9, SymState.toState_getMem]; simp only [hsSymRootCp3.res, memEval, Addr.eval, E.eval, hs9c_6, show ADDR_CLAIM + 8#64 ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]
            rw [hs9c, SymState.toState_getMem]; simp only [hsSymRootCp2.res, memEval, Addr.eval, E.eval, hs9b_6, show ADDR_CLAIM + 8#64 ≠ ADDR_CLAIM + 16#64 by decide, ↓reduceIte]; exact hc1
          · rw [hs9, SymState.toState_getMem]; simp only [hsSymRootCp3.res, memEval, Addr.eval, E.eval, hs9c_6, show ADDR_CLAIM + 16#64 ≠ ADDR_CLAIM + 24#64 by decide, ↓reduceIte]; exact hc2
        -- `[175..176]` exit leaf loop (`s4 = htN l - 1`, `s4 + 1 = htN l = s5`)
        have hstEnd := symRun_reloc hsSymLfNext hsIndepLfNext (hsSub 188 2 hsBlkLfNext rfl (by decide)) s9 hs9_pc
          (by simp [Result.obligs, hsSymLfNext.res, Oblig.all])
        set t := hsSymLfNext.res.st.toState s9 (hsSymLfNext.res.pc.eval s9 + ((SG_HS_BASE + BitVec.ofNat 64 (4 * 188)) - 0x1000#64)) with ht
        have hregEnd : RegsPreserved [.x20] s9 t := SymState.regsPreserved (by decide) s9 _
        have hmemEnd : ∀ a, t.getMem a = s9.getMem a := SymState.memEq_of_nil hsMemNilLfNext s9 _
        have hreg59 : RegsPreserved hsSubClob s5 s9 := fun r hr => by
          rw [hregCp3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp2 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregCp1 r (fun hm => hr (reg_mem_of_subset rfl hm)), hregCp0 r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregRC, hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)), hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
            hregMP r (fun hm => hr (reg_mem_of_subset rfl hm)), hregParR r (fun hm => hr (reg_mem_of_subset rfl hm)),
            hregAR r (fun hm => hr (reg_mem_of_subset rfl hm))]
        have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 (htN l - 1) := by
          rw [hregCp3 .x20 (by decide), hregCp2 .x20 (by decide), hregCp1 .x20 (by decide), hregCp0 .x20 (by decide),
            hregRC, hregHM .x20 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregMP .x20 (by decide),
            hregParR .x20 (by decide), hregAR .x20 (by decide), hs5_20]
          congr 1; rw [hN_eq, hpow]
        have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (htN l) := (hreg59 .x21 (by decide)).trans ((hreg5 .x21 (by decide)).trans ((hreg04 .x21 (by decide)).trans h21))
        have haddN : BitVec.ofNat 64 (htN l - 1) + 1#64 = BitVec.ofNat 64 (htN l) := by fin_cases l <;> decide
        have ht_pc : t.pc = SG_HS_BASE + BitVec.ofNat 64 (4 * 190) := by
          rw [ht, SymState.toState_pc]
          simp only [hsSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval, hs9_20, hs9_21, haddN, bv_ult_eq, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
        have hmem6t : MemEqOutside [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s6 t := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by simp)
          have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
          rw [hmemEnd a, hmemCp3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
            hmemCp2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
            hmemCp1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
            hmemCp0 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact hC),
            hmemRC a, hmemHM a (fun rng hrng => by simp only [hashBufRange, List.mem_singleton] at hrng; subst hrng; exact hH),
            hs7a, jal_getMem, hmemMP a, hmemParR a]
        have hmem5t : MemEqOutside ((if 1 = (lf / 2 ^ h1) ^^^ 1 then
            [(ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1))] else []) ++
            [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)]) s5 t := fun a ha => by
          have hH := ha (0x1000, 0x1060) (by cases decide (1 = (lf / 2 ^ h1) ^^^ 1) <;> simp)
          have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by cases decide (1 = (lf / 2 ^ h1) ^^^ 1) <;> simp)
          rw [hmem6t a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hC]),
            hmemAR a (fun rng hrng => ha rng (List.mem_append_left _ hrng))]
        have hstFin := (((((hstRC.trans hstCp0).trans hstCp1).trans hstCp2).trans hstCp3).trans hstEnd)
        have hxor_ltN : lf ^^^ 1 < 2 ^ htH l := Nat.xor_lt_two_pow hlf (Nat.one_lt_two_pow (by omega))
        have hind_x : (if 0 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (0 + 1) * 2 ^ h1 then 1 else 0) +
            (if 1 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (1 + 1) * 2 ^ h1 then 1 else 0) = 1 := by
          rw [hpow] at hxor_ltN; split_ifs <;> omega
        refine ⟨15, 15, t, by decide, Steps.of_eq hstFin (by simp [hsSymRootChk.res, hsSymRootCp0.res, hsSymRootCp1.res, hsSymRootCp2.res, hsSymRootCp3.res, hsSymLfNext.res])
            (by simp [hsSymRootChk.res, hsSymRootCp0.res, hsSymRootCp1.res, hsSymRootCp2.res, hsSymRootCp3.res, hsSymLfNext.res]),
          ht_pc,
          (hregEnd .x2 (by decide)).trans ((hreg59 .x2 (by decide)).trans hs5_sp),
          ?_, ?_,
          ⟨(hmemEnd _).trans hclaim9.1, (hmemEnd _).trans hclaim9.2.1, (hmemEnd _).trans hclaim9.2.2.1, (hmemEnd _).trans hclaim9.2.2.2⟩,
          fun r hr => (hregEnd r (fun hm => hr (reg_mem_of_subset rfl hm))).trans ((hreg59 r hr).trans ((hreg5 r hr).trans (hreg04 r hr))),
          ?_,
          by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymParChk.res, hsSymPush.res, hsSymLfNext.res, hsSymMergePre.res, hsSubSteps, htTreeSteps] at hc1_st hc2_st ⊢
             rw [hN_eq, hpow]
             have hm : 2 * 2 ^ h1 * (wotsLeafSteps l + 25) = 2 ^ h1 * (wotsLeafSteps l + 25) + 2 ^ h1 * (wotsLeafSteps l + 25) := by ring
             rw [hm]; omega,
          by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hsSymParChk.res, hsSymPush.res, hsSymLfNext.res, hsSymMergePre.res, hsSubCycles, htTreeCycles] at hc1_cyc hc2_cyc ⊢
             rw [hN_eq, hpow]
             have hm : 2 * 2 ^ h1 * (wotsLeafCycles l + 25) = 2 ^ h1 * (wotsLeafCycles l + 25) + 2 ^ h1 * (wotsLeafCycles l + 25) := by ring
             have hm2 : 2 * 2 ^ h1 * (120 + ORACLE_QUERY_RISCV_CYCLES) = 2 ^ h1 * (120 + ORACLE_QUERY_RISCV_CYCLES) + 2 ^ h1 * (120 + ORACLE_QUERY_RISCV_CYCLES) := by ring
             have h2ge1 : 1 ≤ 2 ^ h1 := Nat.one_le_pow _ 2 (by decide)
             have hm3 : (2 ^ h1 - 1) * (120 + ORACLE_QUERY_RISCV_CYCLES) + (120 + ORACLE_QUERY_RISCV_CYCLES) = 2 ^ h1 * (120 + ORACLE_QUERY_RISCV_CYCLES) := by
               have := Nat.sub_add_cancel h2ge1; calc _ = ((2 ^ h1 - 1) + 1) * (120 + ORACLE_QUERY_RISCV_CYCLES) := by ring
                 _ = 2 ^ h1 * (120 + ORACLE_QUERY_RISCV_CYCLES) := by rw [this]
             rw [hm, hm2]; omega,
          by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, hsSubBlocks, htTreeBlocks]
             rw [hN_eq, hpow]
             have hsub_eq : (2 ^ h1 - (if 0 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (0 + 1) * 2 ^ h1 then 1 else 0)) +
               (2 ^ h1 - (if 1 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (1 + 1) * 2 ^ h1 then 1 else 0)) = 2 * 2 ^ h1 - 1 := by omega
             have hsub1 : (2 ^ h1 - 1) + (2 ^ h1 - 1) + 1 = 2 * 2 ^ h1 - 1 := by omega
             calc _ = ((2 ^ h1 - (if 0 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (0 + 1) * 2 ^ h1 then 1 else 0)) +
                       (2 ^ h1 - (if 1 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (1 + 1) * 2 ^ h1 then 1 else 0))) * wotsLeafBlocks l +
                       ((2 ^ h1 - 1) + (2 ^ h1 - 1) + 1) := by ring
               _ = _ := by rw [hsub_eq, hsub1],
          by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, hsSubCalls, htTreeCalls]
             rw [hN_eq, hpow]
             have hsub_eq : (2 ^ h1 - (if 0 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (0 + 1) * 2 ^ h1 then 1 else 0)) +
               (2 ^ h1 - (if 1 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (1 + 1) * 2 ^ h1 then 1 else 0)) = 2 * 2 ^ h1 - 1 := by omega
             have hsub1 : (2 ^ h1 - 1) + (2 ^ h1 - 1) + 1 = 2 * 2 ^ h1 - 1 := by omega
             calc _ = ((2 ^ h1 - (if 0 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (0 + 1) * 2 ^ h1 then 1 else 0)) +
                       (2 ^ h1 - (if 1 * 2 ^ h1 ≤ (lf ^^^ 1) ∧ (lf ^^^ 1) < (1 + 1) * 2 ^ h1 then 1 else 0))) * wotsLeafCalls l +
                       ((2 ^ h1 - 1) + (2 ^ h1 - 1) + 1) := by ring
               _ = _ := by rw [hsub_eq, hsub1]⟩
        · -- Tapped `WOTS` chains in `NARR`
          intro ch; dsimp only
          by_cases hinL : lf < 2 ^ h1
          · have hdec : decide (lf < 2 ^ h1) = true := decide_eq_true hinL
            have hdiv : lf / 2 ^ h1 = 0 := Nat.div_eq_of_lt hinL
            have hsibR : 1 = (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; rfl
            have hsibL_ne : 0 ≠ (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; decide
            have hninR : ¬ (1 * 2 ^ h1 ≤ lf ∧ lf < (1 + 1) * 2 ^ h1) := by simp; omega
            obtain ⟨hLw1, _⟩ := hs1_in (by simp) (by simpa using hinL)
            have hmem1t : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1)),
                (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1600, 0x1780),
                (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s1 t := fun a ha => by
              have hN := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1)) (by simp)
              have hH := ha (0x1000, 0x1060) (by simp)
              have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
              have hW := ha (0x1600, 0x1780) (by simp)
              have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)) (by simp)
              have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
              rw [hmem5t a (fun rng hrng => by
                    rw [if_pos hsibR] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl | rfl <;> [exact hN; exact hH; exact hC]),
                  hmem5 a (fun rng hrng => by
                    unfold hsSubWorkRanges at hrng; rw [if_neg hninR] at hrng
                    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS]),
                  hmem14 a (fun rng hrng => by
                    rw [if_neg hsibL_ne] at hrng
                    simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; omega)]
            simp only [hdec, ↓reduceIte]
            exact narrNodeC_of_memEqOutside (hLw1 ch) hmem1t (by have := ch.isLt; omega) (fun rng hrng => by
              have := ch.isLt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (simp only [ADDR_NARR, ADDR_CLAIM, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
          · have hinR : 1 * 2 ^ h1 ≤ lf ∧ lf < (1 + 1) * 2 ^ h1 := by rw [hpow] at hlf; simp; omega
            have hdec : decide (lf < 2 ^ h1) = false := decide_eq_false hinL
            have hdiv : lf / 2 ^ h1 = 1 := nat_div_eq_of_bounds (by positivity) (by omega) (by rw [hpow] at hlf; omega)
            have hsibR_ne : 1 ≠ (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; decide
            obtain ⟨hRw5, _⟩ := hs5_in hinR.1 hinR.2
            simp only [hdec, Bool.false_eq_true, ↓reduceIte]
            exact narrNodeC_of_memEqOutside (hRw5 ch) (fun a ha => hmem5t a (fun rng hrng => by simp only [hsibR_ne, ↓reduceIte, List.nil_append] at hrng; exact ha rng hrng))
              (by have := ch.isLt; omega) (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, ADDR_CLAIM, BitVec.toNat_ofNat]; omega))
        · -- Tapped `AUTH[0..htH l - 1]` in `NARR`
          intro j; have hjlt := j.isLt; dsimp only
          by_cases hinL : lf < 2 ^ h1
          · have hdec : decide (lf < 2 ^ h1) = true := decide_eq_true hinL
            have hdiv : lf / 2 ^ h1 = 0 := Nat.div_eq_of_lt hinL
            have hsibR : 1 = (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; rfl
            have hsibL_ne : 0 ≠ (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; decide
            have hninR : ¬ (1 * 2 ^ h1 ≤ lf ∧ lf < (1 + 1) * 2 ^ h1) := by simp; omega
            obtain ⟨_, hLa1⟩ := hs1_in (by simp) (by simpa using hinL)
            by_cases hjh1 : j.val = h1
            · simp only [hjh1, ↓reduceIte, hdec]
              have haR := hs6_authR hsibR
              simp only [show h1 ≠ 0 by omega, ↓reduceIte] at haR
              exact narrNodeM_of_memEqOutside haR hmem6t (by omega) (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, ADDR_CLAIM, BitVec.toNat_ofNat]; omega))
            · simp only [hjh1, ↓reduceIte, hdec]
              have hmem1t : MemEqOutside [(ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1)),
                  (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1600, 0x1780),
                  (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s1 t := fun a ha => by
                have hN := ha (ADDR_NARR.toNat + 32 * (htAuthBase l + h1), ADDR_NARR.toNat + 32 * (htAuthBase l + h1 + 1)) (by simp)
                have hH := ha (0x1000, 0x1060) (by simp)
                have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                have hW := ha (0x1600, 0x1780) (by simp)
                have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)) (by simp)
                have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
                rw [hmem5t a (fun rng hrng => by
                      rw [if_pos hsibR] at hrng
                      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                      rcases hrng with rfl | rfl | rfl <;> [exact hN; exact hH; exact hC]),
                    hmem5 a (fun rng hrng => by
                      unfold hsSubWorkRanges at hrng; rw [if_neg hninR] at hrng
                      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS]),
                    hmem14 a (fun rng hrng => by
                      rw [if_neg hsibL_ne] at hrng
                      simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; omega)]
              exact narrNodeM_of_memEqOutside (hLa1 j (by omega)) hmem1t (by omega) (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [ADDR_NARR, ADDR_CLAIM, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
          · have hinR : 1 * 2 ^ h1 ≤ lf ∧ lf < (1 + 1) * 2 ^ h1 := by rw [hpow] at hlf; simp; omega
            have hdec : decide (lf < 2 ^ h1) = false := decide_eq_false hinL
            have hdiv : lf / 2 ^ h1 = 1 := nat_div_eq_of_bounds (by positivity) (by omega) (by rw [hpow] at hlf; omega)
            have hsibL : 0 = (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; rfl
            have hsibR_ne : 1 ≠ (lf / 2 ^ h1) ^^^ 1 := by rw [hdiv]; decide
            obtain ⟨_, hRa5⟩ := hs5_in hinR.1 hinR.2
            have hmem5t' : MemEqOutside [(0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32)] s5 t := fun a ha =>
              hmem5t a (fun rng hrng => by simp only [hsibR_ne, ↓reduceIte, List.nil_append] at hrng; exact ha rng hrng)
            by_cases hjh1 : j.val = h1
            · simp only [hjh1, ↓reduceIte, hdec, Bool.false_eq_true]
              have haL := hs2_authL hsibL
              simp only [show h1 ≠ 0 by omega, ↓reduceIte] at haL
              have hmem2t : MemEqOutside [(ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)),
                  (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + h1)),
                  (0x1000, 0x1060), (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32), (0x1600, 0x1780),
                  (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)), (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat)] s2 t := fun a ha => by
                have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by simp)
                have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + h1)) (by simp)
                have hH := ha (0x1000, 0x1060) (by simp)
                have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by simp)
                have hW := ha (0x1600, 0x1780) (by simp)
                have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (h1 + 1)) (by simp)
                have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by simp)
                rw [hmem5t' a (fun rng hrng => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> [exact hH; exact hC]),
                  hmem5 a (fun rng hrng => by
                    unfold hsSubWorkRanges at hrng; rw [if_pos hinR] at hrng
                    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; exact hNA; exact hH; exact hW; omega; exact hS]),
                  hmemNext a, hmemPush a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega), hmemParL a]
              exact narrNodeM_of_memEqOutside haL hmem2t (by omega) (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (simp only [ADDR_NARR, ADDR_CLAIM, ADDR_MSTACK, WL_SP_FRAME, HS_SP_FRAME, BitVec.toNat_ofNat]; omega))
            · simp only [hjh1, ↓reduceIte, hdec, Bool.false_eq_true]
              exact narrNodeM_of_memEqOutside (hRa5 j (by omega)) hmem5t' (by omega) (fun rng hrng => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl <;> (left; simp only [ADDR_NARR, ADDR_CLAIM, BitVec.toNat_ofNat]; omega))
        · -- `MemEqOutside (htTreeMemRanges l) s t`
          intro a ha
          have hNW := ha (ADDR_NARR.toNat + 32 * htWotsBase l, ADDR_NARR.toNat + 32 * (htWotsBase l + htL l)) (by unfold htTreeMemRanges; simp)
          have hNA := ha (ADDR_NARR.toNat + 32 * htAuthBase l, ADDR_NARR.toNat + 32 * (htAuthBase l + htH l)) (by unfold htTreeMemRanges; simp)
          have hH := ha (0x1000, 0x1060) (by unfold htTreeMemRanges; simp)
          have hC := ha (ADDR_CLAIM.toNat, ADDR_CLAIM.toNat + 32) (by unfold htTreeMemRanges; simp)
          have hW := ha (0x1600, 0x1780) (by unfold htTreeMemRanges; simp)
          have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * htH l) (by unfold htTreeMemRanges; simp)
          have hS := ha (WL_SP_FRAME.toNat, HS_SP_FRAME.toNat) (by unfold htTreeMemRanges; simp)
          rw [hmem5t a (fun rng hrng => by
                by_cases hm : 1 = (lf / 2 ^ h1) ^^^ 1
                · rw [if_pos hm] at hrng
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                  rcases hrng with rfl | rfl | rfl <;> [omega; exact hH; exact hC]
                · rw [if_neg hm] at hrng
                  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> [exact hH; exact hC]),
              hmem5 a (fun rng hrng => by
                unfold hsSubWorkRanges at hrng; by_cases hin : 1 * 2 ^ h1 ≤ lf ∧ lf < (1 + 1) * 2 ^ h1
                · rw [if_pos hin] at hrng
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; omega; exact hH; exact hW; omega; exact hS]
                · rw [if_neg hin] at hrng
                  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS]),
              hmem14 a (fun rng hrng => by
                by_cases hm : 0 = (lf / 2 ^ h1) ^^^ 1
                · rw [if_pos hm] at hrng
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                  rcases hrng with rfl | rfl <;> omega
                · rw [if_neg hm] at hrng
                  simp only [List.nil_append, List.mem_singleton] at hrng; subst hrng; omega),
              hmem1 a (fun rng hrng => by
                unfold hsSubWorkRanges at hrng; by_cases hin : 0 * 2 ^ h1 ≤ lf ∧ lf < (0 + 1) * 2 ^ h1
                · rw [if_pos hin] at hrng
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact hNW; omega; exact hH; exact hW; omega; exact hS]
                · rw [if_neg hin] at hrng
                  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> [exact hH; exact hW; omega; exact hS])])).conseq
        (by simp only [hsSymParChk.res, hsSymPush.res, hsSymLfNext.res]; omega) (fun _ _ _ h _ => h))
  exact hstep.conseq (by
    unfold hsSubSteps htTreeSteps; rw [hN_eq, hpow]
    have hm : 2 * 2 ^ h1 * (wotsLeafSteps l + 25) = 2 ^ h1 * (wotsLeafSteps l + 25) + 2 ^ h1 * (wotsLeafSteps l + 25) := by ring
    rw [hm]; omega) (fun _ _ _ h _ => h)


/-! ============================================================================
    SECTION 6: Upfront Layer-3 Tree Cache (`SG_CODE_l3_build_cache`, `0x24f8#64`, 91 insns)
    ============================================================================ -/

abbrev SG_L3C_BASE : Word := 0x24f8#64

/-- A single Layer-3 cached Merkle node `(h, idx)` stored at `ADDR_L3_TREE + 32 * ((256 / 2^h) + idx)`. -/
def L3TreeNode (s : MachineState) (h idx : Nat) (v : NodeM) : Prop :=
  let slot := 256 / 2 ^ h + idx
  s.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot)) = v.1 ∧
  s.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot + 8)) = v.2.1.zeroExtend 64 ∧
  s.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * slot + 16)) = quint64 v.2.2

/-- Full Layer-3 tree cache invariant (`tree[2..511]` at `ADDR_L3_TREE = 0xC000..0x10000`). -/
def L3CacheInMem (s : MachineState) (tbl : Nat → Nat → NodeM) : Prop :=
  ∀ h : Nat, h ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ h → L3TreeNode s h idx (tbl h idx)

theorem L3CacheInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {tbl : Nat → Nat → NodeM} (h : L3CacheInMem s tbl) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0xc000 ∨ 0x10000 ≤ rng.1) : L3CacheInMem t tbl := by
  intro lvl hlvl idx hidx
  have hslot_lt : 256 / 2 ^ lvl + idx < 512 := by
    have hpow : 256 / 2 ^ lvl ≤ 256 := Nat.div_le_self 256 _
    omega
  have hget : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) =
      s.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) := fun off hoff =>
    hm _ (fun rng hrng => by
      have ha : (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)).toNat =
          0xc000 + 32 * (256 / 2 ^ lvl + idx) + off := by
        simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; rcases hdisj rng hrng with h1 | h2 <;> omega)
  have hv := h lvl hlvl idx hidx
  exact ⟨(hget 0 (by decide)).trans hv.1, (hget 8 (by decide)).trans hv.2.1, (hget 16 (by decide)).trans hv.2.2⟩

/-- Monadic oracle ideal for building Layer-3 subtree `(k, p)` into `ADDR_L3_TREE` (`k = 0..7`). -/
def l3SubtreeIdeal (skSeed : Node) : (k p : Nat) → OracleComp HashSpec (NodeM × (Nat → Nat → NodeM))
  | 0, p =>
    wotsLeafSignIdeal skSeed ⟨3, by decide⟩ p 0#64 false (fun _ => 0) >>= fun res =>
    pure (res.1, fun h idx => if h = 0 ∧ idx = p then res.1 else zeroNodeM)
  | k + 1, p =>
    l3SubtreeIdeal skSeed k (2 * p) >>= fun L =>
    l3SubtreeIdeal skSeed k (2 * p + 1) >>= fun R =>
    qQuery (reqXmssNode 3 (k + 1) p 0#64 L.1 R.1) >>= fun ans =>
    let cur := loNodeM ans
    pure (cur, fun h idx =>
      if h = k + 1 ∧ idx = p then cur
      else if idx < (2 * p + 1) * 2 ^ (k - h) then L.2 h idx
      else R.2 h idx)

/-- Monadic oracle ideal for `l3_build_cache` (`tree[2..511]`, `339,710` blocks, `338,430` calls). -/
def l3BuildCacheIdeal (skSeed : Node) : OracleComp HashSpec (Nat → Nat → NodeM) :=
  l3SubtreeIdeal skSeed 7 0 >>= fun L =>
  l3SubtreeIdeal skSeed 7 1 >>= fun R =>
  pure (fun h idx => if idx < 2 ^ (7 - h) then L.2 h idx else R.2 h idx)

private theorem evalWithAnswerFn_l3SubtreeIdeal (h : Hash) (skSeed : Node) :
    ∀ (k p : Nat),
      let r := evalWithAnswerFn h (l3SubtreeIdeal skSeed k p)
      r.1 = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 k p ∧
      (∀ lvl : Nat, lvl ≤ k → ∀ idx : Nat,
        p * 2 ^ (k - lvl) ≤ idx → idx < (p + 1) * 2 ^ (k - lvl) →
        r.2 lvl idx = xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 lvl idx) := by
  intro k
  induction k with
  | zero =>
    intro p; dsimp only
    simp only [l3SubtreeIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hwl := (evalWithAnswerFn_wotsLeafSignIdeal h skSeed ⟨3, by decide⟩ p 0#64 false (fun _ => 0) (fun h => by cases h)).1
    refine ⟨by simpa [xmssNodeMF] using hwl, fun lvl hlvl idx h1 h2 => ?_⟩
    have hl0 : lvl = 0 := by omega
    have hi : idx = p := by simp [hl0] at h1 h2; omega
    subst hl0; subst hi; simpa [xmssNodeMF] using hwl
  | succ k ih =>
    intro p; dsimp only
    simp only [l3SubtreeIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_qQuery, evalWithAnswerFn_pure]
    have hL := ih (2 * p)
    have hR := ih (2 * p + 1)
    dsimp only at hL hR
    refine ⟨?_, fun lvl hlvl idx h1 h2 => ?_⟩
    · rw [xmssNodeMF, hL.1, hR.1]
    · by_cases htop : lvl = k + 1
      · subst htop
        have hi : idx = p := by simp at h1 h2; omega
        subst hi
        simp only [and_self, ↓reduceIte]; rw [xmssNodeMF, hL.1, hR.1]
      · have hle : lvl ≤ k := by omega
        have hpow : 2 ^ (k + 1 - lvl) = 2 * 2 ^ (k - lvl) := by
          rw [show k + 1 - lvl = (k - lvl) + 1 by omega, pow_succ]; ring
        have hlo : p * 2 ^ (k + 1 - lvl) = (2 * p) * 2 ^ (k - lvl) := by rw [hpow]; ring
        have hhi : (p + 1) * 2 ^ (k + 1 - lvl) = (2 * p + 1 + 1) * 2 ^ (k - lvl) := by rw [hpow]; ring
        rw [hlo] at h1; rw [hhi] at h2
        simp only [htop, false_and, ↓reduceIte]
        by_cases hmid : idx < (2 * p + 1) * 2 ^ (k - lvl)
        · rw [if_pos hmid]; exact hL.2 lvl hle idx h1 hmid
        · rw [if_neg hmid]; exact hR.2 lvl hle idx (by omega) h2

theorem evalWithAnswerFn_l3BuildCacheIdeal (h : Hash) (skSeed : Node) :
    ∀ lvl : Nat, lvl ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ lvl →
      evalWithAnswerFn h (l3BuildCacheIdeal skSeed) lvl idx =
        xmssNodeMF h skSeed ⟨3, by decide⟩ 0#64 lvl idx := by
  intro lvl hlvl idx hidx
  simp only [l3BuildCacheIdeal, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have hL := evalWithAnswerFn_l3SubtreeIdeal h skSeed 7 0
  have hR := evalWithAnswerFn_l3SubtreeIdeal h skSeed 7 1
  dsimp only at hL hR
  have hdiv : 256 / 2 ^ lvl = 2 * 2 ^ (7 - lvl) := by
    interval_cases lvl <;> decide
  rw [hdiv] at hidx
  by_cases hmid : idx < 2 ^ (7 - lvl)
  · rw [if_pos hmid]
    exact hL.2 lvl hlvl idx (by simp) (by simpa using hmid)
  · rw [if_neg hmid]
    exact hR.2 lvl hlvl idx (by simpa using (show 2 ^ (7 - lvl) ≤ idx by omega)) (by omega)

theorem l3SubtreeIdeal_bounded (skSeed : Node) :
    ∀ k p, AllQueriesBounded (l3SubtreeIdeal skSeed k p) := by
  intro k
  induction k with
  | zero =>
    intro p; unfold l3SubtreeIdeal
    exact allQueriesBounded_bind (wotsLeafSignIdeal_bounded ..) fun _ => trivial
  | succ k ih =>
    intro p; unfold l3SubtreeIdeal
    refine allQueriesBounded_bind (ih (2 * p)) fun _ =>
      allQueriesBounded_bind (ih (2 * p + 1)) fun _ =>
      allQueriesBounded_bind ⟨by show (0 : Nat) < 6; decide, fun _ => trivial⟩ fun _ => trivial

theorem l3BuildCacheIdeal_bounded (skSeed : Node) :
    AllQueriesBounded (l3BuildCacheIdeal skSeed) :=
  allQueriesBounded_bind (l3SubtreeIdeal_bounded skSeed 7 0) fun _ =>
    allQueriesBounded_bind (l3SubtreeIdeal_bounded skSeed 7 1) fun _ => trivial

private theorem l3cSub (k n : Nat) (blk : List (BitVec 32))
    (h : blk = (SG_CODE_l3_build_cache.drop k).take n) (hle : k + n ≤ 91) :
    CodeAt signImage (SG_L3C_BASE + BitVec.ofNat 64 (4 * k)) blk := by
  rw [h]; exact CodeAt.sub codeAt_SG_l3_build_cache k n hle

private def l3cBlkProl : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 0).take 12
private def l3cBlkLfCall : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 12).take 4
private def l3cBlkLfRet : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 17).take 5
private def l3cBlkStore : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 22).take 9
private def l3cBlkH7Chk : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 31).take 2
private def l3cBlkParChk : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 33).take 2
private def l3cBlkPush : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 35).take 8
private def l3cBlkMergePre : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 43).take 18
private def l3cBlkMergePost : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 63).take 4
private def l3cBlkLfNext : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 67).take 2
private def l3cBlkTgt : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 69).take 11
private def l3cBlkEp : List (BitVec 32) := (SG_CODE_l3_build_cache.drop 80).take 10

shrincs_block l3cSymProl := symRun {} l3cBlkProl 0x1000#64 16
shrincs_block l3cSymLfCall := symRun {} l3cBlkLfCall 0x1000#64 8
shrincs_block l3cSymLfRet := symRun {} l3cBlkLfRet 0x1000#64 8
shrincs_block l3cSymStore := symRun {} l3cBlkStore 0x1000#64 14
shrincs_block l3cSymH7Chk := symRun {} l3cBlkH7Chk 0x1000#64 4
shrincs_block l3cSymParChk := symRun {} l3cBlkParChk 0x1000#64 4
shrincs_block l3cSymPush := symRun {} l3cBlkPush 0x1000#64 12
shrincs_block l3cSymMergePre := symRun {} l3cBlkMergePre 0x1000#64 24
shrincs_block l3cSymMergePost := symRun {} l3cBlkMergePost 0x1000#64 8
shrincs_block l3cSymLfNext := symRun {} l3cBlkLfNext 0x1000#64 4
shrincs_block l3cSymTgt := symRun {} l3cBlkTgt 0x1000#64 16
shrincs_block l3cSymEp := symRun {} l3cBlkEp 0x1000#64 14

private theorem l3cIndepProl : allPcIndep l3cBlkProl = true := rfl
private theorem l3cIndepLfCall : allPcIndep l3cBlkLfCall = true := rfl
private theorem l3cIndepLfRet : allPcIndep l3cBlkLfRet = true := rfl
private theorem l3cIndepStore : allPcIndep l3cBlkStore = true := rfl
private theorem l3cIndepH7Chk : allPcIndep l3cBlkH7Chk = true := rfl
private theorem l3cIndepParChk : allPcIndep l3cBlkParChk = true := rfl
private theorem l3cIndepPush : allPcIndep l3cBlkPush = true := rfl
private theorem l3cIndepMergePre : allPcIndep l3cBlkMergePre = true := rfl
private theorem l3cIndepMergePost : allPcIndep l3cBlkMergePost = true := rfl
private theorem l3cIndepLfNext : allPcIndep l3cBlkLfNext = true := rfl
private theorem l3cIndepTgt : allPcIndep l3cBlkTgt = true := rfl
private theorem l3cIndepEp : allPcIndep l3cBlkEp = true := rfl

private theorem l3cMemNilLfCall : l3cSymLfCall.res.st.mem = [] := rfl
private theorem l3cMemNilLfRet : l3cSymLfRet.res.st.mem = [] := rfl
private theorem l3cMemNilH7Chk : l3cSymH7Chk.res.st.mem = [] := rfl
private theorem l3cMemNilParChk : l3cSymParChk.res.st.mem = [] := rfl
private theorem l3cMemNilMergePre : l3cSymMergePre.res.st.mem = [] := rfl
private theorem l3cMemNilMergePost : l3cSymMergePost.res.st.mem = [] := rfl
private theorem l3cMemNilLfNext : l3cSymLfNext.res.st.mem = [] := rfl
private theorem l3cMemNilEp : l3cSymEp.res.st.mem = [] := rfl

private theorem l3c_slot_inj {h1 i1 h2 i2 : Nat}
    (hh1 : h1 ≤ 7) (hi1 : i1 < 256 / 2 ^ h1)
    (hh2 : h2 ≤ 7) (hi2 : i2 < 256 / 2 ^ h2)
    (heq : 256 / 2 ^ h1 + i1 = 256 / 2 ^ h2 + i2) : h1 = h2 ∧ i1 = i2 := by
  have h1s : 256 / 2 ^ h1 = 2 ^ (8 - h1) := by interval_cases h1 <;> decide
  have h2s : 256 / 2 ^ h2 = 2 ^ (8 - h2) := by interval_cases h2 <;> decide
  rw [h1s] at hi1 heq; rw [h2s] at hi2 heq
  by_cases hlt : h1 < h2
  · have hpow : 2 ^ (8 - h2 + 1) ≤ 2 ^ (8 - h1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow; omega
  · by_cases hgt : h2 < h1
    · have hpow : 2 ^ (8 - h1 + 1) ≤ 2 ^ (8 - h2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hpow; omega
    · have hheq : h1 = h2 := by omega
      subst hheq; exact ⟨rfl, by omega⟩

private theorem l3c_addr_slot_fold (h idx off : Nat) (hh : h ≤ 7) (hidx : idx < 256 / 2 ^ h) (_hoff : off < 32) :
    (((256#64 >>> ((BitVec.ofNat 64 h).toNat % 64)) + BitVec.ofNat 64 idx) <<< 5) + BitVec.ofNat 64 (0xc000 + off) =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + off) := by
  have hshr : (256#64 : Word) >>> ((BitVec.ofNat 64 h).toNat % 64) = BitVec.ofNat 64 (256 / 2 ^ h) := by
    interval_cases h <;> decide
  have hbound : 256 / 2 ^ h + idx < 512 := by
    have : 256 / 2 ^ h ≤ 256 := Nat.div_le_self 256 _
    omega
  rw [hshr, ← bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

private theorem l3c_store_spec (h idx : Nat) (hh : h ≤ 7) (hidx : idx < 256 / 2 ^ h)
    (v : NodeM) (s : MachineState)
    (hpc : s.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 22))
    (h18 : s.getReg .x18 = v.1) (h19 : s.getReg .x19 = v.2.1.zeroExtend 64) (h20 : s.getReg .x20 = quint64 v.2.2)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 h) (h22 : s.getReg .x22 = BitVec.ofNat 64 idx) :
    ∃ t,
      Steps signImage s 9 9 t ∧
      t.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 31) ∧
      L3TreeNode t h idx v ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0xc000 + 32 * (256 / 2 ^ h + idx), 0xc000 + 32 * (256 / 2 ^ h + idx) + 24)] s t := by
  have hslot_lt : 256 / 2 ^ h + idx < 512 := by
    have : 256 / 2 ^ h ≤ 256 := Nat.div_le_self 256 _
    omega
  have had : (((256#64 >>> ((BitVec.ofNat 64 h).toNat % 64)) + BitVec.ofNat 64 idx) <<< 5) + 0xc000#64 =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx)) := by
    simpa only [Nat.add_zero] using l3c_addr_slot_fold h idx 0 hh hidx (by decide)
  have had8 : (((256#64 >>> ((BitVec.ofNat 64 h).toNat % 64)) + BitVec.ofNat 64 idx) <<< 5) + 0xc008#64 =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 8) :=
    l3c_addr_slot_fold h idx 8 hh hidx (by decide)
  have had16 : (((256#64 >>> ((BitVec.ofNat 64 h).toNat % 64)) + BitVec.ofNat 64 idx) <<< 5) + 0xc010#64 =
      ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 16) :=
    l3c_addr_slot_fold h idx 16 hh hidx (by decide)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hobl : l3cSymStore.res.obligs s := by
    simp only [Result.obligs, l3cSymStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      h21, h22, hsh5, had, had8, had16, BitVec.add_zero]
    refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_L3_TREE, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hst := symRun_reloc l3cSymStore l3cIndepStore (l3cSub 22 9 l3cBlkStore rfl (by decide)) s hpc hobl
  set t := l3cSymStore.res.st.toState s (l3cSymStore.res.pc.eval s + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with ht
  have ht_pc : t.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 31) := by
    rw [ht, SymState.toState_pc]; simp only [l3cSymStore.res, E.eval]; decide
  have hreg : RegsPreserved [.x5, .x6] s t := SymState.regsPreserved (by decide) s _
  have hmem : MemEqOutside [(0xc000 + 32 * (256 / 2 ^ h + idx), 0xc000 + 32 * (256 / 2 ^ h + idx) + 24)] s t := by
    rw [ht]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0xc000 + 32 * (256 / 2 ^ h + idx), 0xc000 + 32 * (256 / 2 ^ h + idx) + 24) (by simp)
    simp only [l3cSymStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, h21, h22, hsh5, had, had8, had16, BitVec.add_zero] at heq
       have := congrArg BitVec.toNat heq; simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)
  have hnode : L3TreeNode t h idx v := by
    have hne0_8 : ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx)) ≠ ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 8) := by
      intro h'; have := congrArg BitVec.toNat h'; simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have hne0_16 : ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx)) ≠ ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 16) := by
      intro h'; have := congrArg BitVec.toNat h'; simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    have hne8_16 : ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 8) ≠ ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ h + idx) + 16) := by
      intro h'; have := congrArg BitVec.toNat h'; simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [ht, SymState.toState_getMem]; simp only [l3cSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h18, h19, h20, h21, h22, hsh5, had, had8, had16, BitVec.add_zero, hne0_16, hne0_8, ↓reduceIte]
    · rw [ht, SymState.toState_getMem]; simp only [l3cSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h18, h19, h20, h21, h22, hsh5, had, had8, had16, BitVec.add_zero, hne8_16, ↓reduceIte]
    · rw [ht, SymState.toState_getMem]; simp only [l3cSymStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h18, h19, h20, h21, h22, hsh5, had, had8, had16, BitVec.add_zero, ↓reduceIte]
  exact ⟨t, Steps.of_eq hst rfl rfl, ht_pc, hnode, hreg, hmem⟩

private def L3SubHolds (s : MachineState) (k p : Nat) (tbl : Nat → Nat → NodeM) : Prop :=
  ∀ lvl : Nat, lvl ≤ k → ∀ idx : Nat, p * 2 ^ (k - lvl) ≤ idx → idx < (p + 1) * 2 ^ (k - lvl) →
    L3TreeNode s lvl idx (tbl lvl idx)

private def L3SubMemOut (k p : Nat) (s t : MachineState) : Prop :=
  MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * k),
    (0xc000, 0x10000), (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat)] s t ∧
  (∀ lvl : Nat, lvl ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ lvl →
    ¬ (lvl ≤ k ∧ p * 2 ^ (k - lvl) ≤ idx ∧ idx < (p + 1) * 2 ^ (k - lvl)) →
    ∀ off : Nat, off < 24 →
      t.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) =
      s.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)))

private def l3SubSteps (k : Nat) : Nat := 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) + (2 ^ k - 1) * 90
private def l3SubCycles (k : Nat) : Nat :=
  2 ^ k * (wotsLeafCycles ⟨3, by decide⟩ + 40) + (2 ^ k - 1) * (100 + ORACLE_QUERY_RISCV_CYCLES)
private def l3SubBlocks (k : Nat) : Nat := 2 ^ k * wotsLeafBlocks ⟨3, by decide⟩ + (2 ^ k - 1)
private def l3SubCalls (k : Nat) : Nat := 2 ^ k * wotsLeafCalls ⟨3, by decide⟩ + (2 ^ k - 1)

private def l3SubClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x28, .x29, .x30, .x31]

private theorem l3c_div_pow2_mul (lvl : Nat) (h : lvl ≤ 7) : 256 / 2 ^ lvl * 2 ^ lvl = 256 := by
  interval_cases lvl <;> decide

private theorem l3c_subtree_spec (skSeed : Node) :
    ∀ (k p : Nat) (_hk : k ≤ 7) (_hp : (p + 1) * 2 ^ k ≤ 256) (s : MachineState),
      s.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x2 = L3C_SP_FRAME →
      s.getReg .x8 = BitVec.ofNat 64 (p * 2 ^ k) →
      s.getReg .x9 = 256#64 →
      SkSeedAt s skSeed → RodataAt s →
      SimRun signImage s (l3SubtreeIdeal skSeed k p) (l3SubSteps k)
        (fun t res c =>
          t.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 31) ∧
          t.getReg .x2 = L3C_SP_FRAME ∧
          t.getReg .x8 = BitVec.ofNat 64 ((p + 1) * 2 ^ k - 1) ∧
          t.getReg .x9 = 256#64 ∧
          t.getReg .x18 = res.1.1 ∧
          t.getReg .x19 = res.1.2.1.zeroExtend 64 ∧
          t.getReg .x20 = quint64 res.1.2.2 ∧
          t.getReg .x21 = BitVec.ofNat 64 k ∧
          t.getReg .x22 = BitVec.ofNat 64 p ∧
          L3SubHolds t k p res.2 ∧
          RegsPreserved l3SubClob s t ∧
          L3SubMemOut k p s t ∧
          c.steps ≤ l3SubSteps k ∧
          c.cycles ≤ l3SubCycles k ∧
          c.blocks = l3SubBlocks k ∧
          c.calls = l3SubCalls k) := by
  intro k
  induction k with
  | zero =>
    intro p _ hp s hpc hsp h8 h9 hsk hro
    have hplt : p < 256 := by simpa using hp
    have hstCall := symRun_reloc l3cSymLfCall l3cIndepLfCall (l3cSub 12 4 l3cBlkLfCall rfl (by decide)) s hpc
      (by simp [Result.obligs, l3cSymLfCall.res, Oblig.all])
    set s1 := l3cSymLfCall.res.st.toState s (l3cSymLfCall.res.pc.eval s + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs1
    have hs1_pc : s1.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 16) := by
      rw [hs1, SymState.toState_pc]; simp only [l3cSymLfCall.res, E.eval]; decide
    have hregCall : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved (by decide) s _
    have hmemCall : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil l3cMemNilLfCall s _
    have hfj : fetch signImage s1 = some (.base (.JAL .x1 (-644#21))) := by
      rw [CodeAt.fetch_at codeAt_SG_l3_build_cache 16 0xd7dff0ef#32 rfl s1 hs1_pc]; rfl
    have hstJ := Steps.of_jal_ra hfj
    set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 (-644#21)) with hs1a
    have hwl := wotsLeafSign_spec_at L3C_SP_FRAME (Or.inr rfl) skSeed ⟨3, by decide⟩ p (by omega) 0#64 (by decide) false (fun _ => 0)
      (fun h => absurd h Bool.false_ne_true) s1a
      (by change s1.pc + _ = _; rw [hs1_pc]; decide)
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hregCall .x2 (by decide), hsp])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [l3cSymLfCall.res, RegFile.get, E.eval])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [l3cSymLfCall.res, RegFile.get, E.eval, h8])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [l3cSymLfCall.res, RegFile.get, E.eval])
      (by rw [hs1a, jal_getReg_ne _ _ _ (by decide), hs1, SymState.toState_getReg]; simp [l3cSymLfCall.res, RegFile.get, E.eval])
      ⟨(by rw [hs1a, jal_getMem, hmemCall]; exact hsk.1), (by rw [hs1a, jal_getMem, hmemCall]; exact hsk.2)⟩
      (hro.of_getMem_eq fun a _ => by rw [hs1a, jal_getMem, hmemCall])
      (fun h => absurd h Bool.false_ne_true)
    unfold l3SubtreeIdeal
    refine (SimRun.bind_flat (SimRun.steps_then (hstCall.trans hstJ) hwl) (m₂ := 14) (fun s2 res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_10, hs2_11, hs2_12, _, hregWL, hmemWL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
      have hs2_pc' : s2.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 17) := by
        rw [hs2_pc, hs1a, jal_getReg_x1, hs1_pc]; decide
      have hstRet := symRun_reloc l3cSymLfRet l3cIndepLfRet (l3cSub 17 5 l3cBlkLfRet rfl (by decide)) s2 hs2_pc'
        (by simp [Result.obligs, l3cSymLfRet.res, Oblig.all])
      set s3 := l3cSymLfRet.res.st.toState s2 (l3cSymLfRet.res.pc.eval s2 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 22) := by
        rw [hs3, SymState.toState_pc]; simp only [l3cSymLfRet.res, E.eval]; decide
      have hregRet : RegsPreserved [.x18, .x19, .x20, .x21, .x22] s2 s3 := SymState.regsPreserved (by decide) s2 _
      have hmemRet : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil l3cMemNilLfRet s2 _
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 p := by
        rw [hregWL .x8 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregCall .x8 (by decide), h8]; simp
      have hs2_9 : s2.getReg .x9 = 256#64 := by
        rw [hregWL .x9 (by decide), hs1a, jal_getReg_ne _ _ _ (by decide), hregCall .x9 (by decide), h9]
      obtain ⟨t, hstSt, ht_pc, hnode, hregSt, hmemSt⟩ := l3c_store_spec 0 p (by decide) (by simpa using hplt) res.1 s3 hs3_pc
        (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_10])
        (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_11])
        (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_12])
        (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval])
        (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_8])
      have hmemWL' : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat)] s s2 := fun a ha => by
        rw [hmemWL a (fun rng hrng => by
          unfold wotsLeafSignMemRangesAt at hrng
          rw [show (L3C_SP_FRAME - 0x70#64 : Word) = WL_L3C_SP_FRAME by decide] at hrng
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrng
          exact ha rng hrng), hs1a, jal_getMem, hmemCall a]
      refine (SimRun.of_steps_val (res.1, fun h idx => if h = 0 ∧ idx = p then res.1 else zeroNodeM)
        (Steps.of_eq (k' := 14) (c' := 14) (hstRet.trans hstSt) (by simp [l3cSymLfRet.res]) (by simp [l3cSymLfRet.res]))).conseq le_rfl ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨ht_pc,
        (hregSt .x2 (by decide)).trans ((hregRet .x2 (by decide)).trans hs2_sp),
        by rw [hregSt .x8 (by decide), hregRet .x8 (by decide), hs2_8]; simp,
        (hregSt .x9 (by decide)).trans ((hregRet .x9 (by decide)).trans hs2_9),
        by rw [hregSt .x18 (by decide), hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_10],
        by rw [hregSt .x19 (by decide), hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_11],
        by rw [hregSt .x20 (by decide), hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_12],
        by rw [hregSt .x21 (by decide), hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval],
        by rw [hregSt .x22 (by decide), hs3, SymState.toState_getReg]; simp [l3cSymLfRet.res, RegFile.get, E.eval, hs2_8],
        ?_, ?_, ?_,
        by rw [hc1_eq]; simp only [ExecCost.add, l3cSymLfCall.res, l3SubSteps] at hc1_st ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, l3cSymLfCall.res, l3SubCycles] at hc1_cyc ⊢; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_blk, l3SubBlocks]; omega,
        by rw [hc1_eq]; simp only [ExecCost.add, hc1_cal, l3SubCalls]; omega⟩
      · intro lvl hlvl idx h1 h2
        have hl0 : lvl = 0 := by omega
        have hi : idx = p := by simp [hl0] at h1 h2; omega
        subst hl0; subst hi; simpa using hnode
      · intro r hr
        rw [hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregRet r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hregWL r (fun hm => hr (reg_mem_of_subset rfl hm)),
          hs1a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
          hregCall r (fun hm => hr (reg_mem_of_subset rfl hm))]
      · refine ⟨fun a ha => ?_, fun lvl hlvl idx hidx hnot off hoff => ?_⟩
        · have hL3 := ha (0xc000, 0x10000) (by simp)
          rw [hmemSt a (fun rng hrng => by simp at hrng; subst hrng; simp only [Nat.pow_zero, Nat.div_one]; omega),
            hmemRet a, hmemWL' a (fun rng hrng => ha rng (by simp at hrng ⊢; rcases hrng with rfl | rfl | rfl <;> simp))]
        · have hslot_lt : 256 / 2 ^ lvl + idx < 512 := by have : 256 / 2 ^ lvl ≤ 256 := Nat.div_le_self 256 _; omega
          have hne_slot : 256 / 2 ^ lvl + idx ≠ 256 / 2 ^ 0 + p := fun heq => by
            obtain ⟨h1, h2⟩ := l3c_slot_inj hlvl hidx (by decide) (by simpa using hplt) heq
            exact hnot ⟨by omega, by simp [h1, h2], by simp [h1, h2]⟩
          have ha_toNat : (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)).toNat =
              0xc000 + 32 * (256 / 2 ^ lvl + idx) + off := by
            simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; rw [ha_toNat]; simp only [Nat.pow_zero, Nat.div_one] at hne_slot ⊢; omega),
            hmemRet _, hmemWL' _ (fun rng hrng => by
              rw [ha_toNat]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> (simp only [WL_L3C_SP_FRAME, L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))]
    )).conseq (by simp only [l3cSymLfCall.res, l3SubSteps]; omega) (fun _ _ _ h _ => h)
  | succ k ih =>
    intro p hk hp s hpc hsp h8 h9 hsk hro
    have hk7 : k < 7 := by omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have h2p_eq : p * 2 ^ (k + 1) = (2 * p) * 2 ^ k := by rw [hpow2]; ring
    have h2p2_eq : (p + 1) * 2 ^ (k + 1) = (2 * p + 1 + 1) * 2 ^ k := by rw [hpow2]; ring
    have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ 2 (by decide)
    have hpR : (2 * p + 1 + 1) * 2 ^ k ≤ 256 := by rw [← h2p2_eq]; exact hp
    have hpL : (2 * p + 1) * 2 ^ k ≤ 256 := by
      have : (2 * p + 1) * 2 ^ k + 2 ^ k = (2 * p + 1 + 1) * 2 ^ k := by ring
      omega
    have hp_lt : 2 * p + 1 < 256 := by
      have : (2 * p + 1 + 1) * 1 ≤ (2 * p + 1 + 1) * 2 ^ k := Nat.mul_le_mul_left _ h2k_ge1
      omega
    have hplt_div : p < 256 / 2 ^ (k + 1) := by
      have hdiv : 256 / 2 ^ (k + 1) * 2 ^ (k + 1) = 256 := by
        have hk6 : k ≤ 6 := by omega
        interval_cases k <;> decide
      have hle : (p + 1) * 2 ^ (k + 1) ≤ (256 / 2 ^ (k + 1)) * 2 ^ (k + 1) := by rw [hdiv]; exact hp
      have hpos : 0 < 2 ^ (k + 1) := by positivity
      exact Nat.lt_of_mul_lt_mul_right (by nlinarith : p * 2 ^ (k + 1) < (256 / 2 ^ (k + 1)) * 2 ^ (k + 1))
    have hL := ih (2 * p) (by omega) hpL s hpc hsp (by rw [← h2p_eq]; exact h8) h9 hsk hro
    unfold l3SubtreeIdeal
    refine (SimRun.bind_flat hL (m₂ := l3SubSteps k + 90) (fun s2 L c1 hP1 _ => by
      obtain ⟨hs2_pc, hs2_sp, hs2_8, hs2_9, hs2_18, hs2_19, hs2_20, hs2_21, hs2_22, hsubL, hregL, hmemL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩ := hP1
      -- `[31..32]` h == 7? false since k < 7
      have hstH7 := symRun_reloc l3cSymH7Chk l3cIndepH7Chk (l3cSub 31 2 l3cBlkH7Chk rfl (by decide)) s2 hs2_pc
        (by simp [Result.obligs, l3cSymH7Chk.res, Oblig.all])
      set s2a := l3cSymH7Chk.res.st.toState s2 (l3cSymH7Chk.res.pc.eval s2 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs2a
      have hne7 : (BitVec.ofNat 64 k == 7#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hs2a_pc : s2a.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 33) := by
        rw [hs2a, SymState.toState_pc]; simp only [l3cSymH7Chk.res, E.eval, CmpOp.eval, hs2_21, hne7, Bool.false_eq_true, ↓reduceIte]; decide
      have hregH7 : RegsPreserved [.x5] s2 s2a := SymState.regsPreserved (by decide) s2 _
      have hmemH7 : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil l3cMemNilH7Chk s2 _
      -- `[33..34]` parity check (2*p is even -> `[35]`)
      have hstPar := symRun_reloc l3cSymParChk l3cIndepParChk (l3cSub 33 2 l3cBlkParChk rfl (by decide)) s2a hs2a_pc
        (by simp [Result.obligs, l3cSymParChk.res, Oblig.all])
      set s2b := l3cSymParChk.res.st.toState s2a (l3cSymParChk.res.pc.eval s2a + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs2b
      have heven : (BitVec.ofNat 64 (2 * p) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; simp
      have hs2b_pc : s2b.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 35) := by
        rw [hs2b, SymState.toState_pc]; simp only [l3cSymParChk.res, E.eval, BinOp.eval, CmpOp.eval,
          hregH7 .x22 (by decide), hs2_22, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hregPar : RegsPreserved [.x5] s2a s2b := SymState.regsPreserved (by decide) s2a _
      have hmemPar : ∀ a, s2b.getMem a = s2a.getMem a := SymState.memEq_of_nil l3cMemNilParChk s2a _
      -- `[35..42]` push L.1 to ADDR_MSTACK[k], jump to `[67]`
      have hs2b_21 : s2b.getReg .x21 = BitVec.ofNat 64 k := by rw [hregPar .x21 (by decide), hregH7 .x21 (by decide), hs2_21]
      have hms0 := hs_mstack_addr_fold k (by omega) 0 (by decide)
      have hms8 := hs_mstack_addr_fold k (by omega) 8 (by decide)
      have hms16 := hs_mstack_addr_fold k (by omega) 16 (by decide)
      have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have hstPush := symRun_reloc l3cSymPush l3cIndepPush (l3cSub 35 8 l3cBlkPush rfl (by decide)) s2b hs2b_pc
        (by simp only [Result.obligs, l3cSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs2b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero]
            refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
      set s3 := l3cSymPush.res.st.toState s2b (l3cSymPush.res.pc.eval s2b + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 35)) - 0x1000#64)) with hs3
      have hs3_pc : s3.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 67) := by
        rw [hs3, SymState.toState_pc]; simp only [l3cSymPush.res, E.eval]; decide
      have hregPush : RegsPreserved [.x5, .x6] s2b s3 := SymState.regsPreserved (by decide) s2b _
      have hmemPush : MemEqOutside [(ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * k + 24)] s2b s3 := by
        rw [hs3]; apply SymState.memEqOutside s2b _
        intro kv hkv a ha
        have h0 := ha (ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * k + 24) (by simp)
        simp only [l3cSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;>
          (intro heq; simp only [Addr.eval, E.eval, BinOp.eval, hs2b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero] at heq
           have := congrArg BitVec.toNat heq; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at h0 this; omega)
      have hms_k : MStackSlot s3 k L.1 := by
        have hne0_8 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 8) := by
          intro h; have := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        have hne0_16 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        have hne8_16 : ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 8) ≠ ADDR_MSTACK + BitVec.ofNat 64 (32 * k + 16) := by
          intro h; have := congrArg BitVec.toNat h; simp only [ADDR_MSTACK, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hs3, SymState.toState_getMem]; simp only [l3cSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hs2b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero, Nat.add_zero, hne0_16, hne0_8, ↓reduceIte,
            hregPar .x18 (by decide), hregH7 .x18 (by decide), hs2_18]
        · rw [hs3, SymState.toState_getMem]; simp only [l3cSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hs2b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero, Nat.add_zero, hne8_16, ↓reduceIte,
            hregPar .x19 (by decide), hregH7 .x19 (by decide), hs2_19]
        · rw [hs3, SymState.toState_getMem]; simp only [l3cSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hs2b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero, Nat.add_zero, ↓reduceIte,
            hregPar .x20 (by decide), hregH7 .x20 (by decide), hs2_20]
      -- `[67..68]` leaf_next: s0 += 1 -> `(2 * p + 1) * 2 ^ k < 256`, branch to `[12]`
      have hstNext := symRun_reloc l3cSymLfNext l3cIndepLfNext (l3cSub 67 2 l3cBlkLfNext rfl (by decide)) s3 hs3_pc
        (by simp [Result.obligs, l3cSymLfNext.res, Oblig.all])
      set s4 := l3cSymLfNext.res.st.toState s3 (l3cSymLfNext.res.pc.eval s3 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hs4
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) := by
        rw [hregPush .x8 (by decide), hregPar .x8 (by decide), hregH7 .x8 (by decide), hs2_8]
      have hs3_9 : s3.getReg .x9 = 256#64 := by
        rw [hregPush .x9 (by decide), hregPar .x9 (by decide), hregH7 .x9 (by decide), hs2_9]
      have hadd_s0 : BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k - 1) + 1#64 = BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k) := by
        have hpos_m : 1 ≤ (2 * p + 1) * 2 ^ k := Nat.mul_le_mul (show 1 ≤ 2 * p + 1 by omega) h2k_ge1
        rw [bv_ofNat_add]; congr 1; omega
      have hult_s0 : (BitVec.ofNat 64 ((2 * p + 1) * 2 ^ k)).ult 256#64 = true := by
        have hlt256 : (2 * p + 1) * 2 ^ k < 256 := by
          have : (2 * p + 1) * 2 ^ k + 2 ^ k = (2 * p + 1 + 1) * 2 ^ k := by ring
          omega
        rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; exact decide_eq_true hlt256
      have hs4_pc : s4.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 12) := by
        rw [hs4, SymState.toState_pc]; simp only [l3cSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs3_8, hs3_9, hadd_s0, hult_s0, ↓reduceIte]; decide
      have hregNext : RegsPreserved [.x8] s3 s4 := SymState.regsPreserved (by decide) s3 _
      have hmemNext : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil l3cMemNilLfNext s3 _
      have hmem24 : MemEqOutside [(ADDR_MSTACK.toNat + 32 * k, ADDR_MSTACK.toNat + 32 * k + 24)] s2 s4 := fun a ha => by
        rw [hmemNext a, hmemPush a ha, hmemPar a, hmemH7 a]
      have hms_k4 : MStackSlot s4 k L.1 := ⟨(hmemNext _).trans hms_k.1, (hmemNext _).trans hms_k.2.1, (hmemNext _).trans hms_k.2.2⟩
      have hsk4 : SkSeedAt s4 skSeed :=
        (hsk.of_memEqOutside hmemL.1 (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))).of_memEqOutside
          hmem24 (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_MSTACK, BitVec.toNat_ofNat]; omega)
      have hro4 : RodataAt s4 :=
        (hro.of_memEqOutside hmemL.1 (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, L3C_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega))).of_memEqOutside
          hmem24 (fun rng hrng => by simp at hrng; subst hrng; simp only [ADDR_MSTACK, RODATA_LO, BitVec.toNat_ofNat]; omega)
      have hR := ih (2 * p + 1) (by omega) hpR s4 hs4_pc
        (by rw [hregNext .x2 (by decide), hregPush .x2 (by decide), hregPar .x2 (by decide), hregH7 .x2 (by decide), hs2_sp])
        (by rw [hs4, SymState.toState_getReg]; simp [l3cSymLfNext.res, RegFile.get, E.eval, BinOp.eval, hs3_8, hadd_s0])
        (by rw [hregNext .x9 (by decide), hs3_9]) hsk4 hro4
      have hst24 := ((hstH7.trans hstPar).trans hstPush).trans hstNext
      refine (SimRun.bind_flat (SimRun.steps_then hst24 hR) (m₂ := 70) (fun s5 R c2 hP2 _ => by
        obtain ⟨c2', ⟨hs5_pc, hs5_sp, hs5_8, hs5_9, hs5_18, hs5_19, hs5_20, hs5_21, hs5_22, hsubR, hregR, hmemR, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
        -- `[31..32]` h == 7? false
        have hstH7R := symRun_reloc l3cSymH7Chk l3cIndepH7Chk (l3cSub 31 2 l3cBlkH7Chk rfl (by decide)) s5 hs5_pc
          (by simp [Result.obligs, l3cSymH7Chk.res, Oblig.all])
        set s5a := l3cSymH7Chk.res.st.toState s5 (l3cSymH7Chk.res.pc.eval s5 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs5a
        have hs5a_pc : s5a.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 33) := by
          rw [hs5a, SymState.toState_pc]; simp only [l3cSymH7Chk.res, E.eval, CmpOp.eval, hs5_21, hne7, Bool.false_eq_true, ↓reduceIte]; decide
        have hregH7R : RegsPreserved [.x5] s5 s5a := SymState.regsPreserved (by decide) s5 _
        have hmemH7R : ∀ a, s5a.getMem a = s5.getMem a := SymState.memEq_of_nil l3cMemNilH7Chk s5 _
        -- `[33..34]` parity check (2*p+1 is odd -> `[43]`)
        have hstParR := symRun_reloc l3cSymParChk l3cIndepParChk (l3cSub 33 2 l3cBlkParChk rfl (by decide)) s5a hs5a_pc
          (by simp [Result.obligs, l3cSymParChk.res, Oblig.all])
        set s5b := l3cSymParChk.res.st.toState s5a (l3cSymParChk.res.pc.eval s5a + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hs5b
        have hodd : (BitVec.ofNat 64 (2 * p + 1) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; simp
        have hs5b_pc : s5b.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 43) := by
          rw [hs5b, SymState.toState_pc]; simp only [l3cSymParChk.res, E.eval, BinOp.eval, CmpOp.eval,
            hregH7R .x22 (by decide), hs5_22, hodd]; decide
        have hregParR : RegsPreserved [.x5] s5a s5b := SymState.regsPreserved (by decide) s5a _
        have hmemParR : ∀ a, s5b.getMem a = s5a.getMem a := SymState.memEq_of_nil l3cMemNilParChk s5a _
        have hs5b_21 : s5b.getReg .x21 = BitVec.ofNat 64 k := by rw [hregParR .x21 (by decide), hregH7R .x21 (by decide), hs5_21]
        have hs5b_22 : s5b.getReg .x22 = BitVec.ofNat 64 (2 * p + 1) := by rw [hregParR .x22 (by decide), hregH7R .x22 (by decide), hs5_22]
        have hms_k5 : MStackSlot s5b k L.1 := by
          have hm := mstack_of_memEqOutside hms_k4 hmemR.1 (by omega) (fun rng hrng => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
              (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))
          exact ⟨(hmemParR _).trans ((hmemH7R _).trans hm.1),
                 (hmemParR _).trans ((hmemH7R _).trans hm.2.1),
                 (hmemParR _).trans ((hmemH7R _).trans hm.2.2)⟩
        -- `[43..60]` merge pre
        have hstMP := symRun_reloc l3cSymMergePre l3cIndepMergePre (l3cSub 43 18 l3cBlkMergePre rfl (by decide)) s5b hs5b_pc
          (by simp only [Result.obligs, l3cSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hs5b_21, hsh5, hms0, hms8, hms16, BitVec.add_zero]
              refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (simp only [ADDR_MSTACK, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))
        set s6 := l3cSymMergePre.res.st.toState s5b (l3cSymMergePre.res.pc.eval s5b + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hs6
        have hs6_pc : s6.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 61) := by
          rw [hs6, SymState.toState_pc]; simp only [l3cSymMergePre.res, E.eval]; decide
        have hregMP : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22] s5b s6 :=
          SymState.regsPreserved (by decide) s5b _
        have hmemMP : ∀ a, s6.getMem a = s5b.getMem a := SymState.memEq_of_nil l3cMemNilMergePre s5b _
        have hshr1 : BitVec.ofNat 64 (2 * p + 1) >>> 1 = BitVec.ofNat 64 p := by
          apply BitVec.eq_of_toNat_eq; rw [bv_shr_ofNat_toNat _ 1 (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
        have hs6_21 : s6.getReg .x21 = BitVec.ofNat 64 (k + 1) := by
          rw [hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs5b_21, bv_ofNat_add]
        have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 p := by
          rw [hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs5b_22,
            show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1]
        -- `[61]` JAL hash_merge_m (`0xbb9fe0ef`, `-5192#21`)
        have hfjM : fetch signImage s6 = some (.base (.JAL .x1 (-5192#21))) := by
          rw [CodeAt.fetch_at codeAt_SG_l3_build_cache 61 0xbb9fe0ef#32 rfl s6 hs6_pc]; rfl
        have hstJM := Steps.of_jal_ra hfjM
        set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 (-5192#21)) with hs6a
        have hw0_l3 : ((0x320#64 ||| (BitVec.ofNat 64 (k + 1) <<< 12)) ||| (BitVec.ofNat 64 p <<< 16)) =
            w0XmssNode 3 (k + 1) p := by
          have h1 : (BitVec.ofNat 64 3 <<< 8) ||| 32#64 = 0x320#64 := by decide
          rw [← h1]; exact w0XmssNode_rv64 3 (k + 1) p (by decide) (by omega) (by omega)
        have hhm := hashMergeM_spec codeAt_SG_hash_merge_m s6a (by change s6.pc + _ = _; rw [hs6_pc]; decide)
          (w0XmssNode 3 (k + 1) p) 0#64 L.1 R.1
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
              simp only [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs5b_21, hs5b_22, bv_ofNat_add,
                show (1#64 : Word).toNat % 64 = 1 from rfl, hshr1,
                show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl]
              exact hw0_l3)
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval])
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
              simp only [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5b_21, hsh5, hms0, BitVec.add_zero, Nat.add_zero]; exact hms_k5.1)
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
              simp only [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5b_21, hsh5, hms8, BitVec.add_zero]; exact hms_k5.2.1)
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]
              simp only [l3cSymMergePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hs5b_21, hsh5, hms16, BitVec.add_zero]; exact hms_k5.2.2)
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval, hregParR .x18 (by decide), hregH7R .x18 (by decide), hs5_18])
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval, hregParR .x19 (by decide), hregH7R .x19 (by decide), hs5_19])
          (by rw [hs6a, jal_getReg_ne _ _ _ (by decide), hs6, SymState.toState_getReg]; simp [l3cSymMergePre.res, RegFile.get, E.eval, hregParR .x20 (by decide), hregH7R .x20 (by decide), hs5_20])
        have hst56 := ((hstH7R.trans hstParR).trans hstMP).trans hstJM
        refine (SimRun.bind_flat (SimRun.steps_then hst56 hhm) (m₂ := 24) (fun s7 ans c3 hP3 _ => by
          obtain ⟨c3', ⟨hs7_pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, rfl⟩, _, hc3_eq⟩ := hP3
          have hs7_pc' : s7.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 62) := by
            rw [hs7_pc, hs6a, jal_getReg_x1, hs6_pc]; decide
          -- `[62]` JAL hout_nodem (`0xb4dfe0ef`, `-5300#21`)
          have hfjH : fetch signImage s7 = some (.base (.JAL .x1 (-5300#21))) := by
            rw [CodeAt.fetch_at codeAt_SG_l3_build_cache 62 0xb4dfe0ef#32 rfl s7 hs7_pc']; rfl
          have hstJH := Steps.of_jal_ra hfjH
          set s7a := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 (-5300#21)) with hs7a
          obtain ⟨s8, hstH, hs8_pc, hs8_10, hs8_11, hs8_12, hregH, hmemH⟩ :=
            houtNodeM_spec codeAt_SG_hout_nodem s7a (by change s7.pc + _ = _; rw [hs7_pc']; decide) ans
              (by rw [hs7a, jal_getMem]; exact hm0) (by rw [hs7a, jal_getMem]; exact hm8)
              (by rw [hs7a, jal_getMem]; exact hm16) (by rw [hs7a, jal_getMem]; exact hm24)
          have hs8_pc' : s8.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 63) := by
            rw [hs8_pc, hs7a, jal_getReg_x1, hs7_pc']; decide
          -- `[63..66]` merge post -> `[22]`
          have hstPost := symRun_reloc l3cSymMergePost l3cIndepMergePost (l3cSub 63 4 l3cBlkMergePost rfl (by decide)) s8 hs8_pc'
            (by simp [Result.obligs, l3cSymMergePost.res, Oblig.all])
          set s9 := l3cSymMergePost.res.st.toState s8 (l3cSymMergePost.res.pc.eval s8 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 63)) - 0x1000#64)) with hs9
          have hs9_pc : s9.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 22) := by
            rw [hs9, SymState.toState_pc]; simp only [l3cSymMergePost.res, E.eval]; decide
          have hregPost : RegsPreserved [.x18, .x19, .x20] s8 s9 := SymState.regsPreserved (by decide) s8 _
          have hmemPost : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil l3cMemNilMergePost s8 _
          have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (k + 1) := by
            rw [hregPost .x21 (by decide), hregH .x21 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide),
              hregHM .x21 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_21]
          have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 p := by
            rw [hregPost .x22 (by decide), hregH .x22 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide),
              hregHM .x22 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hs6_22]
          -- `[22..30]` store `(k+1, p)` to ADDR_L3_TREE -> `[31]`
          obtain ⟨t, hstSt, ht_pc, hnode, hregSt, hmemSt⟩ := l3c_store_spec (k + 1) p hk hplt_div (loNodeM ans) s9 hs9_pc
            (by rw [hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_10])
            (by rw [hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_11])
            (by rw [hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_12])
            hs9_21 hs9_22
          have hreg5t : RegsPreserved l3SubClob s5 t := fun r hr => by
            rw [hregSt r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregPost r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregH r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hs7a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
              hregHM r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hs6a, jal_getReg_ne _ _ _ (fun h => hr (by subst h; decide)),
              hregMP r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregParR r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregH7R r (fun hm => hr (reg_mem_of_subset rfl hm))]
          have hreg0t : RegsPreserved l3SubClob s t := fun r hr => by
            rw [hreg5t r hr, hregR r hr,
              hregNext r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregPush r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregPar r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregH7 r (fun hm => hr (reg_mem_of_subset rfl hm)),
              hregL r hr]
          have hmem59 : MemEqOutside hashBufRange s5 s9 := fun a ha => by
            rw [hmemPost a, hmemH a, hs7a, jal_getMem, hmemHM a ha, hs6a, jal_getMem, hmemMP a, hmemParR a, hmemH7R a]
          have hslot_cur_lt : 256 / 2 ^ (k + 1) + p < 512 := by
            have : 256 / 2 ^ (k + 1) ≤ 256 := Nat.div_le_self 256 _; omega
          have hmem_l3_5t : ∀ lvl : Nat, lvl ≤ 7 → ∀ idx : Nat, idx < 256 / 2 ^ lvl →
              ¬ (lvl = k + 1 ∧ idx = p) → ∀ off : Nat, off < 24 →
              t.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) =
              s5.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) := fun lvl hlvl idx hidx hne off hoff => by
            have hslot_lt : 256 / 2 ^ lvl + idx < 512 := by have : 256 / 2 ^ lvl ≤ 256 := Nat.div_le_self 256 _; omega
            have hne_s : 256 / 2 ^ lvl + idx ≠ 256 / 2 ^ (k + 1) + p := fun heq => hne (l3c_slot_inj hlvl hidx hk hplt_div heq)
            have ha_toNat : (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)).toNat =
                0xc000 + 32 * (256 / 2 ^ lvl + idx) + off := by
              simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hmemSt _ (fun rng hrng => by simp at hrng; subst hrng; rw [ha_toNat]; omega),
              hmem59 _ (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; rw [ha_toNat]; omega)]
          have hsub_all : L3SubHolds t (k + 1) p (fun h idx =>
              if h = k + 1 ∧ idx = p then loNodeM ans
              else if idx < (2 * p + 1) * 2 ^ (k - h) then L.2 h idx else R.2 h idx) := by
            intro lvl hlvl idx h1 h2
            by_cases htop : lvl = k + 1
            · subst htop
              have hi : idx = p := by simp at h1 h2; omega
              subst hi; simpa using hnode
            · have hle : lvl ≤ k := by omega
              have hpow : 2 ^ (k + 1 - lvl) = 2 * 2 ^ (k - lvl) := by
                rw [show k + 1 - lvl = (k - lvl) + 1 by omega, pow_succ]; ring
              have hlo : p * 2 ^ (k + 1 - lvl) = (2 * p) * 2 ^ (k - lvl) := by rw [hpow]; ring
              have hhi : (p + 1) * 2 ^ (k + 1 - lvl) = (2 * p + 1 + 1) * 2 ^ (k - lvl) := by rw [hpow]; ring
              rw [hlo] at h1; rw [hhi] at h2
              have hidx_lt : idx < 256 / 2 ^ lvl := by
                have hdiv : 256 / 2 ^ lvl * 2 ^ lvl = 256 := l3c_div_pow2_mul lvl (by omega)
                have hmul : idx * 2 ^ lvl < (2 * p + 1 + 1) * 2 ^ (k - lvl) * 2 ^ lvl :=
                  Nat.mul_lt_mul_of_pos_right h2 (by positivity)
                have hpk : 2 ^ (k - lvl) * 2 ^ lvl = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
                rw [Nat.mul_assoc, hpk] at hmul
                have hlt256 : idx * 2 ^ lvl < 256 := lt_of_lt_of_le hmul hpR
                rw [← hdiv] at hlt256
                exact Nat.lt_of_mul_lt_mul_right hlt256
              simp only [htop, false_and, ↓reduceIte]
              have heq5t := hmem_l3_5t lvl (by omega) idx hidx_lt (fun h => htop h.1)
              by_cases hmid : idx < (2 * p + 1) * 2 ^ (k - lvl)
              · rw [if_pos hmid]
                have hLnd := hsubL lvl hle idx h1 hmid
                have hnotR : ¬ (lvl ≤ k ∧ (2 * p + 1) * 2 ^ (k - lvl) ≤ idx ∧ idx < (2 * p + 1 + 1) * 2 ^ (k - lvl)) := by omega
                have h24_l3 : ∀ off : Nat, off < 24 →
                    s4.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) =
                    s2.getMem (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)) := fun off hoff =>
                  hmem24 _ (fun rng hrng => by
                    simp at hrng; subst hrng
                    have hslot_lt : 256 / 2 ^ lvl + idx < 512 := by have : 256 / 2 ^ lvl ≤ 256 := Nat.div_le_self 256 _; omega
                    have ha_toNat : (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)).toNat =
                        0xc000 + 32 * (256 / 2 ^ lvl + idx) + off := by
                      simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    rw [ha_toNat]; right; simp only [ADDR_MSTACK, BitVec.toNat_ofNat]; omega)
                exact ⟨(heq5t 0 (by decide)).trans ((hmemR.2 lvl (by omega) idx hidx_lt hnotR 0 (by decide)).trans ((h24_l3 0 (by decide)).trans hLnd.1)),
                       (heq5t 8 (by decide)).trans ((hmemR.2 lvl (by omega) idx hidx_lt hnotR 8 (by decide)).trans ((h24_l3 8 (by decide)).trans hLnd.2.1)),
                       (heq5t 16 (by decide)).trans ((hmemR.2 lvl (by omega) idx hidx_lt hnotR 16 (by decide)).trans ((h24_l3 16 (by decide)).trans hLnd.2.2))⟩
              · rw [if_neg hmid]
                have hRnd := hsubR lvl hle idx (by omega) h2
                exact ⟨(heq5t 0 (by decide)).trans hRnd.1, (heq5t 8 (by decide)).trans hRnd.2.1, (heq5t 16 (by decide)).trans hRnd.2.2⟩
          have hmemOut : L3SubMemOut (k + 1) p s t := by
            refine ⟨fun a ha => ?_, fun lvl hlvl idx hidx hnot off hoff => ?_⟩
            · have hH := ha (0x1000, 0x1060) (by simp)
              have hW := ha (0x1600, 0x1780) (by simp)
              have hM := ha (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * (k + 1)) (by simp)
              have hL3 := ha (0xc000, 0x10000) (by simp)
              have hS := ha (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat) (by simp)
              have hsub_rng : ∀ rng ∈ [(0x1000, 0x1060), (0x1600, 0x1780), (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * k),
                  (0xc000, 0x10000), (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
                intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                rcases hrng with rfl | rfl | rfl | rfl | rfl
                · exact hH
                · exact hW
                · omega
                · exact hL3
                · exact hS
              rw [hmemSt a (fun rng hrng => by simp at hrng; subst hrng; omega),
                hmem59 a (fun rng hrng => by simp [hashBufRange] at hrng; subst hrng; exact hH),
                hmemR.1 a hsub_rng,
                hmem24 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; omega),
                hmemL.1 a hsub_rng]
            · have hne_cur : ¬ (lvl = k + 1 ∧ idx = p) := fun ⟨h1, h2⟩ => hnot ⟨by omega, by simp [h1, h2], by simp [h1, h2]⟩
              have hnotL : ¬ (lvl ≤ k ∧ (2 * p) * 2 ^ (k - lvl) ≤ idx ∧ idx < (2 * p + 1) * 2 ^ (k - lvl)) := by
                intro ⟨hl, h1, h2⟩; apply hnot
                have hpow : 2 ^ (k + 1 - lvl) = 2 * 2 ^ (k - lvl) := by
                  rw [show k + 1 - lvl = (k - lvl) + 1 by omega, pow_succ]; ring
                have hle_m : (2 * p + 1) * 2 ^ (k - lvl) ≤ (2 * p + 1 + 1) * 2 ^ (k - lvl) := Nat.mul_le_mul_right _ (by omega)
                refine ⟨by omega, ?_, ?_⟩
                · rw [hpow]; have : p * (2 * 2 ^ (k - lvl)) = (2 * p) * 2 ^ (k - lvl) := by ring
                  omega
                · rw [hpow]; have : (p + 1) * (2 * 2 ^ (k - lvl)) = (2 * p + 1 + 1) * 2 ^ (k - lvl) := by ring
                  omega
              have hnotR : ¬ (lvl ≤ k ∧ (2 * p + 1) * 2 ^ (k - lvl) ≤ idx ∧ idx < (2 * p + 1 + 1) * 2 ^ (k - lvl)) := by
                intro ⟨hl, h1, h2⟩; apply hnot
                have hpow : 2 ^ (k + 1 - lvl) = 2 * 2 ^ (k - lvl) := by
                  rw [show k + 1 - lvl = (k - lvl) + 1 by omega, pow_succ]; ring
                have hle_m : (2 * p) * 2 ^ (k - lvl) ≤ (2 * p + 1) * 2 ^ (k - lvl) := Nat.mul_le_mul_right _ (by omega)
                refine ⟨by omega, ?_, ?_⟩
                · rw [hpow]; have : p * (2 * 2 ^ (k - lvl)) = (2 * p) * 2 ^ (k - lvl) := by ring
                  omega
                · rw [hpow]; have : (p + 1) * (2 * 2 ^ (k - lvl)) = (2 * p + 1 + 1) * 2 ^ (k - lvl) := by ring
                  omega
              have hslot_lt : 256 / 2 ^ lvl + idx < 512 := by have : 256 / 2 ^ lvl ≤ 256 := Nat.div_le_self 256 _; omega
              have ha_toNat : (ADDR_L3_TREE + BitVec.ofNat 64 (32 * (256 / 2 ^ lvl + idx) + off)).toNat =
                  0xc000 + 32 * (256 / 2 ^ lvl + idx) + off := by
                simp only [ADDR_L3_TREE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              rw [hmem_l3_5t lvl hlvl idx hidx hne_cur off hoff,
                hmemR.2 lvl hlvl idx hidx hnotR off hoff,
                hmem24 _ (fun rng hrng => by simp at hrng; subst hrng; rw [ha_toNat]; right; simp only [ADDR_MSTACK, BitVec.toNat_ofNat]; omega),
                hmemL.2 lvl hlvl idx hidx hnotL off hoff]
          refine (SimRun.of_steps_val (loNodeM ans, fun h idx =>
              if h = k + 1 ∧ idx = p then loNodeM ans
              else if idx < (2 * p + 1) * 2 ^ (k - h) then L.2 h idx else R.2 h idx)
            (Steps.of_eq (k' := 24) (c' := 27) (((hstJH.trans hstH).trans hstPost).trans hstSt) (by simp [l3cSymMergePost.res]) (by simp [l3cSymMergePost.res]))).conseq le_rfl ?_
          rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
          refine ⟨ht_pc, (hreg5t .x2 (by decide)).trans hs5_sp,
            by rw [hregSt .x8 (by decide), hregPost .x8 (by decide), hregH .x8 (by decide), hs7a, jal_getReg_ne _ _ _ (by decide), hregHM .x8 (by decide), hs6a, jal_getReg_ne _ _ _ (by decide), hregMP .x8 (by decide), hregParR .x8 (by decide), hregH7R .x8 (by decide), hs5_8, h2p2_eq],
            (hreg5t .x9 (by decide)).trans hs5_9,
            by rw [hregSt .x18 (by decide), hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_10],
            by rw [hregSt .x19 (by decide), hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_11],
            by rw [hregSt .x20 (by decide), hs9, SymState.toState_getReg]; simp [l3cSymMergePost.res, RegFile.get, E.eval, hs8_12],
            (hregSt .x21 (by decide)).trans hs9_21,
            (hregSt .x22 (by decide)).trans hs9_22,
            hsub_all, hreg0t, hmemOut,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, l3cSymH7Chk.res, l3cSymParChk.res, l3cSymPush.res, l3cSymLfNext.res, l3cSymMergePre.res, l3SubSteps, hpow2] at hc1_st hc2_st ⊢
               have h1 : 2 * 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) = 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) + 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) := by ring
               have h2 : (2 * 2 ^ k - 1) * 90 = (2 ^ k - 1) * 90 + (2 ^ k - 1) * 90 + 90 := by
                 have : 2 * 2 ^ k - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by omega
                 rw [this]; ring
               omega,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, l3cSymH7Chk.res, l3cSymParChk.res, l3cSymPush.res, l3cSymLfNext.res, l3cSymMergePre.res, l3SubCycles, hpow2, ORACLE_QUERY_RISCV_CYCLES] at hc1_cyc hc2_cyc ⊢
               have h1 : 2 * 2 ^ k * (wotsLeafCycles ⟨3, by decide⟩ + 40) = 2 ^ k * (wotsLeafCycles ⟨3, by decide⟩ + 40) + 2 ^ k * (wotsLeafCycles ⟨3, by decide⟩ + 40) := by ring
               have h2 : (2 * 2 ^ k - 1) * (100 + 130) = (2 ^ k - 1) * (100 + 130) + (2 ^ k - 1) * (100 + 130) + (100 + 130) := by
                 have : 2 * 2 ^ k - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by omega
                 rw [this]; ring
               omega,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, l3SubBlocks, hpow2]
               have h1 : 2 * 2 ^ k * wotsLeafBlocks ⟨3, by decide⟩ = 2 ^ k * wotsLeafBlocks ⟨3, by decide⟩ + 2 ^ k * wotsLeafBlocks ⟨3, by decide⟩ := by ring
               omega,
            by rw [hc2_eq, hc3_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, l3SubCalls, hpow2]
               have h1 : 2 * 2 ^ k * wotsLeafCalls ⟨3, by decide⟩ = 2 ^ k * wotsLeafCalls ⟨3, by decide⟩ + 2 ^ k * wotsLeafCalls ⟨3, by decide⟩ := by ring
               omega⟩)).conseq
          (by simp only [l3cSymH7Chk.res, l3cSymParChk.res, l3cSymMergePre.res]; omega) (fun _ _ _ h _ => h))).conseq
        (by simp only [l3cSymH7Chk.res, l3cSymParChk.res, l3cSymPush.res, l3cSymLfNext.res]; omega) (fun _ _ _ h _ => h))).conseq
      (by simp only [l3SubSteps, hpow2]
          have h1 : 2 * 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) = 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) + 2 ^ k * (wotsLeafSteps ⟨3, by decide⟩ + 40) := by ring
          have h2 : (2 * 2 ^ k - 1) * 90 = (2 ^ k - 1) * 90 + (2 ^ k - 1) * 90 + 90 := by
            have : 2 * 2 ^ k - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by omega
            rw [this]; ring
          omega) (fun _ _ _ h _ => h)

def l3BuildCacheClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def l3BuildCacheMemRanges : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10e0, 0x10f0), (0x1600, 0x1780), (0x1b00, 0x1d00),
   (0xc000, 0x10000), (WL_L3C_SP_FRAME.toNat, DATA_BASE.toNat)]

abbrev L3_CACHE_STEPS : Nat := 12000000
abbrev L3_CACHE_CYCLES : Nat := 100000000
abbrev L3_CACHE_BLOCKS : Nat := 339710
abbrev L3_CACHE_CALLS : Nat := 338430

/-- Full specification of `l3_build_cache` (`SG_CODE_l3_build_cache`, `0x24f8#64`, 91 insns):
builds `tree[2..511]` into `ADDR_L3_TREE = 0xC000..0x10000` (`339,710` blocks, `338,430` calls)
and stores `topR.lo % 122238` at `ADDR_HMSG_TGT0` (`0x10E0`) and `topL.lo % 122238` at `ADDR_HMSG_TGT1` (`0x10E8`). -/
theorem l3BuildCache_spec (skSeed : Node) (s : MachineState)
    (hpc : s.pc = SG_L3C_BASE) (hsp : s.getReg .x2 = DATA_BASE)
    (hsk : SkSeedAt s skSeed) (hro : RodataAt s) :
    SimRun signImage s (l3BuildCacheIdeal skSeed) L3_CACHE_STEPS
      (fun t tbl c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x2 = DATA_BASE ∧
        L3CacheInMem t tbl ∧
        t.getMem ADDR_HMSG_TGT0 = BitVec.ofNat 64 ((tbl 7 1).1.toNat % HMSG_T_MSG) ∧
        t.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((tbl 7 0).1.toNat % HMSG_T_MSG) ∧
        RegsPreserved l3BuildCacheClob s t ∧
        MemEqOutside l3BuildCacheMemRanges s t ∧
        c.steps ≤ L3_CACHE_STEPS ∧
        c.cycles ≤ L3_CACHE_CYCLES ∧
        c.blocks = L3_CACHE_BLOCKS ∧
        c.calls = L3_CACHE_CALLS) := by
  -- 1. `[0..11]` Prologue (`sp := L3C_SP_FRAME`, save `ra, s0..s7`, `s0 = 0, s1 = 256`)
  have hstP := symRun_reloc l3cSymProl l3cIndepProl (l3cSub 0 12 l3cBlkProl rfl (by decide)) s hpc
    (by simp only [Result.obligs, l3cSymProl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, BitVec.add_zero]; decide)
  set s1 := l3cSymProl.res.st.toState s (l3cSymProl.res.pc.eval s + (SG_L3C_BASE - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 12) := by
    rw [hs1, SymState.toState_pc]; simp only [l3cSymProl.res, E.eval]; decide
  have hregP : RegsPreserved [.x2, .x8, .x9] s s1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(L3C_SP_FRAME.toNat, DATA_BASE.toNat)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha (L3C_SP_FRAME.toNat, DATA_BASE.toNat) (by simp)
    simp only [l3cSymProl.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval, E.eval, hsp, DATA_BASE] at heq; subst heq; revert h0; decide)
  have hs1_sp : s1.getReg .x2 = L3C_SP_FRAME := by
    rw [hs1, SymState.toState_getReg]; simp [l3cSymProl.res, RegFile.get, E.eval, BinOp.eval, hsp, DATA_BASE, L3C_SP_FRAME]
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (0 * 2 ^ 7) := by
    rw [hs1, SymState.toState_getReg]; simp [l3cSymProl.res, RegFile.get, E.eval]
  have hs1_9 : s1.getReg .x9 = 256#64 := by
    rw [hs1, SymState.toState_getReg]; simp [l3cSymProl.res, RegFile.get, E.eval]
  have hs1_saved : ∀ off : Nat, ∀ reg : Reg,
      ((off = 0 ∧ reg = .x1) ∨ (off = 8 ∧ reg = .x8) ∨ (off = 16 ∧ reg = .x9) ∨
       (off = 24 ∧ reg = .x18) ∨ (off = 32 ∧ reg = .x19) ∨ (off = 40 ∧ reg = .x20) ∨
       (off = 48 ∧ reg = .x21) ∨ (off = 56 ∧ reg = .x22) ∨ (off = 64 ∧ reg = .x23)) →
      s1.getMem (L3C_SP_FRAME + BitVec.ofNat 64 off) = s.getReg reg := by
    intro off reg hcase
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (rw [hs1, SymState.toState_getMem]; simp [l3cSymProl.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp, DATA_BASE, L3C_SP_FRAME])
  have hsk1 : SkSeedAt s1 skSeed := hsk.of_memEqOutside hmemP (fun rng hrng => by simp at hrng; subst hrng; decide)
  have hro1 : RodataAt s1 := hro.of_memEqOutside hmemP (fun rng hrng => by simp at hrng; subst hrng; decide)
  -- 2. Left half `(7, 0)` + transition + Right half `(7, 1)` + targets + epilogue
  have hL := l3c_subtree_spec skSeed 7 0 (by decide) (by decide) s1 hs1_pc hs1_sp hs1_8 hs1_9 hsk1 hro1
  unfold l3BuildCacheIdeal
  refine (SimRun.bind_flat (SimRun.steps_then hstP hL) (m₂ := l3SubSteps 7 + 40) (fun s2 L c1 hP1 _ => by
    obtain ⟨c1', ⟨hs2_pc, hs2_sp, hs2_8, hs2_9, _, _, _, hs2_21, _, hsubL, hregL, hmemL, hc1_st, hc1_cyc, hc1_blk, hc1_cal⟩, _, hc1_eq⟩ := hP1
    -- `[31..32]` h == 7 (true -> `[67]`) + `[67..68]` s0 := 128 < 256 -> `[12]`
    have hstH7L := symRun_reloc l3cSymH7Chk l3cIndepH7Chk (l3cSub 31 2 l3cBlkH7Chk rfl (by decide)) s2 hs2_pc
      (by simp [Result.obligs, l3cSymH7Chk.res, Oblig.all])
    set s2a := l3cSymH7Chk.res.st.toState s2 (l3cSymH7Chk.res.pc.eval s2 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs2a
    have hs2a_pc : s2a.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 67) := by
      rw [hs2a, SymState.toState_pc]; simp only [l3cSymH7Chk.res, E.eval, CmpOp.eval, hs2_21]; decide
    have hregH7L : RegsPreserved [.x5] s2 s2a := SymState.regsPreserved (by decide) s2 _
    have hmemH7L : ∀ a, s2a.getMem a = s2.getMem a := SymState.memEq_of_nil l3cMemNilH7Chk s2 _
    have hstNL := symRun_reloc l3cSymLfNext l3cIndepLfNext (l3cSub 67 2 l3cBlkLfNext rfl (by decide)) s2a hs2a_pc
      (by simp [Result.obligs, l3cSymLfNext.res, Oblig.all])
    set s3 := l3cSymLfNext.res.st.toState s2a (l3cSymLfNext.res.pc.eval s2a + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hs3
    have hs3_pc : s3.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 12) := by
      rw [hs3, SymState.toState_pc]; simp only [l3cSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval,
        hregH7L .x8 (by decide), hregH7L .x9 (by decide), hs2_8, hs2_9]; decide
    have hregNL : RegsPreserved [.x8] s2a s3 := SymState.regsPreserved (by decide) s2a _
    have hmemNL : ∀ a, s3.getMem a = s2a.getMem a := SymState.memEq_of_nil l3cMemNilLfNext s2a _
    have hsk3 : SkSeedAt s3 skSeed :=
      ⟨(hmemNL _).trans ((hmemH7L _).trans (hsk1.of_memEqOutside hmemL.1 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))).1),
       (hmemNL _).trans ((hmemH7L _).trans (hsk1.of_memEqOutside hmemL.1 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))).2)⟩
    have hro3 : RodataAt s3 :=
      (hro1.of_memEqOutside hmemL.1 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl | rfl | rfl <;> (simp only [ADDR_MSTACK, WL_L3C_SP_FRAME, L3C_SP_FRAME, RODATA_LO, BitVec.toNat_ofNat]; omega))).of_getMem_eq
        (fun a _ => (hmemNL a).trans (hmemH7L a))
    have hR := l3c_subtree_spec skSeed 7 1 (by decide) (by decide) s3 hs3_pc
      (by rw [hregNL .x2 (by decide), hregH7L .x2 (by decide), hs2_sp])
      (by rw [hs3, SymState.toState_getReg]; simp [l3cSymLfNext.res, RegFile.get, E.eval, BinOp.eval, hregH7L .x8 (by decide), hs2_8])
      (by rw [hregNL .x9 (by decide), hregH7L .x9 (by decide), hs2_9]) hsk3 hro3
    refine (SimRun.bind_flat (SimRun.steps_then (hstH7L.trans hstNL) hR) (m₂ := 30) (fun s4 R c2 hP2 _ => by
      obtain ⟨c2', ⟨hs4_pc, hs4_sp, hs4_8, hs4_9, _, _, _, hs4_21, _, hsubR, hregR, hmemR, hc2_st, hc2_cyc, hc2_blk, hc2_cal⟩, _, hc2_eq⟩ := hP2
      -- `[31..32]` h == 7 (true -> `[67]`) + `[67..68]` s0 := 256 (fallthrough -> `[69]`)
      have hstH7R := symRun_reloc l3cSymH7Chk l3cIndepH7Chk (l3cSub 31 2 l3cBlkH7Chk rfl (by decide)) s4 hs4_pc
        (by simp [Result.obligs, l3cSymH7Chk.res, Oblig.all])
      set s4a := l3cSymH7Chk.res.st.toState s4 (l3cSymH7Chk.res.pc.eval s4 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hs4a
      have hs4a_pc : s4a.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 67) := by
        rw [hs4a, SymState.toState_pc]; simp only [l3cSymH7Chk.res, E.eval, CmpOp.eval, hs4_21]; decide
      have hregH7R : RegsPreserved [.x5] s4 s4a := SymState.regsPreserved (by decide) s4 _
      have hmemH7R : ∀ a, s4a.getMem a = s4.getMem a := SymState.memEq_of_nil l3cMemNilH7Chk s4 _
      have hstNR := symRun_reloc l3cSymLfNext l3cIndepLfNext (l3cSub 67 2 l3cBlkLfNext rfl (by decide)) s4a hs4a_pc
        (by simp [Result.obligs, l3cSymLfNext.res, Oblig.all])
      set s5 := l3cSymLfNext.res.st.toState s4a (l3cSymLfNext.res.pc.eval s4a + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hs5
      have hs5_pc : s5.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 69) := by
        rw [hs5, SymState.toState_pc]; simp only [l3cSymLfNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hregH7R .x8 (by decide), hregH7R .x9 (by decide), hs4_8, hs4_9]; decide
      have hregNR : RegsPreserved [.x8] s4a s5 := SymState.regsPreserved (by decide) s4a _
      have hmemNR : ∀ a, s5.getMem a = s4a.getMem a := SymState.memEq_of_nil l3cMemNilLfNext s4a _
      -- Full `L3CacheInMem` holds at `s5`!
      set tbl : Nat → Nat → NodeM := fun h idx => if idx < 2 ^ (7 - h) then L.2 h idx else R.2 h idx with htbl
      have hcache5 : L3CacheInMem s5 tbl := by
        intro lvl hlvl idx hidx
        have hdiv : 256 / 2 ^ lvl = 2 * 2 ^ (7 - lvl) := by interval_cases lvl <;> decide
        rw [hdiv] at hidx
        simp only [htbl]
        by_cases hmid : idx < 2 ^ (7 - lvl)
        · rw [if_pos hmid]
          have hLnd := hsubL lvl hlvl idx (by simp) (by simpa using hmid)
          have hnotR : ¬ (lvl ≤ 7 ∧ 1 * 2 ^ (7 - lvl) ≤ idx ∧ idx < (1 + 1) * 2 ^ (7 - lvl)) := by omega
          have hidx' : idx < 256 / 2 ^ lvl := by rw [hdiv]; exact hidx
          exact ⟨(hmemNR _).trans ((hmemH7R _).trans ((hmemR.2 lvl hlvl idx hidx' hnotR 0 (by decide)).trans ((hmemNL _).trans ((hmemH7L _).trans hLnd.1)))),
                 (hmemNR _).trans ((hmemH7R _).trans ((hmemR.2 lvl hlvl idx hidx' hnotR 8 (by decide)).trans ((hmemNL _).trans ((hmemH7L _).trans hLnd.2.1)))),
                 (hmemNR _).trans ((hmemH7R _).trans ((hmemR.2 lvl hlvl idx hidx' hnotR 16 (by decide)).trans ((hmemNL _).trans ((hmemH7L _).trans hLnd.2.2))))⟩
        · rw [if_neg hmid]
          have hRnd := hsubR lvl hlvl idx (by simpa using (show 2 ^ (7 - lvl) ≤ idx by omega)) (by omega)
          exact ⟨(hmemNR _).trans ((hmemH7R _).trans hRnd.1),
                 (hmemNR _).trans ((hmemH7R _).trans hRnd.2.1),
                 (hmemNR _).trans ((hmemH7R _).trans hRnd.2.2)⟩
      -- `[69..79]` compute topR.lo % 122238 -> 0x10E0, topL.lo % 122238 -> 0x10E8
      have hstTgt := symRun_reloc l3cSymTgt l3cIndepTgt (l3cSub 69 11 l3cBlkTgt rfl (by decide)) s5 hs5_pc
        (by simp [Result.obligs, l3cSymTgt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
      set s6 := l3cSymTgt.res.st.toState s5 (l3cSymTgt.res.pc.eval s5 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 69)) - 0x1000#64)) with hs6
      have hs6_pc : s6.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 80) := by
        rw [hs6, SymState.toState_pc]; simp only [l3cSymTgt.res, E.eval]; decide
      have hregTgt : RegsPreserved [.x5, .x6, .x7, .x28] s5 s6 := SymState.regsPreserved (by decide) s5 _
      have hmemTgt : MemEqOutside [(0x10e0, 0x10f0)] s5 s6 := by
        rw [hs6]; apply SymState.memEqOutside s5 _
        intro kv hkv a ha; have h0 := ha (0x10e0, 0x10f0) (by simp)
        simp only [l3cSymTgt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> (intro heq; simp only [Addr.eval, E.eval] at heq; subst heq; revert h0; decide)
      have hs5_topR : s5.getMem 0xc060#64 = (tbl 7 1).1 := by
        simpa [L3TreeNode, ADDR_L3_TREE] using (hcache5 7 (by decide) 1 (by decide)).1
      have hs5_topL : s5.getMem 0xc040#64 = (tbl 7 0).1 := by
        simpa [L3TreeNode, ADDR_L3_TREE] using (hcache5 7 (by decide) 0 (by decide)).1
      have hrem_eq : ∀ x : Word, rv64_remu x 122238#64 = BitVec.ofNat 64 (x.toNat % HMSG_T_MSG) := fun x => by
        apply BitVec.eq_of_toNat_eq
        rw [rv64_remu_toNat x 122238#64 (by decide)]
        have hlt : x.toNat % HMSG_T_MSG < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        rw [bv_ofNat_toNat_of_lt hlt]; rfl
      have hs6_tgt0 : s6.getMem ADDR_HMSG_TGT0 = BitVec.ofNat 64 ((tbl 7 1).1.toNat % HMSG_T_MSG) := by
        rw [hs6, SymState.toState_getMem]
        simp only [l3cSymTgt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HMSG_TGT0, hs5_topR,
          show (4320#64 : Word) ≠ 4328#64 by decide, ↓reduceIte]
        exact hrem_eq (tbl 7 1).1
      have hs6_tgt1 : s6.getMem ADDR_HMSG_TGT1 = BitVec.ofNat 64 ((tbl 7 0).1.toNat % HMSG_T_MSG) := by
        rw [hs6, SymState.toState_getMem]
        simp only [l3cSymTgt.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HMSG_TGT1, hs5_topL, ↓reduceIte]
        exact hrem_eq (tbl 7 0).1
      -- `[80..89]` Epilogue + `[90]` ret
      have hs6_sp : s6.getReg .x2 = L3C_SP_FRAME := by
        rw [hregTgt .x2 (by decide), hregNR .x2 (by decide), hregH7R .x2 (by decide), hs4_sp]
      have hstEp := symRun_reloc l3cSymEp l3cIndepEp (l3cSub 80 10 l3cBlkEp rfl (by decide)) s6 hs6_pc
        (by simp only [Result.obligs, l3cSymEp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs6_sp, L3C_SP_FRAME, BitVec.add_zero]; decide)
      set s7 := l3cSymEp.res.st.toState s6 (l3cSymEp.res.pc.eval s6 + ((SG_L3C_BASE + BitVec.ofNat 64 (4 * 80)) - 0x1000#64)) with hs7
      have hs7_pc : s7.pc = SG_L3C_BASE + BitVec.ofNat 64 (4 * 90) := by
        rw [hs7, SymState.toState_pc]; simp only [l3cSymEp.res, E.eval]; decide
      have hregEp : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s6 s7 :=
        SymState.regsPreserved (by decide) s6 _
      have hmemEp : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil l3cMemNilEp s6 _
      have hret := Steps.of_ret codeAt_SG_l3_build_cache 90 rfl s7 hs7_pc
      set t := s7.setPC (s7.getReg .x1 &&& ~~~1#64) with ht
      have hmem1t : MemEqOutside [(0x1000, 0x1060), (0x10e0, 0x10f0), (0x1600, 0x1780), (0x1b00, 0x1d00),
          (0xc000, 0x10000), (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat)] s1 t := fun a ha => by
        have hH := ha (0x1000, 0x1060) (by simp)
        have hT := ha (0x10e0, 0x10f0) (by simp)
        have hW := ha (0x1600, 0x1780) (by simp)
        have hM := ha (0x1b00, 0x1d00) (by simp)
        have hL3 := ha (0xc000, 0x10000) (by simp)
        have hS := ha (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat) (by simp)
        have hsub : ∀ rng ∈ [(0x1000, 0x1060), (0x1600, 0x1780), (ADDR_MSTACK.toNat, ADDR_MSTACK.toNat + 32 * 7),
            (0xc000, 0x10000), (WL_L3C_SP_FRAME.toNat, L3C_SP_FRAME.toNat)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl
          · exact hH
          · exact hW
          · simp only [ADDR_MSTACK, BitVec.toNat_ofNat]; omega
          · exact hL3
          · exact hS
        rw [ht, MachineState.getMem_setPC, hmemEp a,
          hmemTgt a (fun rng hrng => by simp at hrng; subst hrng; exact hT),
          hmemNR a, hmemH7R a, hmemR.1 a hsub, hmemNL a, hmemH7L a, hmemL.1 a hsub]
      have hsaved6 : ∀ off : Nat, off ≤ 64 →
          s6.getMem (L3C_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (L3C_SP_FRAME + BitVec.ofNat 64 off) := fun off hoff => by
        have hto : (L3C_SP_FRAME + BitVec.ofNat 64 off).toNat = L3C_SP_FRAME.toNat + off := by
          simp only [L3C_SP_FRAME, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hEq := hmem1t (L3C_SP_FRAME + BitVec.ofNat 64 off) (fun rng hrng => by
          rw [hto]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> (right; simp only [L3C_SP_FRAME, BitVec.toNat_ofNat]; omega))
        rw [ht, MachineState.getMem_setPC, hmemEp] at hEq; exact hEq
      have hs7_1 : s7.getReg .x1 = s.getReg .x1 := by
        rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp, BitVec.add_zero]
        have h0 := hsaved6 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0]
        simpa only [BitVec.add_zero] using hs1_saved 0 .x1 (by simp)
      refine (SimRun.of_steps_val tbl
        (Steps.of_eq (k' := 26) (c' := 32) ((((hstH7R.trans hstNR).trans hstTgt).trans hstEp).trans hret)
          (by simp [l3cSymH7Chk.res, l3cSymLfNext.res, l3cSymTgt.res, l3cSymEp.res])
          (by simp [l3cSymH7Chk.res, l3cSymLfNext.res, l3cSymTgt.res, l3cSymEp.res]))).conseq (by decide) ?_
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨by change s7.getReg .x1 &&& ~~~1#64 = _; rw [hs7_1],
        by rw [ht, MachineState.getReg_setPC, hs7, SymState.toState_getReg]; simp [l3cSymEp.res, RegFile.get, E.eval, BinOp.eval, hs6_sp, L3C_SP_FRAME, DATA_BASE],
        hcache5.of_memEqOutside (fun a ha => by rw [ht, MachineState.getMem_setPC, hmemEp a, hmemTgt a ha]) (fun rng hrng => by simp at hrng; subst hrng; left; decide),
        by rw [ht, MachineState.getMem_setPC, hmemEp, hs6_tgt0],
        by rw [ht, MachineState.getMem_setPC, hmemEp, hs6_tgt1],
        ?_, ?_,
        by have hlim : 2 * l3SubSteps 7 + 100 ≤ L3_CACHE_STEPS := by decide
           rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, l3cSymProl.res, l3cSymH7Chk.res, l3cSymLfNext.res] at hc1_st hc2_st ⊢; omega,
        by have hlim : 2 * l3SubCycles 7 + 100 ≤ L3_CACHE_CYCLES := by decide
           rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, l3cSymProl.res, l3cSymH7Chk.res, l3cSymLfNext.res] at hc1_cyc hc2_cyc ⊢; omega,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_blk, hc2_blk, l3SubBlocks, wotsLeafBlocks, L3_CACHE_BLOCKS]; decide,
        by rw [hc1_eq, hc2_eq]; simp only [ExecCost.add, hc1_cal, hc2_cal, l3SubCalls, wotsLeafCalls, L3_CACHE_CALLS]; decide⟩
      · -- `RegsPreserved l3BuildCacheClob s t`
        intro reg hreg; rw [ht, MachineState.getReg_setPC]
        by_cases h1 : reg = .x1; · subst h1; exact hs7_1
        by_cases h2 : reg = .x2; · subst h2; rw [hs7, SymState.toState_getReg]; simp [l3cSymEp.res, RegFile.get, E.eval, BinOp.eval, hs6_sp, L3C_SP_FRAME, DATA_BASE, hsp]
        by_cases h8 : reg = .x8; · subst h8; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 8 (by decide)).trans (hs1_saved 8 .x8 (by simp))
        by_cases h9 : reg = .x9; · subst h9; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 16 (by decide)).trans (hs1_saved 16 .x9 (by simp))
        by_cases h18 : reg = .x18; · subst h18; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 24 (by decide)).trans (hs1_saved 24 .x18 (by simp))
        by_cases h19 : reg = .x19; · subst h19; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 32 (by decide)).trans (hs1_saved 32 .x19 (by simp))
        by_cases h20 : reg = .x20; · subst h20; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 40 (by decide)).trans (hs1_saved 40 .x20 (by simp))
        by_cases h21 : reg = .x21; · subst h21; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 48 (by decide)).trans (hs1_saved 48 .x21 (by simp))
        by_cases h22 : reg = .x22; · subst h22; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 56 (by decide)).trans (hs1_saved 56 .x22 (by simp))
        by_cases h23 : reg = .x23; · subst h23; rw [hs7, SymState.toState_getReg]; simp only [l3cSymEp.res, RegFile.get, E.eval, Addr.eval, hs6_sp]; exact (hsaved6 64 (by decide)).trans (hs1_saved 64 .x23 (by simp))
        have hreg' : reg ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
            .x18, .x19, .x20, .x21, .x22, .x23, .x28, .x29, .x30, .x31] := by
          intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact h1 rfl | exact h2 rfl | exact h8 rfl | exact h9 rfl | exact h18 rfl | exact h19 rfl |
              exact h20 rfl | exact h21 rfl | exact h22 rfl | exact h23 rfl | exact hreg (by decide)
        rw [hregEp reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregTgt reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregNR reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregH7R reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregR reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregNL reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregH7L reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregL reg (fun hm => hreg' (reg_mem_of_subset rfl hm)),
          hregP reg (fun hm => hreg' (reg_mem_of_subset rfl hm))]
      · -- `MemEqOutside l3BuildCacheMemRanges s t`
        intro a ha
        have hH := ha (0x1000, 0x1060) (by unfold l3BuildCacheMemRanges; simp)
        have hT := ha (0x10e0, 0x10f0) (by unfold l3BuildCacheMemRanges; simp)
        have hW := ha (0x1600, 0x1780) (by unfold l3BuildCacheMemRanges; simp)
        have hM := ha (0x1b00, 0x1d00) (by unfold l3BuildCacheMemRanges; simp)
        have hL3 := ha (0xc000, 0x10000) (by unfold l3BuildCacheMemRanges; simp)
        have hS := ha (WL_L3C_SP_FRAME.toNat, DATA_BASE.toNat) (by unfold l3BuildCacheMemRanges; simp)
        rw [hmem1t a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hH
          · exact hT
          · exact hW
          · exact hM
          · exact hL3
          · simp only [WL_L3C_SP_FRAME, L3C_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega),
          hmemP a (fun rng hrng => by
            simp at hrng; subst hrng
            simp only [WL_L3C_SP_FRAME, L3C_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at hS ⊢; omega)]
    )).conseq (by simp only [l3cSymH7Chk.res, l3cSymLfNext.res]; omega) (fun _ _ _ h _ => h))).conseq
    (by simp only [l3cSymProl.res, l3SubSteps, wotsLeafSteps, L3_CACHE_STEPS]; decide) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F5_2871.Machine.HtSignProof
