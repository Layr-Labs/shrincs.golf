import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

/-! Verifier bridges between the chain machine code, scheme queries, and the signature node layout. -/

namespace ShrincsGolfCandidate.Bgs4.TV.Machine.VerBgsTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.TV.Machine.Images
open ShrincsGolfCandidate.Bgs4.TV.Machine.VerBase

set_option linter.unusedSimpArgs false

/-! ### 1. Chain bridges -/

theorem rcRed_guard (depth thr st : Nat) (a : BitVec 256)
    (h : (depth = BGS_L ∧ thr = 1) ∨ (depth ≠ BGS_L ∧ thr = 0)) :
    rcRed thr st a = guardRed depth st a := by
  unfold rcRed guardRed
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h2
    by_cases h3 : st = 0
    · rw [if_pos (by omega), if_pos ⟨h1, h3⟩]
    · rw [if_neg (by omega), if_neg (fun h => h3 h.2)]
  · subst h2; rw [if_neg (Nat.not_lt_zero _), if_neg (fun h => h1 h.1)]

theorem chainWireM_eq_bgsGuardChainM (pos layer owner depth nodeIdx thr : Nat)
    (hthr : (depth = BGS_L ∧ thr = 1) ∨ (depth ≠ BGS_L ∧ thr = 0)) :
    ∀ (n start : Nat) (nd : Node), start + n ≤ 64 →
      chainWireM KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) nodeIdx depth thr start n nd =
        bgsGuardChainM pos layer owner depth nodeIdx start n nd := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro start nd hle
    simp only [chainWireM, bgsGuardChainM, qQuery, hQuery, wireBgsGuard]
    congr 1; funext a
    rw [rcRed_guard depth thr start a hthr]
    exact ih (start + 1) _ (by omega)

theorem chainWireM_eq_chainM (layer tree leaf chain : Nat) :
    ∀ (n start : Nat) (nd : Node),
      chainWireM KIND_F_HT layer tree leaf chain 1 start n nd = chainM layer tree leaf chain start n nd := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start nd
    simp only [chainWireM, chainM, qQuery, hQuery, wireF]
    congr 1; funext a
    have : rcRed 1 start a = chainRed start a := by
      unfold rcRed chainRed
      by_cases h : start = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this]; exact ih (start + 1) _

/-! ### 2. `NARR` wire-order index maps -/

def NARR_R : Nat := 12
def narrLeafGuard (s : Nat) : Nat := s
def narrStep1Ht (l : Nat) : Nat := 8 + l
def narrEdge (s j : Nat) : Nat := 13 + 6 * s + j
def narrForestAuth (h : Nat) : Nat := 141 + h
def narrHtOther (l i : Nat) : Nat := 13 + htOthBase l + i
def narrHtAuth (l h : Nat) : Nat := 141 + htAuthBase l + h

/-- The node held at `NARR[i]` for a parsed signature (wire order). -/
def narrNodeOf (p : ParsedSig) (i : Nat) : Node :=
  if h1 : i < 12 then p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩
  else if i = 12 then p.r.setWidth 129
  else if h2 : i < 141 then p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩
  else if h3 : i < 181 then p.merkle ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩
  else 0

/-- All `181` wire nodes of `p` are in `NARR`. -/
def NarrSigAt (s : MachineState) (p : ParsedSig) : Prop := ∀ i < N_NARR, NarrAt s i (narrNodeOf p i)

theorem narrNodeOf_R (p : ParsedSig) : narrNodeOf p NARR_R = p.r.setWidth 129 := by
  simp [narrNodeOf, NARR_R]

theorem narrNodeOf_leafGuard (p : ParsedSig) {s : Nat} (hs : s < 8) :
    narrNodeOf p (narrLeafGuard s) = p.step1 ⟨s, by unfold STEP1_SLOTS; omega⟩ := by
  simp [narrNodeOf, narrLeafGuard, show s < 12 by omega]

theorem narrNodeOf_step1Ht (p : ParsedSig) {l : Nat} (hl : l < 4) :
    narrNodeOf p (narrStep1Ht l) = htStep1Of p l := by
  simp [narrNodeOf, narrStep1Ht, htStep1Of, show 8 + l < 12 by omega, STEP1_SLOTS]

theorem narrNodeOf_edge (p : ParsedSig) {s j : Nat} (hs : s < 8) (hj : j < 6) :
    narrNodeOf p (narrEdge s j) = p.chains ⟨6 * s + j, by unfold CHAIN_SLOTS; omega⟩ := by
  unfold narrNodeOf narrEdge
  rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  congr 2; omega

theorem narrNodeOf_forestAuth (p : ParsedSig) {h : Nat} (hh : h < 3) :
    narrNodeOf p (narrForestAuth h) = p.merkle ⟨h, by unfold MERKLE_SLOTS; omega⟩ := by
  unfold narrNodeOf narrForestAuth
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  exact congrArg p.merkle (Fin.ext (show 141 + h - 141 = h by omega))

theorem narrNodeOf_htOther (p : ParsedSig) {l i : Nat} (hl : l < 4) (hi : i < htL l - 1) :
    narrNodeOf p (narrHtOther l i) = (htOthersOf p l).getD i 0 := by
  have hb : htOthBase l + (htL l - 1) ≤ CHAIN_SLOTS ∧ 48 ≤ htOthBase l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [htOthBase, htL, CHAIN_SLOTS]
  unfold narrNodeOf narrHtOther htOthersOf
  rw [dif_neg (by omega), if_neg (by omega), dif_pos (by unfold CHAIN_SLOTS at hb; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rw [dif_pos (by omega)]
  congr 2; omega

theorem narrNodeOf_htAuth (p : ParsedSig) {l h : Nat} (hl : l < 4) (hh : h < htHeight l) :
    narrNodeOf p (narrHtAuth l h) = (htAuthOf p l).getD h 0 := by
  have hb : htAuthBase l + htHeight l ≤ MERKLE_SLOTS ∧ 3 ≤ htAuthBase l := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [htAuthBase, htHeight, MERKLE_SLOTS]
  unfold narrNodeOf narrHtAuth htAuthOf
  rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos (by unfold MERKLE_SLOTS at hb; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  simp only [Option.map_some, Option.getD_some]
  rw [dif_pos (by omega)]
  exact congrArg p.merkle (Fin.ext (show 141 + htAuthBase l + h - 141 = htAuthBase l + h by omega))

/-- The logical BGS array (`bgsNodesOf`, `59` nodes) read from `NARR`: logical node `k < 56` of layer
    `s = 7 - k / 7` is the edge guard `narrEdge s (k % 7)` (`k % 7 < 6`) or the leaf guard `narrLeafGuard s`;
    `k = 56, 57, 58` are the forest auth nodes. -/
def narrOfBgs (k : Nat) : Nat :=
  if k < 56 then (if k % 7 < 6 then narrEdge (7 - k / 7) (k % 7) else narrLeafGuard (7 - k / 7))
  else narrForestAuth (k - 56)

theorem narrNodeOf_bgs (p : ParsedSig) (k : Fin TOTAL_NODES) (hk : k.val < 59) :
    narrNodeOf p (narrOfBgs k.val) = bgsNodesOf p k := by
  unfold narrOfBgs bgsNodesOf
  by_cases h1 : k.val < 56
  · rw [if_pos h1, dif_pos h1]
    by_cases h2 : k.val % 7 < 6
    · rw [if_pos h2, dif_pos h2, narrNodeOf_edge p (by omega) h2]
    · rw [if_neg h2, dif_neg h2, narrNodeOf_leafGuard p (by omega)]
  · rw [if_neg h1, dif_neg h1, dif_pos hk, narrNodeOf_forestAuth p (by omega)]

theorem narrOfBgs_lt (k : Nat) (hk : k < 59) : narrOfBgs k < N_NARR := by
  unfold narrOfBgs narrEdge narrLeafGuard narrForestAuth N_NARR
  split_ifs <;> omega

theorem Steps.of_jal_ra_code {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (next target : Word)
    (hnext : base + BitVec.ofNat 64 (4 * idx) + 4#64 = next)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x1 next).setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hst := Steps.of_jal_ra hf
  rwa [hpc, hnext, htgt] at hst

theorem SimRun.then_exists {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m k cyc : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {Q : MachineState → α → ExecCost → MachineState → Prop}
    (hr : SimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m → ∃ u, Steps image t k cyc u ∧ Q t a c u) :
    SimRun image s ideal (m + k)
      (fun u a c => ∃ t c', P t a c' ∧ c'.steps ≤ m ∧ Q t a c' u ∧ c = c'.add ⟨k, cyc, 0, 0⟩) := by
  intro fuel hfuel β cont R hcont
  apply hr fuel (by omega) cont R
  intro t a c₁ hp₁ hst₁
  obtain ⟨u, hst, hq⟩ := hs t a c₁ hp₁ hst₁
  have hfk : (fuel - c₁.steps) - k + k = fuel - c₁.steps := by omega
  rw [← hfk, hst.execute ((fuel - c₁.steps) - k)]
  apply ExecSim.map_left (fun r => r.charge cyc 0)
  have hc := hcont u a (c₁.add ⟨k, cyc, 0, 0⟩) ⟨t, c₁, hp₁, hst₁, hq, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e b tailBlks tailCalls h
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using h

theorem NarrAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {j : Nat} {nd : Node}
    (hj : j < N_NARR) (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x3000 ∨ 0x46a0 ≤ r.1)
    (h : NarrAt s j nd) : NarrAt t j nd := by
  have key : ∀ k, k < 32 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk =>
    hm _ (fun r hrr => by
      have := hr r hrr; rw [narrW_toNat hj hk]; unfold N_NARR at hj; omega)
  exact ⟨by rw [key 0 (by decide)]; exact h.1, by rw [key 8 (by decide)]; exact h.2.1,
    by rw [key 16 (by decide)]; exact h.2.2⟩

end ShrincsGolfCandidate.Bgs4.TV.Machine.VerBgsTree
