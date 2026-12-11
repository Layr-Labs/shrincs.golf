import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-! # The leaf that `ht_tree` takes as known is in its result -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem inv_seqM {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ k, i ≤ k → k < i + n → PathInv (P k) (f k)) →
    PathInv (fun xs : List α => xs.length = n ∧ ∀ j < n, P (i + j) (xs.getD j d)) (seqM f n i)
  | 0, _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, i, h => by
    rw [seqM]
    refine (h i le_rfl (by omega)).bind fun a ha => (inv_seqM d n (i + 1) fun k h1 h2 => h k (by omega) (by omega)).bind fun xs hx => ?_
    refine ⟨by rw [List.length_cons, hx.1], fun j hj => ?_⟩
    rcases j with _ | j
    · exact ha
    · rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact hx.2 j (by omega)

theorem flatten_getD {α : Type} (d : α) : ∀ (xss : List (List α)) (g j : Nat), (∀ ys ∈ xss, ys.length = 4) → j < 4 → g < xss.length → xss.flatten.getD (4 * g + j) d = (xss.getD g []).getD j d
  | [], g, _, _, _, hg => absurd hg (Nat.not_lt_zero g)
  | ys :: xss, 0, j, h, hj, _ => by
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by rw [h ys List.mem_cons_self]; exact hj), List.getD_cons_zero]
  | ys :: xss, g + 1, j, h, hj, hg => by
    have h4 := h ys List.mem_cons_self
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), h4, show 4 * (g + 1) + j - 4 = 4 * g + j by omega, List.getD_cons_succ]
    exact flatten_getD d xss g j (fun y hy => h y (List.mem_cons_of_mem _ hy)) hj (by rw [List.length_cons] at hg; omega)

theorem grp_four : ∀ l < 4, ∀ g < nGrps l, grpLeaves l g = 4 := by decide +kernel

theorem leaves_pre (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun lv => (lv.map Prod.fst).getD p.lf 0 = p.nd) (htLeavesM seed l tree (some p) ds) := by
  unfold htLeavesM
  refine (inv_seqM (P := fun g ys => ys.length = 4 ∧ ∀ j < 4, p.lf = 4 * g + j → ys.getD j (0, []) = (p.nd, [])) [] (nGrps l) 0 fun g _ hg => ?_).bind fun xss hx => ?_
  · have hco : ∀ co : List Nat, PathInv (fun ys : List (Node × List Node) => ys.length = 4 ∧ ∀ j < 4, p.lf = 4 * g + j → ys.getD j (0, []) = (p.nd, []))
        (seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) := fun co => by
      rw [grp_four l hl g (by omega)]
      refine (inv_seqM (P := fun j y => p.lf = 4 * g + j → y = (p.nd, [])) (0, []) 4 0 fun j _ _ => ?_).mono fun ys hy => ⟨hy.1, fun j hj h => hy.2 j hj (by omega)⟩
      by_cases h : p.lf = 4 * g + j
      · rw [if_pos h]; exact fun _ => rfl
      · exact (Out.all _).mono fun _ _ h' => absurd h' h
    by_cases h : p.lf / 4 = g
    · simp only [if_pos h, pure_bind]; exact hco _
    · simp only [if_neg h]; exact (Out.all _).bind fun co _ => hco co
  · have hg : p.lf / 4 < nGrps l := by unfold nGrps; omega
    have hall : ∀ ys ∈ xss, ys.length = 4 := fun ys hy => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := (hx.2 i (by rw [← hx.1]; exact hi)).1
      rwa [List.getD_eq_getElem _ _ hi] at this
    have h1 := flatten_getD (0, []) xss (p.lf / 4) (p.lf % 4) hall (by omega) (by rw [hx.1]; exact hg)
    rw [(hx.2 _ hg).2 (p.lf % 4) (by omega) (by omega), show 4 * (p.lf / 4) + p.lf % 4 = p.lf by omega] at h1
    change (xss.flatten.map Prod.fst).getD p.lf 0 = p.nd
    rw [List.getD_eq_getElem?_getD] at h1 ⊢
    rw [List.getElem?_map]
    cases hc : xss.flatten[p.lf]? with
    | none => rw [hc] at h1; exact congrArg Prod.fst h1
    | some y => rw [hc] at h1; exact congrArg Prod.fst h1

theorem tree_pre (S : SearchFn) (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun r => r.nds.getD p.lf 0 = p.nd) (htTreeS S seed l tree (some p) ds) :=
  (leaves_pre seed hl tree p ds hp).bind fun _ h => (Out.all _).bind fun _ _ => h

end ShrincsGolfCandidate.S2769.Machine.HtS
