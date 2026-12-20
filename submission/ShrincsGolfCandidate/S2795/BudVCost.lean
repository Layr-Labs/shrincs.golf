-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.BudVNum

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Scheme.Counts
open ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators

def leafC (l : Nat) : Nat := htL l * (htW l - 1) + 6

theorem cost_leaf (h : Hash) (l tree lf : Nat) (co ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf co ds) = leafC l := by
  rw [htLeafM, compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_wireWotsLeaf, compBlocks_seqM,
    Finset.sum_congr rfl (g := fun _ => htW l - 1), Finset.sum_const, Finset.card_range, smul_eq_mul, leafC]
  intro c _
  simp only [compBlocks_bind, cost_htChain, compBlocks_pure]
  have := hd (0 + c); omega

theorem grp_sum {l lf g C : Nat} (hlf : lf < htN l) :
    (∑ j ∈ Finset.range (grpLeaves l g), if lf = 4 * g + j then 0 else C) + (if lf / 4 = g then C else 0) = grpLeaves l g * C := by
  have e : (if lf / 4 = g then C else 0) = ∑ j ∈ Finset.range (grpLeaves l g), if lf = 4 * g + j then C else 0 := by
    by_cases hg : lf / 4 = g
    · rw [if_pos hg, Finset.sum_eq_single (lf % 4), if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; rw [Finset.mem_range, grpLeaves] at h; omega
    · rw [if_neg hg, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_range, grpLeaves] at hj; rw [if_neg (by omega)]
  rw [e, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => C) fun j _ => by split_ifs <;> omega, Finset.sum_const, Finset.card_range,
    smul_eq_mul]

theorem cost_leaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeavesM seed l tree (some p) ds) + (grpCalls l (p.lf / 4) + leafC l) =
      ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l) := by
  have e : grpCalls l (p.lf / 4) + leafC l = ∑ g ∈ Finset.range (nGrps l), if p.lf / 4 = g then grpCalls l g + leafC l else 0 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by unfold nGrps; omega))]
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, ← grp_sum (g := g) (C := leafC l) hp]
  have e2 : ∀ co, compBlocks h (seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) =
      ∑ j ∈ Finset.range (grpLeaves l g), if p.lf = 4 * g + j then 0 else leafC l := by
    intro co
    rw [compBlocks_seqM]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
    split_ifs
    · rfl
    · exact cost_leaf h l tree _ co ds hd
  dsimp only
  by_cases hg : p.lf / 4 = g
  · rw [if_pos hg, if_pos hg, if_pos hg, compBlocks_bind, compBlocks_pure, e2]; omega
  · rw [if_neg hg, if_neg hg, if_neg hg, compBlocks_bind, cost_coefs, e2]; omega

theorem tree_nums : ∀ l < 3, ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum = htN l ∧
    (∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l)) + lvCost l (htN l - htDeep l) (htHeight l - 1) 0 (min (htDeep l) (htN l)) =
      sibC l + restC l ∧ sibC l = 5 + leafC l := by decide +kernel

theorem grp_five {l lf : Nat} (hl : l < 3) (h : lf < htN l) : grpCalls l (lf / 4) = 5 := by
  unfold grpCalls grpLeaves
  interval_cases l <;> simp only [htN] at h ⊢ <;> omega

theorem cost_sib (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 3) (tree : Nat) {lf : Nat} (hlf : lf < htN l) (lf' : Nat) :
    compBlocks h (do let co ← coefsM seed l tree (lf / 4); let x ← htLeafM l tree lf' co []; pure (co, x.1)) = sibC l := by
  rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_coefs, cost_leaf _ _ _ _ _ _ (by simp), grp_five hl hlf, (tree_nums l hl).2.2, Nat.add_zero]

theorem dig_le (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) : (c.digits r).getD d 0 ≤ cap r d := by
  obtain ⟨-, -, h⟩ := words_spec r hr _ (digits_mem c hr)
  by_cases hd : d < (c.digits r).length
  · exact h d hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem cost_save (h : Hash) (pos r ow d idx e : Nat) (nd : Node) (he : e ≤ cap r d) : compBlocks h (ftsChainSaveM pos r ow d idx e nd) = cap r d := by
  rw [ftsChainSaveM]; simp only [compBlocks_bind, compBlocks_pure, cost_ftsChain]; omega

def lvC (r : Nat) : Nat := if r = 14 then 2 + 4 * cap 14 2 else 2 ^ roundL r

theorem cost_ftsLeaves (h : Hash) (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node)) (e : Nat) (he : r = 14 → e ≤ cap 14 2) :
    compBlocks h (ftsLeavesM seed pos r ow tops e) = lvC r := by
  unfold ftsLeavesM lvC
  split_ifs with hr
  · simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf, compBlocks_seqM, cost_save _ _ _ _ _ _ _ _ (he hr), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  · simp only [compBlocks_seqM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerge, compBlocks_pure, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    omega

def clC (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if r ≠ 0 ∧ d = 0 then 0 else 2 ^ d) + clC r d

theorem cost_climb (h : Hash) (pos r ow lf : Nat) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap r d) :
    ∀ n cur, compBlocks h (ftsClimbM pos r ow lf ds n cur) = clC r n
  | 0, _ => rfl
  | d + 1, cur => by
    have e : ∀ {α : Type} (k : List Node → OracleComp HashSpec α) (C : Nat) (_ : ∀ x, compBlocks h (k x) = C) (ends : List Node),
        compBlocks h (if r ≠ 0 ∧ d = 0 then (do let nxt ← pure ends; k nxt)
          else do let nxt ← seqM (fun p => ftsNodeM pos r ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0; k nxt) =
          (if r ≠ 0 ∧ d = 0 then 0 else 2 ^ d) + C := by
      intro α k C hk ends
      split_ifs
      · rw [compBlocks_bind, hk]; rfl
      · simp only [compBlocks_bind, hk, compBlocks_seqM, cost_ftsNode, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
    rw [ftsClimbM, clC, compBlocks_bind, compBlocks_seqM]
    dsimp only
    rw [e _ (clC r d) fun x => by rw [compBlocks_bind, compBlocks_pure, cost_climb h pos r ow lf ds hd d, Nat.add_zero]]
    simp only [cost_save _ _ _ _ _ _ _ _ (hd d), Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

def owC (r : Nat) : Nat := lvC r + clC r (roundL r)

theorem cost_owner (h : Hash) (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap r d) : compBlocks h (ftsOwnerM seed pos r tops lf ds ow) = owC r := by
  rw [ftsOwnerM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_ftsLeaves _ _ _ _ _ _ _ (fun e => by subst e; exact hd 2),
    cost_climb _ _ _ _ _ _ hd, owC, Nat.add_zero]

theorem cost_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (ftsRoundsM seed gd n tops) = ∑ r ∈ Finset.range n, nOwners gd.pos.U r * owC r
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [ftsRoundsM, compBlocks_bind, compBlocks_seqM, Finset.sum_range_succ,
      Finset.sum_congr rfl fun j _ => cost_owner h seed gd.pos.nat r tops _ _ (0 + j) (dig_le gd.ch hr), Finset.sum_const, Finset.card_range, smul_eq_mul,
      compBlocks_bind, compBlocks_pure, cost_rounds h seed gd r (by omega), Nat.add_zero, Nat.add_comm]

def trC : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, len => len / 2 + trC n (len / 2)

theorem fts_nums : ∀ s < 3, (∑ r ∈ Finset.range 15, nOwners (2 ^ (4 + s)) r * owC r) + trC (4 + s - 1) (nOwners (2 ^ (4 + s)) 0) =
    Sheet.FS (2 ^ (4 + s)) := by decide +kernel

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega

abbrev Low (q : Query) : Prop := queryTag q < 2

end ShrincsGolfCandidate.S2795.Budgets.SignV
