import ShrincsGolfCandidate.S2795.Counts
import ShrincsGolfCandidate.S2795.BudVNum

/-! # Signing moment: compressions of the parts of a signature (`BudVCost.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Scheme.Counts
open ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators

/-! ### Hypertree -/

/-- One leaf. -/
def leafC (l : Nat) : Nat := htL l * (htW l - 1) + 6 + htLeafExtra l

theorem cost_leaf (h : Hash) (l tree lf : Nat) (co ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf co ds) = leafC l := by
  rw [htLeafM, compBlocks_bind, compBlocks_bind, compBlocks_pure,
    compBlocks_repHashM h _ _ _ fun j x => blocks_wireWotsLeafRep l tree lf j x, blocks_wireWotsLeaf, compBlocks_seqM,
    Finset.sum_congr rfl (g := fun _ => htW l - 1), Finset.sum_const, Finset.card_range, smul_eq_mul, leafC]
  · change _ + (6 + htLeafExtra l) + 0 = _; omega
  · intro c _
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

theorem len_leaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) :
    (evalWithAnswerFn h (htLeavesM seed l tree pre ds)).length = ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum := by
  rw [htLeavesM, evalWithAnswerFn_bind, eval_seqM, evalWithAnswerFn_pure, List.length_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [Function.comp_apply]
  cases pre with
  | none => dsimp only; rw [evalWithAnswerFn_bind, eval_seqM, List.length_map, List.length_range']
  | some p => dsimp only; split_ifs <;> rw [evalWithAnswerFn_bind, eval_seqM, List.length_map, List.length_range']

theorem tree_nums : ∀ l < 3, ((List.range' 0 (nGrps l)).map (grpLeaves l)).sum = htN l ∧
    (∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l)) + lvCost l (htN l - htDeep l) (htHeight l - 1) 0 (min (htDeep l) (htN l)) =
      sibC l + restC l ∧ sibC l = 5 + leafC l := by decide +kernel

theorem grp_five {l lf : Nat} (hl : l < 3) (h : lf < htN l) : grpCalls l (lf / 4) = 5 := by
  unfold grpCalls grpLeaves
  interval_cases l <;> simp only [htN] at h ⊢ <;> omega

/-- The rest of a tree, after the sibling leaf. -/
theorem cost_tree (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 3) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) : compBlocks h (htTreeM seed l tree (some p) ds) = restC l := by
  obtain ⟨n1, n2, n3⟩ := tree_nums l hl
  have h1 := cost_leaves h seed l tree p ds hp hd
  rw [grp_five hl hp] at h1
  have e := (len_leaves h seed l tree (some p) ds).trans n1
  rw [htTreeM, compBlocks_bind]
  generalize evalWithAnswerFn h (htLeavesM seed l tree (some p) ds) = lv at e
  rw [compBlocks_bind, compBlocks_pure, cost_htLevels, List.length_drop, List.length_take, List.length_map, e]
  omega

/-- Sibling leaf with the coefficients of its group. -/
theorem cost_sib (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 3) (tree : Nat) {lf : Nat} (hlf : lf < htN l) (lf' : Nat) :
    compBlocks h (do let co ← coefsM seed l tree (lf / 4); let x ← htLeafM l tree lf' co []; pure (co, x.1)) = sibC l := by
  rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_coefs, cost_leaf _ _ _ _ _ _ (by simp), grp_five hl hlf, (tree_nums l hl).2.2, Nat.add_zero]

/-- Opening of layer 3. -/
theorem cost_open (h : Hash) (seed : BitVec 128) (lf : Nat) (ds : List Nat) (hd : WotsOK 3 ds) :
    compBlocks h (do let co ← coefsM seed 3 0 (lf / 4); seqM (fun c => htChainM 3 0 lf c 0 (htW 3 - 1 - ds.getD c 0) (startOf co lf c)) (htL 3) 0) ≤
      restC 3 := by
  obtain ⟨h1, h2, h3⟩ := hd
  rw [compBlocks_bind, compBlocks_seqM, cost_coefs, Finset.sum_congr rfl (g := fun c => htW 3 - 1 - ds.getD c 0) fun c _ => by
    rw [cost_htChain, Nat.zero_add]]
  have hs := sum_getD ds _ h1
  have hle : ∀ c ∈ Finset.range (htL 3), ds.getD c 0 ≤ htW 3 - 1 := fun c hc => by
    have hc := Finset.mem_range.mp hc
    have := h2 _ (List.getElem_mem (h1.symm ▸ hc : c < ds.length))
    rw [← List.getElem_eq_getD (h := h1.symm ▸ hc)]; omega
  have e : ∑ c ∈ Finset.range (htL 3), (htW 3 - 1 - ds.getD c 0) + ∑ c ∈ Finset.range (htL 3), ds.getD c 0 = htL 3 * (htW 3 - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => htW 3 - 1) fun c hc => Nat.sub_add_cancel (hle c hc), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  rw [hs, h3] at e
  have g5 : grpCalls 3 (lf / 4) ≤ 5 := by unfold grpCalls grpLeaves; omega
  simp only [htL, htW, htV, restC] at e ⊢
  simp only [↓reduceIte]
  omega

/-! ### Few-time layer -/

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

def clC (sh r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if r ≠ 0 ∧ d = 0 then 0 else 2 ^ d * (1 + if r = 0 ∧ d = 0 ∧ sh = 0 then 1 else 0)) + clC sh r d

theorem cost_climb (h : Hash) (pos r ow lf : Nat) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap r d) :
    ∀ n cur, compBlocks h (ftsClimbM pos r ow lf ds n cur) = clC (posSh pos) r n
  | 0, _ => rfl
  | d + 1, cur => by
    have e : ∀ {α : Type} (k : List Node → OracleComp HashSpec α) (C : Nat) (_ : ∀ x, compBlocks h (k x) = C) (ends : List Node),
        compBlocks h (if r ≠ 0 ∧ d = 0 then (do let nxt ← pure ends; k nxt)
          else do let nxt ← seqM (fun p => ftsNodeM pos r ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0; k nxt) =
          (if r ≠ 0 ∧ d = 0 then 0 else 2 ^ d * (1 + if r = 0 ∧ d = 0 ∧ posSh pos = 0 then 1 else 0)) + C := by
      intro α k C hk ends
      by_cases h1 : r ≠ 0 ∧ d = 0
      · rw [if_pos h1, if_pos h1, compBlocks_bind, hk]; rfl
      · rw [if_neg h1, if_neg h1]
        simp only [compBlocks_bind, hk, compBlocks_seqM, cost_ftsNode, bgsNodeExtra, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [ftsClimbM, clC, compBlocks_bind, compBlocks_seqM]
    dsimp only
    rw [e _ (clC (posSh pos) r d) fun x => by rw [compBlocks_bind, compBlocks_pure, cost_climb h pos r ow lf ds hd d, Nat.add_zero]]
    simp only [cost_save _ _ _ _ _ _ _ _ (hd d), Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

def owC (sh r : Nat) : Nat := lvC r + clC sh r (roundL r)

theorem cost_owner (h : Hash) (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap r d) : compBlocks h (ftsOwnerM seed pos r tops lf ds ow) = owC (posSh pos) r := by
  rw [ftsOwnerM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_ftsLeaves _ _ _ _ _ _ _ (fun e => by subst e; exact hd 2),
    cost_climb _ _ _ _ _ _ hd, owC, Nat.add_zero]

theorem cost_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (ftsRoundsM seed gd n tops) = ∑ r ∈ Finset.range n, nOwners gd.pos.U r * owC gd.pos.sh r
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [ftsRoundsM, compBlocks_bind, compBlocks_seqM, Finset.sum_range_succ,
      Finset.sum_congr rfl fun j _ => (cost_owner h seed gd.pos.nat r tops _ _ (0 + j) (dig_le gd.ch hr)).trans (by rw [posSh_nat]),
      Finset.sum_const, Finset.card_range, smul_eq_mul,
      compBlocks_bind, compBlocks_pure, cost_rounds h seed gd r (by omega), Nat.add_zero, Nat.add_comm]

theorem len_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops,
    (evalWithAnswerFn h (ftsRoundsM seed gd (n + 1) tops)).1.length = nOwners gd.pos.U 0
  | 0, tops => by
    rw [ftsRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_seqM, ftsRoundsM, evalWithAnswerFn_pure]
    simp only [List.length_map, List.length_range']
  | n + 1, tops => by
    rw [ftsRoundsM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact len_rounds h seed gd n _

def trC (sh : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, k, len => len / 2 * (1 + if sh ≤ k + 1 then 1 else 0) + trC sh n (k + 1) (len / 2)

theorem cost_ftsMerkle (h : Hash) (pos k idx : Nat) (a b : Node) :
    compBlocks h (ftsMerkleM pos k idx a b) = 1 + bgsMerkleExtra pos k := by
  rw [ftsMerkleM, compBlocks_bind, compBlocks_pure,
    compBlocks_repHashM h _ _ _ fun j x => blocks_wireBgsMerkleRep pos k idx j x, blocks_wireBgsMerkle, Nat.add_zero]

theorem cost_top (h : Hash) (pos : Nat) : ∀ n k idx cur, compBlocks h (ftsTreeM pos n k idx cur) = trC (posSh pos) n k cur.length
  | 0, _, _, _ => rfl
  | n + 1, k, idx, cur => by
    rw [ftsTreeM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_top h pos n, compBlocks_seqM, eval_seqM, List.length_map, List.length_range',
      trC]
    simp only [cost_ftsMerkle, bgsMerkleExtra, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero]

theorem fts_nums : ∀ s < 3, (∑ r ∈ Finset.range 15, nOwners (2 ^ (4 + s)) r * owC s r) + trC s (4 + s - 1) 0 (nOwners (2 ^ (4 + s)) 0) =
    Sheet.FS (2 ^ (4 + s)) := by decide +kernel

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega

theorem cost_ftsSign (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : compBlocks h (ftsSignM seed gd) = Sheet.FS (2 ^ (4 + gd.pos.sh)) := by
  rw [ftsSignM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_top, posSh_nat, List.length_map, len_rounds, cost_rounds h seed gd 15 le_rfl,
    ← fts_nums _ (sh_lt gd.pos)]
  rfl

/-! ### Tags -/

/-- Only circuit and key-derivation calls. -/
abbrev Low (q : Query) : Prop := queryTag q < 2

theorem low_seq {α : Type} {P : Query → Prop} {f : Nat → OracleComp HashSpec α} (hf : ∀ i, OnlyQueries P (f i)) : ∀ n i, OnlyQueries P (seqM f n i)
  | 0, _ => trivial
  | n + 1, i => onlyQueries_bind (hf i) fun _ => onlyQueries_bind (low_seq hf n (i + 1)) fun _ => onlyQueries_pure _ _

theorem low_circ {b : Nat} {hb : 1 ≤ b} {k l w i j s : Nat} {ns : List Node} : OnlyQueries Low (hQuery (wireCircuit b hb k l w i j s ns)) :=
  (onlyQueries_hQuery _ _).mpr (by rw [Low, queryTag_wireCircuit]; decide)
theorem low_prf {b : Bool} {l w i j : Nat} {s : BitVec 128} : OnlyQueries Low (hQuery (wirePrf b l w i j s)) :=
  (onlyQueries_hQuery _ _).mpr (by rw [Low, queryTag_wirePrf]; decide)
theorem low_rep {k l w i j s : Nat} {x : BitVec 256} : OnlyQueries Low (hQuery (wireRep k l w i j s x)) :=
  (onlyQueries_hQuery _ _).mpr (by rw [Low, queryTag_wireRep]; decide)

theorem low_coefs (seed : BitVec 128) (l tree g : Nat) : OnlyQueries Low (coefsM seed l tree g) :=
  onlyQueries_bind (low_seq (fun _ => low_prf) _ _) fun _ => onlyQueries_pure _ _

theorem low_htChain (l tree lf ch : Nat) : ∀ n st nd, OnlyQueries Low (htChainM l tree lf ch st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind low_circ fun _ => low_htChain l tree lf ch n _ _

theorem low_repSteps {k l w i1 i2 : Nat} : ∀ n j x, OnlyQueries Low (repStepsM (wireRep k l w i1 i2) n j x)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind low_rep fun _ => low_repSteps n _ _

theorem low_leaf (l tree lf : Nat) (co ds : List Nat) : OnlyQueries Low (htLeafM l tree lf co ds) :=
  onlyQueries_bind (low_seq (fun _ => onlyQueries_bind (low_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_bind (low_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _)
    fun _ => onlyQueries_bind (onlyQueries_bind low_circ fun _ => low_repSteps _ _ _) fun _ => onlyQueries_pure _ _

theorem low_leaves (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OnlyQueries Low (htLeavesM seed l tree pre ds) := by
  refine onlyQueries_bind (low_seq (fun g => ?_) _ _) fun _ => onlyQueries_pure _ _
  cases pre with
  | none => exact onlyQueries_bind (low_coefs _ _ _ _) fun _ => low_seq (fun _ => low_leaf _ _ _ _ _) _ _
  | some p =>
    have e : ∀ co, OnlyQueries Low (seqM (fun j => if p.lf = 4 * g + j then pure (p.nd, []) else htLeafM l tree (4 * g + j) co ds) (grpLeaves l g) 0) :=
      fun co => low_seq (fun j => by split_ifs; exacts [onlyQueries_pure _ _, low_leaf _ _ _ _ _]) _ _
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_pure _ _) e
    · exact onlyQueries_bind (low_coefs _ _ _ _) e

theorem low_levels (l tree : Nat) (sh : List Node) : ∀ n k cur, OnlyQueries Low (htLevelsM l tree sh n k cur)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (low_seq (fun _ => onlyQueries_bind (onlyQueries_bind low_circ fun _ => low_repSteps _ _ _) fun _ => onlyQueries_pure _ _) _ _)
      fun _ => onlyQueries_bind (low_levels l tree sh n _ _) fun _ => onlyQueries_pure _ _

theorem low_tree (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OnlyQueries Low (htTreeM seed l tree pre ds) :=
  onlyQueries_bind (low_leaves _ _ _ _ _) fun _ => onlyQueries_bind (low_levels _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem low_ftsChain (pos r ow d idx : Nat) : ∀ n st nd, OnlyQueries Low (ftsChainM pos r ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind low_circ fun _ => low_ftsChain pos r ow d idx n _ _

theorem low_save (pos r ow d idx e : Nat) (nd : Node) : OnlyQueries Low (ftsChainSaveM pos r ow d idx e nd) :=
  onlyQueries_bind (low_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (low_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem low_climb (pos r ow lf : Nat) (ds : List Nat) : ∀ n cur, OnlyQueries Low (ftsClimbM pos r ow lf ds n cur)
  | 0, _ => trivial
  | d + 1, cur => by
    refine onlyQueries_bind (low_seq (fun _ => low_save _ _ _ _ _ _ _) _ _) fun _ => ?_
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ => onlyQueries_bind (low_climb pos r ow lf ds d _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (low_seq (fun _ => onlyQueries_bind (onlyQueries_bind low_circ fun _ => low_repSteps _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
        onlyQueries_bind (low_climb pos r ow lf ds d _) fun _ => onlyQueries_pure _ _

theorem low_owner (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OnlyQueries Low (ftsOwnerM seed pos r tops lf ds ow) := by
  refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (low_climb _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  unfold ftsLeavesM
  split_ifs
  · exact onlyQueries_bind low_prf fun _ => onlyQueries_bind low_prf fun _ => low_seq (fun _ => low_save _ _ _ _ _ _ _) _ _
  · exact low_seq (fun _ => onlyQueries_bind low_circ fun _ => onlyQueries_pure _ _) _ _

theorem low_rounds (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, OnlyQueries Low (ftsRoundsM seed gd n tops)
  | 0, _ => trivial
  | n + 1, _ => onlyQueries_bind (low_seq (fun _ => low_owner _ _ _ _ _ _ _) _ _) fun _ => onlyQueries_bind (low_rounds seed gd n _) fun _ => onlyQueries_pure _ _

theorem low_top (pos : Nat) : ∀ n k idx cur, OnlyQueries Low (ftsTreeM pos n k idx cur)
  | 0, _, _, _ => trivial
  | n + 1, _, _, _ => onlyQueries_bind (low_seq (fun _ => onlyQueries_bind (onlyQueries_bind low_circ fun _ => low_repSteps _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
      onlyQueries_bind (low_top pos n _ _ _) fun _ => onlyQueries_pure _ _

theorem low_ftsSign (seed : BitVec 128) (gd : GoodDigest) : OnlyQueries Low (ftsSignM seed gd) :=
  onlyQueries_bind (low_rounds _ _ _ _) fun _ => onlyQueries_bind (low_top _ _ _ _ _) fun _ => onlyQueries_pure _ _

end ShrincsGolfCandidate.S2795.Budgets.SignV
