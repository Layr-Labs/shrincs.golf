import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.S2795.BudVNum

/-!
# Signing with unsent counters: compressions and calls of the parts (`UnsentBudCost.lean`)

`BudCost.lean` without the sheet of 2,766, and the calls of the joint search (`only_full`). `TQ` and `FQ` are the calls of the searches, `Plain` the other circuit and
key-derivation calls.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open Match2769 (tree)
open ShrincsGolfCandidate.S2795.Sheet (FS)
open ShrincsGolfCandidate.CodeW (words_spec)

/-- The cached opening of layer 3 takes at most seven steps per chain. -/
def opC : Nat := htL 3 * 7
/-- Upper bound for the sibling leaf, with the coefficients of its group. -/
def sibC (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 1 + dblN l + 13
/-- Leaves of a tree without the sibling leaf. -/
def lvsC (l : Nat) : Nat := tree l - (htN l - 2) - sibC l

/-! ### Compressions -/

/-- One leaf. -/
def leafC (l : Nat) : Nat := htL l * (htW l - 1) + 1 + dblN l

theorem cost_leaf (h : Hash) (l tree lf : Nat) (co ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafM l tree lf co ds) = leafC l := cost_htLeafD h l tree lf co ds hd

theorem grp_sum {l lf g C : Nat} (hlf : lf < htN l) :
    (∑ j ∈ Finset.range (grpLeaves l g), if lf = 12 * g + j then 0 else C) + (if lf / 12 = g then C else 0) = grpLeaves l g * C := by
  have e : (if lf / 12 = g then C else 0) = ∑ j ∈ Finset.range (grpLeaves l g), if lf = 12 * g + j then C else 0 := by
    by_cases hg : lf / 12 = g
    · rw [if_pos hg, Finset.sum_eq_single (lf % 12), if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; rw [Finset.mem_range, grpLeaves] at h; omega
    · rw [if_neg hg, Finset.sum_eq_zero]
      intro j hj; rw [Finset.mem_range, grpLeaves] at hj; rw [if_neg (by omega)]
  rw [e, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => C) fun j _ => by split_ifs <;> omega, Finset.sum_const, Finset.card_range,
    smul_eq_mul]

theorem cost_leaves (h : Hash) (seed : BitVec 128) (l tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeavesM seed l tree (some p) ds) + (grpCalls l (p.lf / 12) + leafC l) =
      ∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l) := by
  have e : grpCalls l (p.lf / 12) + leafC l = ∑ g ∈ Finset.range (nGrps l), if p.lf / 12 = g then grpCalls l g + leafC l else 0 := by
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by unfold nGrps; omega))]
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero, e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, ← grp_sum (g := g) (C := leafC l) hp]
  have e2 : ∀ co, compBlocks h (seqM (fun j => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) =
      ∑ j ∈ Finset.range (grpLeaves l g), if p.lf = 12 * g + j then 0 else leafC l := by
    intro co
    rw [compBlocks_seqM]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.zero_add]
    split_ifs
    · rfl
    · exact cost_leaf h l tree _ co ds hd
  dsimp only
  by_cases hg : p.lf / 12 = g
  · rw [if_pos hg, if_pos hg, if_pos hg, compBlocks_bind, compBlocks_pure, e2]; omega
  · rw [if_neg hg, if_neg hg, if_neg hg, compBlocks_bind, cost_coefs, e2]; omega

theorem tree_nums : ∀ l < 3, (∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l)) = sibC l + lvsC l ∧ sibC l = 13 + leafC l := by decide +kernel

/-- The final group can be short. Its discount is transferred to the remaining leaves. -/
def sibCostAt (l lf : Nat) : Nat := sibC l - (13 - grpCalls l (lf / 12))
def lvsCostAt (l lf : Nat) : Nat := lvsC l + (13 - grpCalls l (lf / 12))

theorem split_cost {l : Nat} (hl : l < 3) (lf : Nat) :
    sibCostAt l lf + lvsCostAt l lf = sibC l + lvsC l := by
  have := (tree_nums l hl).2
  unfold sibCostAt lvsCostAt
  omega

/-- The other leaves of a tree, after the sibling leaf. -/
theorem cost_rest (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 3) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l)
    (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) : compBlocks h (htLeavesM seed l tree (some p) ds) = lvsCostAt l p.lf := by
  obtain ⟨n1, n2⟩ := tree_nums l hl
  have h1 := cost_leaves h seed l tree p ds hp hd
  unfold lvsCostAt
  have : grpCalls l (p.lf / 12) ≤ 13 := by unfold grpCalls grpLeaves; omega
  omega

/-- Sibling leaf with the coefficients of its group. -/
theorem cost_sib (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 3) (tree : Nat) {lf : Nat} (hlf : lf < htN l) (lf' : Nat) :
    compBlocks h (do let co ← coefsM seed l tree (lf / 12); let x ← htLeafM l tree lf' co []; pure (co, x.1)) = sibCostAt l lf := by
  rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_coefs, cost_leaf _ _ _ _ _ _ (by simp), sibCostAt, (tree_nums l hl).2, Nat.add_zero]
  have : grpCalls l (lf / 12) ≤ 13 := by unfold grpCalls grpLeaves; omega
  omega

theorem cost_open (h : Hash) (lf : Nat) (s : Sparse.Slots) (ds : List Nat) :
    compBlocks h (Sparse.openM lf s ds) ≤ opC := Sparse.cost_openM h lf s ds

theorem dig_le (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) : (c.digits r).getD d 0 ≤ cap r d := by
  obtain ⟨-, -, h⟩ := words_spec r hr _ (digits_mem c hr)
  by_cases hd : d < (c.digits r).length
  · exact h d hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem cost_save (h : Hash) (pos r ow d idx e : Nat) (nd : Node) (he : e ≤ cap r d) : compBlocks h (ftsChainSaveM pos r ow d idx e nd) = cap r d := by
  rw [ftsChainSaveM]; simp only [compBlocks_bind, compBlocks_pure, cost_ftsChain]; omega

/-- A shared group asks only the five raw lanes. -/
theorem cost_ftsGroup (h : Hash) (pos r t : Nat) (tp : Node × Node) :
    compBlocks h (ftsGroupM pos r t tp) = if smMasked r t then 5 else 8 := by
  unfold ftsGroupM
  split_ifs <;> simp only [compBlocks_bind, compBlocks_seqM, compBlocks_hQuery,
    blocks_wireBgsMerge, compBlocks_pure, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_one, Nat.add_zero]

/-- Merge calls made once per row, before visiting the owners. -/
def mgC (r : Nat) : Nat :=
  if 2 ≤ r ∧ r < 14 then 8 * 512 - 3 * ((List.range 512).filter (smMasked r)).length else 0

private theorem group_sum (p : Nat → Bool) (n : Nat) :
    (∑ t ∈ Finset.range n, if p t then 5 else 8) +
      3 * ((List.range n).filter p).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append,
      ← List.countP_eq_length_filter (p := p) (l := [n]), List.countP_singleton]
    split_ifs <;> omega

theorem cost_ftsMergeRow (h : Hash) (pos r : Nat) (tops : List (Node × Node)) :
    compBlocks h (ftsMergeRowM pos r tops) = mgC r := by
  unfold ftsMergeRowM mgC
  split_ifs
  · simp only [compBlocks_seqM, Nat.zero_add, cost_ftsGroup]
    exact Nat.eq_sub_of_add_eq (group_sum (smMasked r) 512)
  · exact compBlocks_pure _ _

theorem mgC_values : (List.range 12).map (fun i => mgC (i + 2)) =
    [3046, 2776, 2560, 2560, 3046, 2776, 2560, 2560, 3046, 2776, 2560, 2560] := by
  calc
    _ = ((List.range 12).map fun i =>
        ((List.range 512).filter (smMasked (i + 2))).length).map (fun m => 8 * 512 - 3 * m) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [mgC, if_pos (by omega)]
      rfl
    _ = _ := by rw [smMasked_counts]; rfl

/-- In a middle round all owner leaves are lookups in the merge row. -/
def lvC (r : Nat) : Nat :=
  if r = 14 then 2 + 4 * cap 14 2 else if 2 ≤ r then 0 else 2 ^ roundL r

theorem cost_ftsLeaves (h : Hash) (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) (he : r = 14 → e ≤ cap 14 2) :
    compBlocks h (ftsLeavesM seed pos r ow tops mg e) = lvC r := by
  unfold ftsLeavesM lvC
  split_ifs with hr
  · simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireBgsPrf, compBlocks_seqM, cost_save _ _ _ _ _ _ _ _ (he hr), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega
  · exact compBlocks_pure _ _
  · simp only [compBlocks_seqM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerge, compBlocks_pure, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    omega

def clC (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if d = 0 then 0 else 2 ^ d) + clC r d

theorem cost_climb (h : Hash) (pos r ow lf : Nat) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap r d) :
    ∀ n cur, compBlocks h (ftsClimbM pos r ow lf ds n cur) = clC r n
  | 0, _ => rfl
  | d + 1, cur => by
    have e : ∀ {α : Type} (k : List Node → OracleComp HashSpec α) (C : Nat) (_ : ∀ x, compBlocks h (k x) = C) (ends : List Node),
        compBlocks h (if d = 0 then (do let nxt ← pure ends; k nxt)
          else do let nxt ← seqM (fun p => ftsNodeM pos r ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0; k nxt) =
          (if d = 0 then 0 else 2 ^ d) + C := by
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

theorem cost_owner (h : Hash) (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap r d) : compBlocks h (ftsOwnerM seed pos r tops mg lf ds ow) = owC r := by
  rw [ftsOwnerM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_ftsLeaves _ _ _ _ _ _ _ _ (fun e => by subst e; exact hd 2),
    cost_climb _ _ _ _ _ _ hd, owC, Nat.add_zero]

theorem cost_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (ftsRoundsM seed gd n tops) =
      ∑ r ∈ Finset.range n, (mgC r + nOwners gd.pos.U r * owC r)
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [ftsRoundsM, compBlocks_bind, cost_ftsMergeRow, compBlocks_bind, compBlocks_seqM,
      Finset.sum_congr rfl fun j _ => cost_owner h seed gd.pos.nat r tops _ _ _ (0 + j) (dig_le gd.ch hr),
      Finset.sum_const, Finset.card_range, smul_eq_mul, compBlocks_bind, compBlocks_pure,
      cost_rounds h seed gd r (by omega), Finset.sum_range_succ]
    omega

/-- The few-time rounds of a position, without the `2 ^ uLog` owner roots and the nodes above them. -/
def rdC (s : Nat) : Nat := ∑ r ∈ Finset.range 15, (mgC r + nOwners (2 ^ (4 + s)) r * owC r)

theorem cost_allRounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (ftsRoundsM seed gd ROUNDS []) = rdC gd.pos.sh := cost_rounds h seed gd 15 le_rfl []

/-- Before sharing, each owner paid for all its leaves. -/
def lvCOld (r : Nat) : Nat := if r = 14 then 2 + 4 * cap 14 2 else 2 ^ roundL r
def owCOld (r : Nat) : Nat := lvCOld r + clC r (roundL r)
def rdCOld (s : Nat) : Nat := ∑ r ∈ Finset.range 15, nOwners (2 ^ (4 + s)) r * owCOld r

theorem mgC_total : ∑ r ∈ Finset.range 15, mgC r = 32826 := by
  have asList (n : Nat) : ∑ r ∈ Finset.range n, mgC r = ((List.range n).map mgC).sum := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
  rw [asList, show List.range 15 = [0, 1] ++ (List.range 12).map (· + 2) ++ [14] from rfl,
    List.map_append, List.map_append, List.map_map, Function.comp_def, mgC_values]
  rfl

theorem rdC_shared : ∀ s < 3, rdC s + 16326 = rdCOld s := by
  intro s hs
  rw [rdC, Finset.sum_add_distrib, mgC_total]
  interval_cases s <;> decide +kernel

/-- The old sheet with the exact saving deducted once per build. -/
theorem fts_nums_shared : ∀ s < 3, rdC s + (2 * 2 ^ (4 + s) - 2) ≤ FS (2 ^ (4 + s)) - 16326 + 1 ∧
    FS (2 ^ (4 + s)) ≤ FS 64 := by
  have old : ∀ s < 3, rdCOld s + (2 * 2 ^ (4 + s) - 2) ≤ FS (2 ^ (4 + s)) + 1 ∧
      FS (2 ^ (4 + s)) ≤ FS 64 := by decide +kernel
  intro s hs
  obtain ⟨hb, hm⟩ := old s hs
  have := rdC_shared s hs
  exact ⟨by omega, hm⟩

/-- `FS` counts every node of the top but the root once. -/
theorem fts_nums : ∀ s < 3, rdC s + (2 * 2 ^ (4 + s) - 2) ≤ FS (2 ^ (4 + s)) + 1 ∧ FS (2 ^ (4 + s)) ≤ FS 64 := by
  intro s hs
  obtain ⟨hb, hm⟩ := fts_nums_shared s hs
  exact ⟨by omega, hm⟩

theorem sh_lt (p : HTPos) : p.sh < 3 := by unfold HTPos.sh shallow; split_ifs <;> omega

/-! ### Address of a call -/

def hd (q : Query) : Nat := (unpackWord q.2 0).toNat
/-- Tag, kind and layer; the height field; the second address word. -/
def tkl (q : Query) : Nat := hd q % 2 ^ 16
def dep (q : Query) : Nat := hd q / 2 ^ 28 % 32
def wd1 (q : Query) : Nat := (unpackWord q.2 1).toNat

theorem hdr_toNat (t k l i j s m : Nat) : (packHdr0 t k l i j s m).toNat =
    t % 256 + k % 16 * 2 ^ 8 + l % 16 * 2 ^ 12 + i % 4096 * 2 ^ 16 + j % 32 * 2 ^ 28 + s % 128 * 2 ^ 33 + m % 2 ^ 24 * 2 ^ 40 := by
  rw [packHdr0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega

theorem adr_circ (b : Nat) (hb : 1 ≤ b) (k l w i j s : Nat) (ns : List Node) : tkl (wireCircuit b hb k l w i j s ns) = k % 16 * 2 ^ 8 + l % 16 * 2 ^ 12 ∧
    dep (wireCircuit b hb k l w i j s ns) = j % 32 ∧ wd1 (wireCircuit b hb k l w i j s ns) = w % 2 ^ 64 := by
  unfold tkl dep wd1 hd wireCircuit
  rw [query_word b hb _ (by omega : 0 < 8 * b), query_word b hb _ (by omega : 1 < 8 * b), if_pos rfl, if_neg (by decide), if_pos rfl, hdr_toNat, BitVec.toNat_ofNat]
  have : TAG_CIRCUIT = 0 := rfl
  rw [this]
  omega

theorem tag_hd (q : Query) : queryTag q = tkl q % 256 := by
  unfold queryTag tkl hd unpackWord
  simp only [BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero]
  omega

/-- Calls of the searches: in the tree `tr` of layer `l`, and in the few-time top of position `pos`. -/
def TQ (l tr : Nat) (q : Query) : Prop := tkl q = 2 * 2 ^ 8 + l * 2 ^ 12 ∧ wd1 q = tr
def FQ (pos : Nat) (q : Query) : Prop := (tkl q = 5 * 2 ^ 8 ∧ dep q = 0 ∨ tkl q = 6 * 2 ^ 8) ∧ wd1 q % 2 ^ 40 = pos
/-- All other circuit and key-derivation calls. -/
def Plain (q : Query) : Prop := queryTag q < 2 ∧ tkl q % 2 ^ 12 ≠ 2 * 2 ^ 8 ∧ tkl q % 2 ^ 12 ≠ 6 * 2 ^ 8 ∧ ¬ (tkl q = 5 * 2 ^ 8 ∧ dep q = 0)

theorem tq_HN {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (i k n : Nat) (a b : Node) : TQ l tree (wireHN l tree i k n a b) := by
  obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_H_HT l tree i k n [a, b]
  refine ⟨h1.trans ?_, h3.trans (Nat.mod_eq_of_lt ht)⟩
  rw [Nat.mod_eq_of_lt (by omega : l < 16)]; rfl
theorem tq_ask {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List Node) (k i n : Nat) (a b : Node) : TQ l tree ((htCtx l tree nds).ask k i n a b) :=
  tq_HN hl ht _ _ _ _ _
theorem fq_ask {pos : Nat} (hp : pos < 2 ^ 40) (tops : List (Node × Node)) (k i n : Nat) (a b : Node) : FQ pos ((ftsCtx pos tops).ask k i n a b) := by
  have hw : ∀ o, bgsWord1 pos 0 o % 2 ^ 64 % 2 ^ 40 = pos := fun o => by unfold bgsWord1; omega
  unfold ftsCtx; dsimp only; split_ifs
  · obtain ⟨h1, h2, h3⟩ := adr_circ 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 i) n 0 0 [a, b]
    exact ⟨.inl ⟨h1, h2⟩, (congrArg (· % 2 ^ 40) h3).trans (hw i)⟩
  · obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) i (k - 1) 0 [a, b]
    exact ⟨.inr h1, (congrArg (· % 2 ^ 40) h3).trans (hw 0)⟩

theorem not_plain_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : ¬ Plain q := fun hp => hp.2.1 (by rw [h.1]; omega)
theorem not_plain_FQ {pos : Nat} {q : Query} (h : FQ pos q) : ¬ Plain q := fun hp => by
  rcases h.1 with h | h
  · exact hp.2.2.2 h
  · exact hp.2.2.1 (by omega)
theorem not_TQ_FQ {l tr pos : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) (h' : FQ pos q) : False := by
  have := h.1; rcases h'.1 with ⟨e, -⟩ | e <;> omega
theorem tag_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : queryTag q = 0 := by rw [tag_hd, h.1]; omega
theorem tag_FQ {pos : Nat} {q : Query} (h : FQ pos q) : queryTag q = 0 := by rw [tag_hd]; rcases h.1 with ⟨e, -⟩ | e <;> omega

/-! ### Calls of the parts -/

theorem pl_seq {α : Type} {P : Query → Prop} {f : Nat → OracleComp HashSpec α} (hf : ∀ i, OnlyQueries P (f i)) : ∀ n i, OnlyQueries P (seqM f n i)
  | 0, _ => trivial
  | n + 1, i => onlyQueries_bind (hf i) fun _ => onlyQueries_bind (pl_seq hf n (i + 1)) fun _ => onlyQueries_pure _ _

theorem pl_circ {b : Nat} {hb : 1 ≤ b} {k l w i j s : Nat} {ns : List Node} (h : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∧ 0 < j ∧ j < 32) :
    OnlyQueries Plain (hQuery (wireCircuit b hb k l w i j s ns)) := by
  obtain ⟨h1, h2, -⟩ := adr_circ b hb k l w i j s ns
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wireCircuit]; decide, ?_, ?_, ?_⟩ <;> rw [h1]
  · omega
  · omega
  · rw [h2]; omega
theorem pl_prf {b : Bool} {l w i j : Nat} {s : BitVec 128} : OnlyQueries Plain (hQuery (wirePrf b l w i j s)) := by
  have h : tkl (wirePrf b l w i j s) % 256 = 1 := (tag_hd _).symm.trans (queryTag_wirePrf _ _ _ _ _ _)
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wirePrf]; decide, ?_, ?_, ?_⟩ <;> omega

theorem pl_coefs (seed : BitVec 128) (l tree g : Nat) : OnlyQueries Plain (coefsM seed l tree g) :=
  onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _
theorem pl_htChain (l tree lf ch : Nat) : ∀ n st nd, OnlyQueries Plain (htChainM l tree lf ch st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => pl_htChain l tree lf ch n _ _
theorem pl_foldChain (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, OnlyQueries Plain (Scheme.Fold.foldChainM l tree lf ch es st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => pl_foldChain l tree lf ch es n _ _
/-- The second call of a doubled leaf: kind `KIND_WOTS_LEAF + KIND_REP`. -/
theorem pl_leaf2 (l tree lf : Nat) (x : BitVec 256) : OnlyQueries Plain (hQuery (Scheme.Fold.wireLeaf2 l tree lf x)) := by
  have h1 : tkl (Scheme.Fold.wireLeaf2 l tree lf x) = 9 * 2 ^ 8 + l % 16 * 2 ^ 12 := by
    unfold tkl hd Scheme.Fold.wireLeaf2 S2795.Wire.wireRep
    rw [query_word 1 (by decide) _ (by decide : 0 < 8 * 1), if_pos rfl, hdr_toNat]
    have : TAG_CIRCUIT = 0 := rfl
    have hk : S2795.KIND_WOTS_LEAF + S2795.KIND_REP = 9 := rfl
    rw [this]; try simp only [hk]
    omega
  refine (onlyQueries_hQuery _ _).mpr ⟨by unfold Scheme.Fold.wireLeaf2; rw [S2795.Wire.queryTag_wireRep]; decide, ?_, ?_, ?_⟩ <;> rw [h1] <;> omega
theorem pl_leafFin (l tree lf : Nat) (a : BitVec 256) : OnlyQueries Plain (Scheme.Fold.leafFinM l tree lf a) := by
  unfold Scheme.Fold.leafFinM; cases DBL l
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind (pl_leaf2 _ _ _ _) fun _ => onlyQueries_pure _ _
theorem pl_leaf (l tree lf : Nat) (co ds : List Nat) : OnlyQueries Plain (htLeafM l tree lf co ds) :=
  onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_foldChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_foldChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _)
      fun _ => onlyQueries_bind (pl_circ (.inr (.inl rfl))) fun _ => onlyQueries_bind (pl_leafFin _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaves (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (ds : List Nat) : OnlyQueries Plain (htLeavesM seed l tree pre ds) := by
  refine onlyQueries_bind (pl_seq (fun g => ?_) _ _) fun _ => onlyQueries_pure _ _
  cases pre with
  | none => exact onlyQueries_bind (pl_coefs _ _ _ _) fun _ => pl_seq (fun _ => pl_leaf _ _ _ _ _) _ _
  | some p =>
    have e : ∀ co, OnlyQueries Plain (seqM (fun j => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) :=
      fun co => pl_seq (fun j => by split_ifs; exacts [onlyQueries_pure _ _, pl_leaf _ _ _ _ _]) _ _
    dsimp only
    split_ifs
    · exact onlyQueries_bind (onlyQueries_pure _ _) e
    · exact onlyQueries_bind (pl_coefs _ _ _ _) e

theorem pl_ftsChain (pos r ow d idx : Nat) : ∀ n st nd, OnlyQueries Plain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inr (.inr (.inl rfl)))) fun _ => pl_ftsChain pos r ow d idx n _ _
theorem pl_save (pos r ow d idx e : Nat) (nd : Node) : OnlyQueries Plain (ftsChainSaveM pos r ow d idx e nd) :=
  onlyQueries_bind (pl_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
theorem pl_climb (pos r ow lf : Nat) (ds : List Nat) : ∀ n ≤ 32, ∀ cur, OnlyQueries Plain (ftsClimbM pos r ow lf ds n cur)
  | 0, _, _ => trivial
  | d + 1, hn, cur => by
    refine onlyQueries_bind (pl_seq (fun _ => pl_save _ _ _ _ _ _ _) _ _) fun _ => ?_
    dsimp only
    split_ifs with h0
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ => onlyQueries_bind (pl_climb pos r ow lf ds d (by omega) _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_circ (.inr (.inr (.inr (.inr ⟨rfl, by omega, by omega⟩))))) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
        onlyQueries_bind (pl_climb pos r ow lf ds d (by omega) _) fun _ => onlyQueries_pure _ _
theorem roundL_le (r : Nat) : roundL r ≤ 32 := by unfold roundL; split_ifs <;> omega
/-- Every merge, including each raw lane used for synthesis, is a kind-4 circuit call. -/
theorem pl_merge {pos r ow lf : Nat} {a b : Node} :
    OnlyQueries Plain (hQuery (wireBgsMerge pos r ow lf a b)) :=
  pl_circ (.inr (.inr (.inr (.inl rfl))))

theorem pl_ftsGroup (pos r t : Nat) (tp : Node × Node) : OnlyQueries Plain (ftsGroupM pos r t tp) := by
  unfold ftsGroupM
  split_ifs
  · exact onlyQueries_bind (pl_seq (fun _ => pl_merge) _ _) fun _ => onlyQueries_pure _ _
  · exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _

theorem pl_ftsMergeRow (pos r : Nat) (tops : List (Node × Node)) :
    OnlyQueries Plain (ftsMergeRowM pos r tops) := by
  unfold ftsMergeRowM
  split_ifs
  · exact pl_seq (fun _ => pl_ftsGroup _ _ _ _) _ _
  · exact onlyQueries_pure _ _

theorem pl_ftsLeaves (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) : OnlyQueries Plain (ftsLeavesM seed pos r ow tops mg e) := by
  unfold ftsLeavesM
  split_ifs
  · exact onlyQueries_bind pl_prf fun _ => onlyQueries_bind pl_prf fun _ => pl_seq (fun _ => pl_save _ _ _ _ _ _ _) _ _
  · exact onlyQueries_pure _ _
  · exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _

theorem pl_owner (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (lf : Nat) (ds : List Nat) (ow : Nat) : OnlyQueries Plain (ftsOwnerM seed pos r tops mg lf ds ow) :=
  onlyQueries_bind (pl_ftsLeaves _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (pl_climb _ _ _ _ _ _ (roundL_le r) _) fun _ => onlyQueries_pure _ _

theorem pl_rounds (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, OnlyQueries Plain (ftsRoundsM seed gd n tops)
  | 0, _ => trivial
  | n + 1, _ => onlyQueries_bind (pl_ftsMergeRow _ _ _) fun _ =>
      onlyQueries_bind (pl_seq (fun _ => pl_owner _ _ _ _ _ _ _ _) _ _) fun _ =>
        onlyQueries_bind (pl_rounds seed gd n _) fun _ => onlyQueries_pure _ _

/-- The few-time search addresses stay fresh throughout the round computations. -/
theorem not_fq_merge (p pos r ow lf : Nat) (a b : Node) : ¬ FQ p (wireBgsMerge pos r ow lf a b) :=
  fun h => not_plain_FQ h ((onlyQueries_hQuery _ _).mp pl_merge)

theorem pl_not_fq {α : Type} {oa : OracleComp HashSpec α} (p : Nat) (h : OnlyQueries Plain oa) :
    OnlyQueries (fun q => ¬ FQ p q) oa :=
  onlyQueries_mono (fun _ hq hf => not_plain_FQ hf hq) h

theorem not_fq_ftsGroup (p pos r t : Nat) (tp : Node × Node) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsGroupM pos r t tp) :=
  pl_not_fq p (pl_ftsGroup _ _ _ _)

theorem not_fq_ftsMergeRow (p pos r : Nat) (tops : List (Node × Node)) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsMergeRowM pos r tops) :=
  pl_not_fq p (pl_ftsMergeRow _ _ _)

theorem not_fq_ftsLeaves (p : Nat) (seed : BitVec 128) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsLeavesM seed pos r ow tops mg e) :=
  pl_not_fq p (pl_ftsLeaves _ _ _ _ _ _ _)

theorem not_fq_owner (p : Nat) (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsOwnerM seed pos r tops mg lf ds ow) :=
  pl_not_fq p (pl_owner _ _ _ _ _ _ _ _)

theorem not_fq_rounds (p : Nat) (seed : BitVec 128) (gd : GoodDigest) (n : Nat) (tops : List (Node × Node)) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsRoundsM seed gd n tops) :=
  pl_not_fq p (pl_rounds _ _ _ _)

theorem only_fill {P : Query → Prop} {b : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} (hl : ∀ s, OnlyQueries P (nl s))
    (hr : ∀ s, OnlyQueries P (nr s)) : ∀ fuel H, OnlyQueries P (fillM b nl nr fuel H)
  | 0, _ => trivial
  | fuel + 1, H => by
    rw [fillM]
    split_ifs
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (hl _) fun y => ?_
      obtain ⟨_ | x, l'⟩ := y
      · exact onlyQueries_pure _ _
      · exact only_fill hl hr fuel _
    · refine onlyQueries_bind (hr _) fun y => ?_
      obtain ⟨_ | x, r'⟩ := y
      · exact onlyQueries_pure _ _
      · exact only_fill hl hr fuel _

theorem only_next {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) : ∀ t k i s, OnlyQueries P (nextM c t k i s) := by
  intro t
  induction t with
  | tip r => 
    intro k i s
    cases s with
    | tip seen =>
      rw [nextM]; split_ifs
      · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s
    cases s with
    | tip seen => exact onlyQueries_pure _ _
    | join seen l r xs ys q =>
      rw [nextM]; split_ifs
      · refine onlyQueries_bind (only_fill (il _ _) (ir _ _) _ _) fun y => ?_
        obtain ⟨ok, H⟩ := y
        dsimp only
        split
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => onlyQueries_pure _ _
        · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _

theorem only_forL {P : Query → Prop} {α β : Type} {f : α → OracleComp HashSpec β} (hf : ∀ a, OnlyQueries P (f a)) : ∀ as, OnlyQueries P (forL f as)
  | [] => trivial
  | a :: as => onlyQueries_bind (hf a) fun _ => onlyQueries_bind (only_forL hf as) fun _ => onlyQueries_pure _ _

theorem only_add {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (k i : Nat) : ∀ ps m, OnlyQueries P (addM c k i ps m)
  | [], _ => onlyQueries_pure _ _
  | p :: ps, m => by
    rw [addM]; split_ifs
    · exact only_add hc k i ps m
    · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => only_add hc k i ps _

theorem only_batch {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) : ∀ t k i s, OnlyQueries P (batchM c t k i s) := by
  intro t
  induction t with
  | tip r =>
    intro k i s
    cases s with
    | tip seen =>
      exact onlyQueries_bind (only_forL (fun _ => onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => onlyQueries_pure _ _) _) fun _ => onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s
    cases s with
    | tip seen => exact onlyQueries_pure _ _
    | join seen l r xs ys q =>
      exact onlyQueries_bind (il _ _ _) fun _ => onlyQueries_bind (ir _ _ _) fun _ => onlyQueries_bind (only_add hc _ _ _ _) fun _ => onlyQueries_pure _ _

theorem only_search {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (t : Tr) (k : Nat) : OnlyQueries P (searchM c t k) := by
  cases t with
  | tip r => exact onlyQueries_pure _ _
  | join b n tl tr =>
    refine onlyQueries_bind (only_fill (only_next hc _ _ _) (only_next hc _ _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batch hc _ _ _ _) fun _ => onlyQueries_bind (only_batch hc _ _ _ _) fun _ => onlyQueries_pure _ _

theorem only_last {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (A : Judge) (k : Nat) : ∀ ps j, OnlyQueries P (lastM c A k j ps)
  | [], _ => onlyQueries_pure _ _
  | p :: ps, j => by
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => ?_
    split_ifs
    · exact onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
    · exact only_last hc A k ps _

theorem only_try {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (A : Judge) {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))}
    (hr : ∀ j H, OnlyQueries P (rest j H)) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ n j H, OnlyQueries P (tryM c A rest b tl tr k n j H)
  | 0, _, _ => onlyQueries_pure _ _
  | n + 1, j, H => by
    refine onlyQueries_bind (only_fill (only_next hc _ _ _) (only_next hc _ _ _) _ _) fun x => ?_
    split
    · exact hr _ _
    · refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => ?_
      split_ifs
      · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
      · exact only_try hc A hr b tl tr k n _ _

/-- The joint search asks only calls of its context. -/
theorem only_full {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (A : Judge) (t : Tr) (k : Nat) : OnlyQueries P (fullU c A t k) := by
  cases t with
  | tip r => exact onlyQueries_pure _ _
  | join b n tl tr =>
    refine only_try hc A (fun j H => ?_) b tl tr k n _ _
    unfold restU
    split_ifs
    exacts [onlyQueries_bind (only_batch hc _ _ _ _) fun _ => onlyQueries_bind (only_batch hc _ _ _ _) fun _ => only_last hc A k _ _, onlyQueries_pure _ _]

end ShrincsGolfCandidate.S2769.BudU
