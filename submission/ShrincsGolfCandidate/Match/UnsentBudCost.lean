import ShrincsGolfCandidate.Match.Next60Num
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
open ShrincsGolfCandidate.CodeW (words_spec)

/-- The cached opening of layer 3 takes at most seven steps per chain. -/
def opC : Nat := htL 3 * 7

def leafC (l : Nat) : Nat := htL l * (htW l - 1)
def sibC (l : Nat) : Nat := leafC l + 13

theorem tree_nums : ∀ l < 4, (∑ g ∈ Finset.range (nGrps l),
    (grpCalls l g + grpLeaves l g * leafC l)) = tree l := by decide +kernel

theorem cost_leaves (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (tr : Nat) (active : Option Nat) : compBlocks h (htLeavesM seed l tr active) = tree l :=
  (cost_htLeaves _ _ _ _ _).trans (tree_nums l hl)

/-- A cache hit replays the coefficient group and a single saved leaf. -/
theorem cost_sib (h : Hash) (seed : BitVec 128) (l tr lf : Nat) (co : List Nat) :
    compBlocks h (coefsM seed l tr (lf / 12)) + compBlocks h (htLeafM l tr lf co true) ≤ sibC l := by
  rw [cost_coefs, cost_htLeaf]
  unfold sibC leafC grpCalls grpLeaves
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
    compBlocks h (ftsGroupM pos r t tp) = if smMasked r (t % 512) then 5 else 8 := by
  unfold ftsGroupM
  split_ifs <;> simp only [map_eq_bind_pure_comp, Function.comp_apply, compBlocks_bind, compBlocks_seqM, compBlocks_hQuery,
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


def rowC (U r : Nat) : Nat := if r = 1 then 10 * nOwners U r else mgC r

theorem cost_ftsMergeRow (h : Hash) (pos U r : Nat) (tops : List (Node × Node)) :
    compBlocks h (ftsMergeRowM pos U r tops) = rowC U r := by
  simp only [ftsMergeRowM, compBlocks_seqM, Nat.zero_add, cost_ftsGroup]
  unfold rowC smGroups mgC
  by_cases h1 : r = 1
  · subst r
    simp [smMasked]
    omega
  rw [if_neg h1, if_neg h1]
  split_ifs
  · refine Eq.trans (Finset.sum_congr rfl ?_) (Nat.eq_sub_of_add_eq (group_sum (smMasked r) 512))
    intro t ht
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
  · simp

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


def lvC (r : Nat) : Nat := if r = 14 then 4 * cap 14 2 else if 1 ≤ r then 0 else 2 ^ roundL r

theorem cost_ftsLeaves (h : Hash) (seed : List Node) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) (he : r = 14 → e ≤ cap 14 2) :
    compBlocks h (ftsLeavesM seed pos r ow tops mg e) = lvC r := by
  unfold ftsLeavesM lvC
  split_ifs with hr
  · simp only [compBlocks_seqM, cost_save _ _ _ _ _ _ _ _ (he hr), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  · exact compBlocks_pure _ _
  · simp only [compBlocks_seqM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerge, compBlocks_pure,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero, Nat.mul_one]

def clC (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if d = 0 ∨ (r = 0 ∧ d = 2) then 0 else 2 ^ d + clC r d)

theorem cost_climb (h : Hash) (pos r ow lf : Nat) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap r d) :
    ∀ n cur, compBlocks h (ftsClimbM pos r ow lf ds n cur) = clC r n
  | 0, _ => rfl
  | d + 1, cur => by
    rw [ftsClimbM, clC, compBlocks_bind, compBlocks_seqM]
    dsimp only
    split_ifs <;> simp only [compBlocks_bind, compBlocks_seqM, compBlocks_pure, cost_ftsNode,
      cost_save _ _ _ _ _ _ _ _ (hd d), Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_one, Nat.add_zero, cost_climb h pos r ow lf ds hd d]

def owC (r : Nat) : Nat := lvC r + clC r (roundL r)

theorem cost_owner (h : Hash) (seed : List Node) (pos r : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat)
    (hd : ∀ d, ds.getD d 0 ≤ cap r d) : compBlocks h (ftsOwnerM seed pos r tops mg lf ds ow) = owC r := by
  rw [ftsOwnerM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_ftsLeaves _ _ _ _ _ _ _ _ (fun e => by subst e; exact hd 2),
    cost_climb _ _ _ _ _ _ hd, owC, Nat.add_zero]


theorem cost_seeds (h : Hash) (seed : BitVec 128) (pos r : Nat) :
    compBlocks h (if r = 14 then ftsSeedsM seed pos else pure []) = if r = 14 then D_CALLS else 0 := by
  split_ifs <;> simp only [ftsSeedsM, compBlocks_bind, compBlocks_pure, compBlocks_seqM,
    compBlocks_hQuery, blocks_wireBgsPrf, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_one, Nat.add_zero]

def roundC (U r : Nat) : Nat :=
  (if r = 14 then D_CALLS else 0) + rowC U r + nOwners U r * owC r

private theorem branch_seed {α : Type} (r : Nat) (xs : OracleComp HashSpec (List Node))
    (f : List Node → OracleComp HashSpec α) :
    (if r = 14 then xs >>= f else pure [] >>= f) = ((if r = 14 then xs else pure []) >>= f) := by
  split <;> rfl

theorem cost_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (ftsRoundsM seed gd n tops) = ∑ r ∈ Finset.range n, roundC gd.pos.U r
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [ftsRoundsM, branch_seed, compBlocks_bind, cost_seeds, compBlocks_bind, cost_ftsMergeRow,
      compBlocks_bind, compBlocks_seqM,
      Finset.sum_congr rfl fun j _ => cost_owner h _ gd.pos.nat r tops _ _ _ (0 + j) (dig_le gd.ch hr),
      Finset.sum_const, Finset.card_range, smul_eq_mul, compBlocks_bind, compBlocks_pure,
      cost_rounds h seed gd r (by omega), Finset.sum_range_succ, roundC]
    omega

def rdC (s : Nat) : Nat := ∑ r ∈ Finset.range 15, roundC (2 ^ (4 + s)) r

theorem cost_allRounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (ftsRoundsM seed gd ROUNDS []) = rdC gd.pos.sh := cost_rounds h seed gd 15 le_rfl []
theorem mgC_total : ∑ r ∈ Finset.range 15, mgC r = 32826 := by
  have asList (n : Nat) : ∑ r ∈ Finset.range n, mgC r = ((List.range n).map mgC).sum := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
  rw [asList, show List.range 15 = [0, 1] ++ (List.range 12).map (· + 2) ++ [14] from rfl,
    List.map_append, List.map_append, List.map_map, Function.comp_def, mgC_values]
  rfl

theorem savings : 512 * 2 - D_CALLS = 961 ∧
    ∀ s < 3, 16 * nOwners (2 ^ (4+s)) 1 - rowC (2 ^ (4+s)) 1 = [1536,3072,3072].getD s 0 :=
  by decide +kernel

theorem fts_nums : ∀ s < 3, rdC s = Next60.FS (2 ^ (4 + s)) := by
  have aux (s : Nat) : rdC s = 32826 + ∑ r ∈ Finset.range 15,
      ((if r = 14 then D_CALLS else 0) + (if r = 1 then 10 * nOwners (2 ^ (4+s)) r else 0) +
        nOwners (2 ^ (4+s)) r * owC r) := by
    rw [rdC, ← mgC_total, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold roundC rowC
    by_cases hr : r = 1
    · subst r
      rw [show mgC 1 = 0 by decide]
      simp
    · rw [if_neg hr, if_neg hr]
      omega
  intro s hs
  rw [aux]
  interval_cases s <;> decide +kernel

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
def TQ (l tr : Nat) (q : Query) : Prop :=
  (tkl q = 2 * 2 ^ 8 + l * 2 ^ 12 ∨ tkl q = 2 ^ 8 + l * 2 ^ 12) ∧ wd1 q = tr
def FQ (pos : Nat) (q : Query) : Prop :=
  ((tkl q = 5 * 2 ^ 8 ∧ dep q ≤ 2 ∨ tkl q = 3 * 2 ^ 8 ∧ dep q ≤ 1) ∨ tkl q = 6 * 2 ^ 8) ∧ wd1 q % 2 ^ 40 = pos
def Plain (q : Query) : Prop := queryTag q < 2 ∧
  (tkl q % 2 ^ 12 ≠ 2 * 2 ^ 8 ∧ tkl q % 2 ^ 12 ≠ 2 ^ 8) ∧
  tkl q % 2 ^ 12 ≠ 6 * 2 ^ 8 ∧ ¬ (tkl q = 5 * 2 ^ 8 ∧ dep q ≤ 2 ∨ tkl q = 3 * 2 ^ 8 ∧ dep q ≤ 1)

theorem tq_HN {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (i k n : Nat) (a b : Node) : TQ l tree (wireHN l tree i k n a b) := by
  obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_H_HT l tree i k n [a, b]
  refine ⟨.inl (h1.trans ?_), h3.trans (Nat.mod_eq_of_lt ht)⟩
  rw [Nat.mod_eq_of_lt (by omega : l < 16)]; rfl

theorem tq_ask {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (nds : List (List Node))
    (k i n : Nat) (a b : Node) : TQ l tree ((htCtx l tree nds).ask k i n a b) := by
  simp only [htCtx]
  split
  · obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) 1 l tree (leafAtIdx l k i) 0 n (nds.getD (leafAtIdx l k i) [])
    refine ⟨.inr (h1.trans ?_), h3.trans (Nat.mod_eq_of_lt ht)⟩
    rw [Nat.mod_eq_of_lt (by omega : l < 16)]
    rfl
  · exact tq_HN hl ht _ _ _ _ _

theorem fq_ask {pos : Nat} (hp : pos < 2 ^ 40) (tops : List (Node × Node)) (ds : List Nat)
    (k i n : Nat) (a b : Node) : FQ pos ((ftsCtx pos tops ds).ask k i n a b) := by
  have hw : ∀ o, bgsWord1 pos 0 o % 2 ^ 64 % 2 ^ 40 = pos := fun o => by unfold bgsWord1; omega
  have hn (o j d s : Nat) (hd : d ≤ 2) :
      FQ pos (wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 o) j d s [a,b]) := by
    obtain ⟨h1, h2, h3⟩ := adr_circ 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 o) j d s [a,b]
    exact ⟨.inl (.inl ⟨h1, by rw [h2]; omega⟩), (congrArg (· % 2 ^ 40) h3).trans (hw o)⟩
  match k with
  | 0 => exact hn (i/4) (i%4) 2 n le_rfl
  | 1 => exact hn (i/2) (i%2) 1 0 (by decide)
  | 2 => exact hn i 0 0 0 (by decide)
  | k + 3 =>
    obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) i k 0 [a, b]
    exact ⟨.inr h1, (congrArg (· % 2 ^ 40) h3).trans (hw 0)⟩

theorem not_plain_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : ¬ Plain q := by
  intro hp
  have := hp.2.1
  rcases h.1 with h|h <;> omega
theorem not_plain_FQ {pos : Nat} {q : Query} (h : FQ pos q) : ¬ Plain q := fun hp => by
  rcases h.1 with h | h
  · exact hp.2.2.2 h
  · exact hp.2.2.1 (by omega)
theorem not_TQ_FQ {l tr pos : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) (h' : FQ pos q) : False := by
  rcases h.1 with a|a <;> rcases h'.1 with (⟨e, -⟩ | ⟨e, -⟩) | e <;> omega
theorem tag_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : queryTag q = 0 := by rw [tag_hd]; rcases h.1 with a|a <;> omega
theorem tag_FQ {pos : Nat} {q : Query} (h : FQ pos q) : queryTag q = 0 := by rw [tag_hd]; rcases h.1 with ⟨e, -⟩ | e <;> omega

/-! ### Calls of the parts -/

theorem pl_seq {α : Type} {P : Query → Prop} {f : Nat → OracleComp HashSpec α} (hf : ∀ i, OnlyQueries P (f i)) : ∀ n i, OnlyQueries P (seqM f n i)
  | 0, _ => trivial
  | n + 1, i => onlyQueries_bind (hf i) fun _ => onlyQueries_bind (pl_seq hf n (i + 1)) fun _ => onlyQueries_pure _ _

theorem pl_circ {b : Nat} {hb : 1 ≤ b} {k l w i j s : Nat} {ns : List Node} (h : k = 0 ∨ k = 3 ∧ (1 < j ∨ 0 < l ∧ l < 16) ∧ j < 32 ∨ k = 4 ∨ k = 5 ∧ (2 < j ∨ 0 < l ∧ l < 16) ∧ j < 32) :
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

theorem pl_trace (run : Scheme.Sparse.Run) (save : Bool) (hr : ∀ st x, OnlyQueries Plain (run st 1 x)) :
    ∀ n st x, OnlyQueries Plain (traceM run save n st x)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (hr _ _) fun _ =>
      onlyQueries_bind (pl_trace run save hr n _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaf (l tree lf : Nat) (co : List Nat) (save : Bool) :
    OnlyQueries Plain (htLeafM l tree lf co save) :=
  onlyQueries_bind (pl_seq (fun c => pl_trace (htChainM l tree lf c) save
    (pl_htChain l tree lf c 1) _ _ _) _ _) fun cs =>
  onlyQueries_bind (pl_seq (fun c => pl_trace (Fold.foldChainM l tree lf c (cs.map Prod.fst)) save
    (pl_foldChain l tree lf c _ 1) _ _ _) _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaves (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    OnlyQueries Plain (htLeavesM seed l tree active) :=
  onlyQueries_bind (pl_seq (fun g => onlyQueries_bind (pl_coefs seed l tree g) fun _ =>
    pl_seq (fun _ => pl_leaf _ _ _ _ _) _ _) _ _) fun _ => onlyQueries_pure _ _

theorem pl_ftsChain (pos r ow d idx : Nat) (hd : (1 < d ∨ 0 < r ∧ r < 16) ∧ d < 32) : ∀ n st nd, OnlyQueries Plain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inr (.inl ⟨rfl, hd⟩))) fun _ => pl_ftsChain pos r ow d idx hd n _ _
theorem pl_save (pos r ow d idx e : Nat) (nd : Node) (hd : (1 < d ∨ 0 < r ∧ r < 16) ∧ d < 32) : OnlyQueries Plain (ftsChainSaveM pos r ow d idx e nd) :=
  onlyQueries_bind (pl_ftsChain _ _ _ _ _ hd _ _ _) fun _ => onlyQueries_bind (pl_ftsChain _ _ _ _ _ hd _ _ _) fun _ => onlyQueries_pure _ _

/-- The guarded reads inside a quarter or half belong to that position.
Round zero stops at depth two before these queries start. -/
theorem fq_chain {pos : Nat} (hp : pos < 2 ^ 40) (ow d idx : Nat) (hd : d ≤ 1) :
    ∀ n st nd, OnlyQueries (FQ pos) (ftsChainM pos 0 ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, st, nd => by
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ?_) fun _ => fq_chain hp ow d idx hd n _ _
    obtain ⟨a,b,c⟩ := adr_circ 1 (by decide) 3 0 (bgsWord1 pos 0 ow) idx d st [nd]
    unfold wireBgsGuard
    refine ⟨.inl (.inr ⟨a, by rw [b]; omega⟩), ?_⟩
    rw [c]; unfold bgsWord1; omega

theorem fq_save {pos : Nat} (hp : pos < 2 ^ 40) (ow d idx e : Nat) (nd : Node) (hd : d ≤ 1) :
    OnlyQueries (FQ pos) (ftsChainSaveM pos 0 ow d idx e nd) :=
  onlyQueries_bind (fq_chain hp ow d idx hd _ _ _) fun _ =>
    onlyQueries_bind (fq_chain hp ow d idx hd _ _ _) fun _ => onlyQueries_pure _ _

theorem fq_finish {pos : Nat} (hp : pos < 2 ^ 40) (tops : List (Node × Node)) (ds : List Nat) (k i : Nat) (a : BitVec 256) :
    OnlyQueries (FQ pos) ((ftsCtx pos tops ds).finish k i a) := by
  match k with
  | 0 => exact fq_save hp _ _ _ _ _ (by decide)
  | 1 => exact fq_save hp _ _ _ _ _ (by decide)
  | k+2 => exact onlyQueries_pure _ _

theorem pl_climb (pos r ow lf : Nat) (ds : List Nat) (hr : r < 15) :
    ∀ n ≤ 32, (r = 0 → 3 ≤ n) → ∀ cur, OnlyQueries Plain (ftsClimbM pos r ow lf ds n cur)
  | 0, _, _, _ => trivial
  | d + 1, hn, hd, cur => by
    refine onlyQueries_bind (pl_seq (fun _ => pl_save _ _ _ d _ _ _ (by omega)) _ _) fun _ => ?_
    dsimp only
    split_ifs with h0
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (pl_seq (fun i => ?_) _ _) fun _ =>
        onlyQueries_bind (pl_climb pos r ow lf ds hr d (by omega) (by omega) _) fun _ => onlyQueries_pure _ _
      rw [ftsNodeM, if_neg (by omega)]
      exact onlyQueries_bind (pl_circ (.inr (.inr (.inr ⟨rfl, by omega, by omega⟩)))) fun _ => onlyQueries_pure _ _
theorem roundL_le (r : Nat) : roundL r ≤ 32 := by unfold roundL; split_ifs <;> omega
/-- Every merge, including each raw lane used for synthesis, is a kind-4 circuit call. -/
theorem pl_merge {pos r ow lf : Nat} {a b : Node} :
    OnlyQueries Plain (hQuery (wireBgsMerge pos r ow lf a b)) :=
  pl_circ (.inr (.inr (.inl rfl)))

theorem pl_ftsGroup (pos r t : Nat) (tp : Node × Node) : OnlyQueries Plain (ftsGroupM pos r t tp) := by
  unfold ftsGroupM
  split_ifs
  · exact onlyQueries_bind (pl_seq (fun _ => pl_merge) _ _) fun _ => onlyQueries_pure _ _
  · simp only [map_eq_bind_pure_comp]
    exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _


theorem pl_ftsMergeRow (pos U r : Nat) (tops : List (Node × Node)) :
    OnlyQueries Plain (ftsMergeRowM pos U r tops) :=
  pl_seq (fun _ => pl_ftsGroup _ _ _ _) _ _

theorem pl_ftsLeaves (seed : List Node) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) : OnlyQueries Plain (ftsLeavesM seed pos r ow tops mg e) := by
  unfold ftsLeavesM
  split_ifs
  · exact pl_seq (fun _ => pl_save _ _ _ 2 _ _ _ (by decide)) _ _
  · exact onlyQueries_pure _ _
  · exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _

theorem pl_owner (seed : List Node) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (lf : Nat) (ds : List Nat) (ow : Nat) (hr : r < 15) : OnlyQueries Plain (ftsOwnerM seed pos r tops mg lf ds ow) :=
  onlyQueries_bind (pl_ftsLeaves _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (pl_climb _ _ _ _ _ hr _ (roundL_le r) (by intro h; subst r; decide) _) fun _ => onlyQueries_pure _ _

theorem pl_rounds (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops, OnlyQueries Plain (ftsRoundsM seed gd n tops)
  | 0, _, _ => trivial
  | n + 1, hn, _ => by
    rw [ftsRoundsM, branch_seed]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_ftsMergeRow _ _ _ _) fun _ =>
      onlyQueries_bind (pl_seq (fun _ => pl_owner _ _ _ _ _ _ _ _ hn) _ _) fun _ =>
        onlyQueries_bind (pl_rounds seed gd n (by omega) _) fun _ => onlyQueries_pure _ _
    split
    · exact onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_pure _ _

/-- The few-time search addresses stay fresh throughout the round computations. -/
theorem not_fq_merge (p pos r ow lf : Nat) (a b : Node) : ¬ FQ p (wireBgsMerge pos r ow lf a b) :=
  fun h => not_plain_FQ h ((onlyQueries_hQuery _ _).mp pl_merge)

theorem pl_not_fq {α : Type} {oa : OracleComp HashSpec α} (p : Nat) (h : OnlyQueries Plain oa) :
    OnlyQueries (fun q => ¬ FQ p q) oa :=
  onlyQueries_mono (fun _ hq hf => not_plain_FQ hf hq) h


theorem not_fq_rounds (p : Nat) (seed : BitVec 128) (gd : GoodDigest) (n : Nat) (hn : n ≤ 15) (tops : List (Node × Node)) :
    OnlyQueries (fun q => ¬ FQ p q) (ftsRoundsM seed gd n tops) :=
  pl_not_fq p (pl_rounds _ _ _ hn _)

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

theorem only_next {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
    (hf : ∀ k i a, OnlyQueries P (c.finish k i a)) : ∀ t k i s, OnlyQueries P (nextM c t k i s) := by
  intro t
  induction t with
  | tip r => 
    intro k i s
    cases s with
    | tip seen =>
      rw [nextM]; split_ifs
      · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => onlyQueries_bind (hf _ _ a) fun _ => onlyQueries_pure _ _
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
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => onlyQueries_bind (hf _ _ a) fun _ => onlyQueries_pure _ _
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

theorem only_search {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
    (hf : ∀ k i a, OnlyQueries P (c.finish k i a)) (t : Tr) (k : Nat) : OnlyQueries P (searchM c t k) := by
  cases t with
  | tip r => exact onlyQueries_pure _ _
  | join b n tl tr =>
    refine onlyQueries_bind (only_fill (only_next hc hf _ _ _) (only_next hc hf _ _ _) _ _) fun y => ?_
    obtain ⟨ok, H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (only_batch hc _ _ _ _) fun _ => onlyQueries_bind (only_batch hc _ _ _ _) fun _ => onlyQueries_pure _ _

theorem only_try {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
    (hf : ∀ k i a, OnlyQueries P (c.finish k i a)) (A : Judge) {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))}
    (hr : ∀ j H, OnlyQueries P (rest j H)) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ n j H, OnlyQueries P (tryM c A rest b tl tr k n j H)
  | 0, _, _ => onlyQueries_pure _ _
  | n + 1, j, H => by
    refine onlyQueries_bind (only_fill (only_next hc hf _ _ _) (only_next hc hf _ _ _) _ _) fun x => ?_
    split
    · exact hr _ _
    · refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => ?_
      split_ifs
      · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
      · exact only_try hc hf A hr b tl tr k n _ _


/-- Context calls and their guard chains account for the complete lazy search. -/
theorem only_full {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
    (hf : ∀ k i a, OnlyQueries P (c.finish k i a)) (A : Judge) (t : Tr) (k : Nat) : OnlyQueries P (fullU c A t k) := by
  cases t with
  | tip r => exact onlyQueries_pure _ _
  | join b n tl tr =>
    refine only_try hc hf A (fun j H => ?_) b tl tr k n _ _
    exact onlyQueries_pure _ _

end ShrincsGolfCandidate.S2769.BudU
