-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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
open ShrincsGolfCandidate.CodeW (wordsAt_ok capAt digitsAt)

def opC : Nat := 0
def leafC := leafBlocks
def sibC (l : Nat) : Nat := leafC l + htCalls l

theorem tree_nums : ∀ l < 4, htCalls l + htN l * leafBlocks l = tree l := by
  intro l hl
  rw [leafBlocks_eq l hl]
  interval_cases l <;> decide

theorem cost_leaves (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4)
    (tr : Nat) (active : Option Nat) : compBlocks h (htLeavesM seed l tr active) = tree l :=
  (cost_htLeaves _ _ _ _ _).trans (tree_nums l hl)

/-- Recompute one polynomial and the one selected leaf on a hit. -/
theorem cost_sib (h : Hash) (seed : BitVec 128) (l tr lf : Nat) (co : List Nat) :
    compBlocks h (coefsM seed l tr) + compBlocks h (htLeafM l tr lf co true) ≤ sibC l := by
  rw [coef_blocks, cost_htLeaf, Nat.add_comm]
  exact le_rfl

theorem cost_open (h : Hash) (lf : Nat) (s : Sparse.Slots) (ds : List Nat) :
    compBlocks h (Sparse.openM lf s ds) ≤ opC := (Sparse.cost_openM h lf s ds).le

theorem dig_at (U ow : Nat) (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) :
    (digitsAt U ow r (c.wd ⟨r,hr⟩).val).getD d 0 ≤ capAt U ow r d := by
  obtain ⟨hn,h⟩ := wordsAt_ok U ow r hr
  have hk : (c.wd ⟨r,hr⟩).val < (CodeW.wordsAt U ow r).length := by
    rw [hn]; exact (c.wd ⟨r,hr⟩).isLt
  unfold digitsAt
  rw [← List.getElem_eq_getD (h := hk)]
  have he := (h _ (List.getElem_mem hk)).2.2
  by_cases hd : d < (CodeW.wordsAt U ow r)[(c.wd ⟨r,hr⟩).val].length
  · exact he d hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

theorem dig_le (c : Choice) {r : Nat} (hr : r < 15) (d : Nat) : (c.digits r).getD d 0 ≤ cap r d := by
  rw [CodeW.Choice.digits, dif_pos hr]
  by_cases e : r = 1
  · subst r; exact dig_at 16 128 c hr d
  · simpa only [digitsAt, CodeW.wordsAt, capAt, CodeW.capsAt, if_neg e, digitsOf, cap] using dig_at 16 128 c hr d

theorem cost_ftsChain (h : Hash) (pos r ow d idx : Nat) :
    ∀ n st nd, compBlocks h (ftsChainM pos r ow d idx st n nd) = n
  | 0, _, _ => rfl
  | n+1, st, nd => by
    rw [ftsChainM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsGuard, cost_ftsChain h pos r ow d idx n]
    omega

theorem cost_ftsNode (h : Hash) (pos r ow d idx n : Nat) (a b : Node) :
    compBlocks h (ftsNodeM pos r ow d idx n a b) = 1 := by
  rw [ftsNodeM, compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
  split <;> rfl

theorem cost_save (h : Hash) (U pos r ow d idx e : Nat) (nd : Node) (he : e ≤ capAt U ow r d) :
    compBlocks h (ftsChainSaveM U pos r ow d idx e nd) = capAt U ow r d := by
  rw [ftsChainSaveM]; simp only [compBlocks_bind, compBlocks_pure, cost_ftsChain]; omega

/-- Only masked octets use five reads. -/
theorem cost_ftsGroup (h : Hash) (U pos r t : Nat) (tp : Node × Node) :
    compBlocks h (ftsGroupM U pos r t tp) = if smMaskedAt U r (t % 512) then 5 else 8 := by
  unfold ftsGroupM
  split_ifs <;> simp only [map_eq_bind_pure_comp, Function.comp_apply, compBlocks_bind, compBlocks_seqM, compBlocks_hQuery,
    blocks_wireBgsMerge, compBlocks_pure, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Nat.mul_one, Nat.add_zero]

private theorem asList (f : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]

def rowC (U r : Nat) : Nat :=
  ((List.range (smGroups U r)).map fun t => if smMaskedAt U r (t % 512) then 5 else 8).sum

theorem cost_ftsMergeRow (h : Hash) (pos U r : Nat) (tops : List (Node × Node)) :
    compBlocks h (ftsMergeRowM pos U r tops) = rowC U r := by
  simp only [ftsMergeRowM, compBlocks_seqM, Nat.zero_add, cost_ftsGroup]
  exact asList _ _

def lvC (U ow r : Nat) : Nat := if r = 14 then 4 * capAt U ow 14 2 else if 1 ≤ r then 0 else 2 ^ roundL r

theorem cost_ftsLeaves (h : Hash) (U : Nat) (seed : List Node) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) (he : r = 14 → e ≤ capAt U ow 14 2) :
    compBlocks h (ftsLeavesM U seed pos r ow tops mg e) = lvC U ow r := by
  unfold ftsLeavesM lvC
  split_ifs with hr
  · simp only [compBlocks_seqM, cost_save _ _ _ _ _ _ _ _ _ (he hr), Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  · exact compBlocks_pure _ _
  · simp only [compBlocks_seqM, compBlocks_bind, compBlocks_hQuery, blocks_wireBgsMerge, compBlocks_pure,
      Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero, Nat.mul_one]

def clC (U ow r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * capAt U ow r d + (if d = 0 ∨ (r = 0 ∧ d = 3) then 0 else 2 ^ d + clC U ow r d)

theorem cost_climb (h : Hash) (U pos r ow lf : Nat) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ capAt U ow r d) :
    ∀ n cur, compBlocks h (ftsClimbM U pos r ow lf ds n cur) = clC U ow r n
  | 0, _ => rfl
  | d + 1, cur => by
    rw [ftsClimbM, clC, compBlocks_bind, compBlocks_seqM]
    dsimp only
    split_ifs <;> simp only [compBlocks_bind, compBlocks_seqM, compBlocks_pure, cost_ftsNode,
      cost_save _ _ _ _ _ _ _ _ _ (hd d), Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_one, Nat.add_zero, cost_climb h U pos r ow lf ds hd d]

def owC (U ow r : Nat) : Nat := lvC U ow r + clC U ow r (roundL r)

theorem cost_owner (h : Hash) (U : Nat) (seed : List Node) (pos r : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (lf : Nat) (ds : List Nat) (ow : Nat)
    (hd : ∀ d, ds.getD d 0 ≤ capAt U ow r d) : compBlocks h (ftsOwnerM U seed pos r tops mg lf ds ow) = owC U ow r := by
  rw [ftsOwnerM, compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_ftsLeaves _ _ _ _ _ _ _ _ _ (fun e => by subst e; exact hd 2),
    cost_climb _ _ _ _ _ _ _ hd, owC, Nat.add_zero]


theorem cost_seeds (h : Hash) (seed : BitVec 128) (pos r : Nat) :
    compBlocks h (if r = 14 then ftsSeedsM seed pos else pure []) = if r = 14 then D_CALLS else 0 := by
  split_ifs <;> simp only [ftsSeedsM, compBlocks_bind, compBlocks_pure, compBlocks_seqM,
    compBlocks_hQuery, blocks_wireBgsPrf, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.mul_one, Nat.add_zero]

def ownersC (U r : Nat) : Nat :=
  if r = 1 then ((List.range (nOwners U r)).map fun i => owC U i r).sum
  else nOwners U r * owC U 0 r

private theorem owners_eq (U r : Nat) :
    (∑ i ∈ Finset.range (nOwners U r), owC U i r) = ownersC U r := by
  unfold ownersC
  split
  · exact asList _ _
  · rename_i h
    have hc (i d : Nat) : clC U i r d = clC U 0 r d := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [clC, capAt, CodeW.capsAt, if_neg h, ih]
    have he (i : Nat) : owC U i r = owC U 0 r := by
      simp only [owC, lvC, hc i, capAt, CodeW.capsAt, if_neg (by decide : ¬ (14 : Nat) = 1)]
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const, Finset.card_range, smul_eq_mul]

def roundC (U r : Nat) : Nat :=
  (if r = 14 then D_CALLS else 0) + rowC U r + ownersC U r

private theorem branch_seed {α : Type} (r : Nat) (xs : OracleComp HashSpec (List Node))
    (f : List Node → OracleComp HashSpec α) :
    (if r = 14 then xs >>= f else pure [] >>= f) = ((if r = 14 then xs else pure []) >>= f) := by
  split <;> rfl

theorem cost_rounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (ftsRoundsM seed gd n tops) = ∑ r ∈ Finset.range n, roundC gd.pos.U r
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [ftsRoundsM, branch_seed, compBlocks_bind, cost_seeds, compBlocks_bind, cost_ftsMergeRow,
      compBlocks_bind, compBlocks_seqM]
    simp only [Nat.zero_add, dif_pos (show r < 15 by omega)]
    rw [Finset.sum_congr rfl fun j _ => cost_owner h gd.pos.U _ gd.pos.nat r tops _ _ _ j
        (dig_at gd.pos.U j gd.ch hr), owners_eq, compBlocks_bind, compBlocks_pure,
      cost_rounds h seed gd r (by omega), Finset.sum_range_succ, roundC]
    omega

def rdC (s : Nat) : Nat := ∑ r ∈ Finset.range 15, roundC (2 ^ (4 + s)) r

theorem cost_allRounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) :
    compBlocks h (ftsRoundsM seed gd ROUNDS []) = rdC gd.pos.sh := cost_rounds h seed gd 15 le_rfl []
/-- Check the actual merge masks and owner books one round at a time. -/
private def charges (s : Nat) : List Nat :=
  [144*2^(4+s), if s = 0 then 49984 else 83106,
   52224 + (if s = 0 then 3046 else 2830), 55000, 54784, 54784,
   55270, 55000, 54784, 54784, 55270, 55000, 54784, 54784, 69695]

set_option maxRecDepth 8192 in
theorem charges_eq : ∀ s < 3, ∀ r < 15, roundC (2^(4+s)) r = (charges s).getD r 0 := by
  intro s hs r hr
  interval_cases s <;> interval_cases r <;> decide +kernel

theorem fts_nums : ∀ s < 3, rdC s = Next60.FS (2 ^ (4 + s)) := by
  intro s hs
  rw [rdC, Finset.sum_congr rfl (fun r hr => charges_eq s hs r (Finset.mem_range.mp hr)), asList]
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
  ((tkl q = 5 * 2 ^ 8 ∧ dep q ≤ 3 ∨ tkl q = 3 * 2 ^ 8 ∧ dep q ≤ 2) ∨ tkl q = 6 * 2 ^ 8) ∧ wd1 q % 2 ^ 40 = pos
def Plain (q : Query) : Prop := queryTag q < 2 ∧
  (tkl q % 2 ^ 12 ≠ 2 * 2 ^ 8 ∧ tkl q % 2 ^ 12 ≠ 2 ^ 8) ∧
  tkl q % 2 ^ 12 ≠ 6 * 2 ^ 8 ∧ ¬ (tkl q = 5 * 2 ^ 8 ∧ dep q ≤ 3 ∨ tkl q = 3 * 2 ^ 8 ∧ dep q ≤ 2)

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
  have hn (o j d s : Nat) (hd : d ≤ 3) :
      FQ pos (wireCircuit 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 o) j d s [a,b]) := by
    obtain ⟨h1, h2, h3⟩ := adr_circ 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 o) j d s [a,b]
    exact ⟨.inl (.inl ⟨h1, by rw [h2]; omega⟩), (congrArg (· % 2 ^ 40) h3).trans (hw o)⟩
  match k with
  | 0 => exact hn (i/8) (i%8) 3 n le_rfl
  | 1 => exact hn (i/4) (i%4) 2 0 (by decide)
  | 2 => exact hn (i/2) (i%2) 1 0 (by decide)
  | 3 => exact hn i 0 0 0 (by decide)
  | k + 4 =>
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

theorem pl_circ {b : Nat} {hb : 1 ≤ b} {k l w i j s : Nat} {ns : List Node} (h : k = 0 ∨ k = 3 ∧ (2 < j ∨ 0 < l ∧ l < 16) ∧ j < 32 ∨ k = 4 ∨ k = 5 ∧ (3 < j ∨ 0 < l ∧ l < 16) ∧ j < 32) :
    OnlyQueries Plain (hQuery (wireCircuit b hb k l w i j s ns)) := by
  obtain ⟨h1, h2, -⟩ := adr_circ b hb k l w i j s ns
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wireCircuit]; decide, ?_, ?_, ?_⟩ <;> rw [h1]
  · omega
  · omega
  · rw [h2]; omega
theorem pl_prf {b : Bool} {l w i j : Nat} {s : BitVec 128} : OnlyQueries Plain (hQuery (wirePrf b l w i j s)) := by
  have h : tkl (wirePrf b l w i j s) % 256 = 1 := (tag_hd _).symm.trans (queryTag_wirePrf _ _ _ _ _ _)
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wirePrf]; decide, ?_, ?_, ?_⟩ <;> omega

theorem pl_coefs (seed : BitVec 128) (l tree : Nat) : OnlyQueries Plain (coefsM seed l tree) :=
  onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _

open ShrincsGolfCandidate.S54F

private theorem pl_walk (r : Row) (a : Address) (v : Table) (c : Nat) :
    ∀ n st x, OnlyQueries Plain (r.walkM a v c n st x)
  | 0, _, _ => trivial
  | n+1, st, x => by
    rw [Row.walkM]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_walk r a v c n _ _) fun _ =>
      onlyQueries_pure _ _
    unfold Row.query
    split <;> exact pl_circ (.inl rfl)

private theorem pl_run (r : Row) (a : Address) (x : Sends) :
    ∀ n, OnlyQueries Plain (r.runM a r.top x n)
  | 0 => trivial
  | n+1 => onlyQueries_bind (pl_run r a x n) fun _ =>
      onlyQueries_bind (pl_walk _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaf (l tree lf : Nat) (co : List Nat) (save : Bool) :
    OnlyQueries Plain (htLeafM l tree lf co save) :=
  onlyQueries_bind (pl_run _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_leaves (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    OnlyQueries Plain (htLeavesM seed l tree active) :=
  onlyQueries_bind (pl_coefs seed l tree) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => pl_leaf _ _ _ _ _) _ _) fun _ => onlyQueries_pure _ _

theorem pl_ftsChain (pos r ow d idx : Nat) (hd : (2 < d ∨ 0 < r ∧ r < 16) ∧ d < 32) : ∀ n st nd, OnlyQueries Plain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inr (.inl ⟨rfl, hd⟩))) fun _ => pl_ftsChain pos r ow d idx hd n _ _
theorem pl_save (U pos r ow d idx e : Nat) (nd : Node) (hd : (2 < d ∨ 0 < r ∧ r < 16) ∧ d < 32) : OnlyQueries Plain (ftsChainSaveM U pos r ow d idx e nd) :=
  onlyQueries_bind (pl_ftsChain _ _ _ _ _ hd _ _ _) fun _ => onlyQueries_bind (pl_ftsChain _ _ _ _ _ hd _ _ _) fun _ => onlyQueries_pure _ _

/-- The guarded reads inside a half, quarter or eighth belong to that position.
Round zero stops at depth three before these queries start. -/
theorem fq_chain {pos : Nat} (hp : pos < 2 ^ 40) (ow d idx : Nat) (hd : d ≤ 2) :
    ∀ n st nd, OnlyQueries (FQ pos) (ftsChainM pos 0 ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, st, nd => by
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ?_) fun _ => fq_chain hp ow d idx hd n _ _
    obtain ⟨a,b,c⟩ := adr_circ 1 (by decide) 3 0 (bgsWord1 pos 0 ow) idx d st [nd]
    unfold wireBgsGuard
    refine ⟨.inl (.inr ⟨a, by rw [b]; omega⟩), ?_⟩
    rw [c]; unfold bgsWord1; omega

theorem fq_save {pos : Nat} (hp : pos < 2 ^ 40) (ow d idx e : Nat) (nd : Node) (hd : d ≤ 2) :
    OnlyQueries (FQ pos) (ftsChainSaveM 16 pos 0 ow d idx e nd) :=
  onlyQueries_bind (fq_chain hp ow d idx hd _ _ _) fun _ =>
    onlyQueries_bind (fq_chain hp ow d idx hd _ _ _) fun _ => onlyQueries_pure _ _

theorem fq_finish {pos : Nat} (hp : pos < 2 ^ 40) (tops : List (Node × Node)) (ds : List Nat) (k i : Nat) (a : BitVec 256) :
    OnlyQueries (FQ pos) ((ftsCtx pos tops ds).finish k i a) := by
  match k with
  | 0 => exact fq_save hp _ _ _ _ _ (by decide)
  | 1 => exact fq_save hp _ _ _ _ _ (by decide)
  | 2 => exact fq_save hp _ _ _ _ _ (by decide)
  | k+3 => exact onlyQueries_pure _ _

theorem pl_climb (U pos r ow lf : Nat) (ds : List Nat) (hr : r < 15) :
    ∀ n ≤ 32, (r = 0 → 4 ≤ n) → ∀ cur, OnlyQueries Plain (ftsClimbM U pos r ow lf ds n cur)
  | 0, _, _, _ => trivial
  | d + 1, hn, hd, cur => by
    refine onlyQueries_bind (pl_seq (fun _ => pl_save _ _ _ _ d _ _ _ (by omega)) _ _) fun _ => ?_
    dsimp only
    split_ifs with h0
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (pl_seq (fun i => ?_) _ _) fun _ =>
        onlyQueries_bind (pl_climb U pos r ow lf ds hr d (by omega) (by omega) _) fun _ => onlyQueries_pure _ _
      rw [ftsNodeM, if_neg (by omega)]
      exact onlyQueries_bind (pl_circ (.inr (.inr (.inr ⟨rfl, by omega, by omega⟩)))) fun _ => onlyQueries_pure _ _
theorem roundL_le (r : Nat) : roundL r ≤ 32 := by unfold roundL; split_ifs <;> omega
/-- Every merge, including each raw lane used for synthesis, is a kind-4 circuit call. -/
theorem pl_merge {pos r ow lf : Nat} {a b : Node} :
    OnlyQueries Plain (hQuery (wireBgsMerge pos r ow lf a b)) :=
  pl_circ (.inr (.inr (.inl rfl)))

theorem pl_ftsGroup (U pos r t : Nat) (tp : Node × Node) : OnlyQueries Plain (ftsGroupM U pos r t tp) := by
  unfold ftsGroupM
  split_ifs
  · exact onlyQueries_bind (pl_seq (fun _ => pl_merge) _ _) fun _ => onlyQueries_pure _ _
  · simp only [map_eq_bind_pure_comp]
    exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _


theorem pl_ftsMergeRow (pos U r : Nat) (tops : List (Node × Node)) :
    OnlyQueries Plain (ftsMergeRowM pos U r tops) :=
  pl_seq (fun _ => pl_ftsGroup _ _ _ _ _) _ _

theorem pl_ftsLeaves (U : Nat) (seed : List Node) (pos r ow : Nat) (tops : List (Node × Node))
    (mg : List (List Node)) (e : Nat) : OnlyQueries Plain (ftsLeavesM U seed pos r ow tops mg e) := by
  unfold ftsLeavesM
  split_ifs
  · exact pl_seq (fun _ => pl_save _ _ _ _ 2 _ _ _ (by decide)) _ _
  · exact onlyQueries_pure _ _
  · exact pl_seq (fun _ => onlyQueries_bind pl_merge fun _ => onlyQueries_pure _ _) _ _

theorem pl_owner (U : Nat) (seed : List Node) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node))
    (lf : Nat) (ds : List Nat) (ow : Nat) (hr : r < 15) : OnlyQueries Plain (ftsOwnerM U seed pos r tops mg lf ds ow) :=
  onlyQueries_bind (pl_ftsLeaves _ _ _ _ _ _ _ _) fun _ =>
    onlyQueries_bind (pl_climb _ _ _ _ _ _ hr _ (roundL_le r) (by intro h; subst r; decide) _) fun _ => onlyQueries_pure _ _

theorem pl_rounds (seed : BitVec 128) (gd : GoodDigest) : ∀ n ≤ 15, ∀ tops, OnlyQueries Plain (ftsRoundsM seed gd n tops)
  | 0, _, _ => trivial
  | n + 1, hn, _ => by
    rw [ftsRoundsM, branch_seed]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_ftsMergeRow _ _ _ _) fun _ =>
      onlyQueries_bind (pl_seq (fun _ => pl_owner _ _ _ _ _ _ _ _ _ hn) _ _) fun _ =>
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
