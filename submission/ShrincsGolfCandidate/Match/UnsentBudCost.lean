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

/-- The opening of layer 3 is the whole leaf (chains only in H0-LN; leaf hash is in search tips). -/
def opC : Nat := htL 3 * (htW 3 - 1) + 1 + 5
/-- Leaves of a tree (`htLeavesM`): all WOTS chains and PRF calls (`tree l - (2 * htN l - 2)`). -/
def lvsC (l : Nat) : Nat := tree l - (2 * htN l - 2)

/-! ### Compressions -/

/-- One leaf's WOTS chains (no leaf hash in H0-LN). -/
def leafC (l : Nat) : Nat := htL l * (htW l - 1)

theorem cost_htChainAll (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, compBlocks h (htChainAllM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by rw [htChainAllM, compBlocks_bind, compBlocks_hQuery, blocks_wireF, compBlocks_bind, cost_htChainAll h l tree lf ch n, compBlocks_pure]; omega

theorem cost_foldChainAll (h : Hash) (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, compBlocks h (Scheme.Fold.foldChainAllM l tree lf ch es st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by rw [Scheme.Fold.foldChainAllM, compBlocks_bind, compBlocks_hQuery, blocks_wireFold, compBlocks_bind, cost_foldChainAll h l tree lf ch es n, compBlocks_pure]; omega

theorem cost_leafTips (h : Hash) (l tree lf : Nat) (co : List Nat) :
    compBlocks h (htLeafTipsM l tree lf co) = leafC l := by
  have hA : S2769.Fold.foldA l + 3 = htL l := by unfold S2769.Fold.foldA htL; split <;> omega
  rw [htLeafTipsM, compBlocks_bind, compBlocks_seqM, compBlocks_seqM]
  simp only [cost_htChain, cost_foldChain, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [leafC, ← hA, Nat.add_mul]

theorem cost_leafSaveAll (h : Hash) (l tree lf : Nat) (co : List Nat) :
    compBlocks h (htLeafSaveAllM l tree lf co) = leafC l := by
  have hA : S2769.Fold.foldA l + 3 = htL l := by unfold S2769.Fold.foldA htL; split <;> omega
  rw [htLeafSaveAllM, compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_seqM, compBlocks_seqM]
  simp only [cost_htChainAll, cost_foldChainAll, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.add_zero]
  rw [leafC, ← hA, Nat.add_mul]

theorem cost_leafOpen (h : Hash) (l tree lf : Nat) (co ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW l - 1) :
    compBlocks h (htLeafOpenM l tree lf co ds) = leafC l := by
  have hA : S2769.Fold.foldA l + 3 = htL l := by unfold S2769.Fold.foldA htL; split <;> omega
  rw [htLeafOpenM, compBlocks_bind, compBlocks_bind, compBlocks_pure, compBlocks_seqM, compBlocks_seqM, Nat.add_zero]
  have e1 : ∀ c, compBlocks h ((htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf co lf c)) >>= fun mid =>
      (htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid) >>= fun fin => pure (fin, mid)) = htW l - 1 := fun c => by
    have := hd c; rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_htChain, cost_htChain]; omega
  have e2 : ∀ es c, compBlocks h ((Scheme.Fold.foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf co lf c)) >>= fun mid =>
      (Scheme.Fold.foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid) >>= fun fin => pure (fin, mid)) = htW l - 1 := fun es c => by
    have := hd c; rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_foldChain, cost_foldChain]; omega
  rw [Finset.sum_congr rfl (g := fun _ => htW l - 1) fun j _ => e1 (0 + j),
    Finset.sum_congr rfl (g := fun _ => htW l - 1) fun j _ => e2 _ (S2769.Fold.foldA l + j)]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [leafC, ← hA, Nat.add_mul]

theorem tree_nums : ∀ l < 4, (∑ g ∈ Finset.range (nGrps l), (grpCalls l g + grpLeaves l g * leafC l)) = lvsC l := by decide +kernel

/-- All leaves of a tree (`htLeavesM`), saving the active leaf's chains or not. -/
theorem cost_leaves (h : Hash) (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (saveLf : Option Nat) :
    compBlocks h (htLeavesM seed l tree saveLf) = lvsC l := by
  rw [htLeavesM, compBlocks_bind, compBlocks_pure, compBlocks_seqM, Nat.add_zero, ← tree_nums l hl]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.zero_add, compBlocks_bind, cost_coefs, compBlocks_seqM]
  congr 1
  refine (Finset.sum_congr rfl (g := fun _ => leafC l) fun j _ => ?_).trans (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul])
  dsimp only
  split_ifs
  · exact cost_leafSaveAll h l tree _ _
  · rw [compBlocks_bind, cost_leafTips, compBlocks_pure, Nat.add_zero]

/-- Opening of layer 3: the whole leaf (chains only). -/
theorem cost_open (h : Hash) (seed : BitVec 128) (lf : Nat) (ds : List Nat) (hd : WotsOK 3 ds) :
    compBlocks h (do let co ← coefsM seed 3 0 (lf / 4); htLeafOpenM 3 0 lf co ds) ≤ opC := by
  obtain ⟨h1, h2, -⟩ := hd
  have g5 : grpCalls 3 (lf / 4) ≤ 5 := by unfold grpCalls grpLeaves; omega
  rw [compBlocks_bind, cost_coefs, cost_leafOpen _ _ _ _ _ _ fun c => ?_]
  · simp only [leafC, htL, htW, opC]; omega
  · by_cases hc : c < ds.length
    · have := h2 _ (List.getElem_mem hc)
      rw [← List.getElem_eq_getD (h := hc)]; omega
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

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

/-- The few-time rounds of a position, without the `2 ^ uLog` owner roots and the nodes above them. -/
def rdC (s : Nat) : Nat := ∑ r ∈ Finset.range 15, nOwners (2 ^ (4 + s)) r * owC r
theorem cost_allRounds (h : Hash) (seed : BitVec 128) (gd : GoodDigest) : compBlocks h (ftsRoundsM seed gd ROUNDS []) = rdC gd.pos.sh := cost_rounds h seed gd 15 le_rfl []
/-- `FS` counts every node of the top but the root once. -/
theorem fts_nums : ∀ s < 3, rdC s + (2 * 2 ^ (4 + s) - 2) ≤ FS (2 ^ (4 + s)) + 1 ∧ FS (2 ^ (4 + s)) ≤ FS 64 := by decide +kernel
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

/-- Calls of the searches: in the tree `tr` of layer `l` (both leaf tips `KIND_WOTS_LEAF` and internal `KIND_H_HT`), and in the few-time top of position `pos`. -/
def TQ (l tr : Nat) (q : Query) : Prop := (tkl q = 1 * 2 ^ 8 + l * 2 ^ 12 ∨ tkl q = 2 * 2 ^ 8 + l * 2 ^ 12) ∧ wd1 q = tr
def FQ (pos : Nat) (q : Query) : Prop := (tkl q = 5 * 2 ^ 8 ∧ dep q = 0 ∨ tkl q = 6 * 2 ^ 8) ∧ wd1 q % 2 ^ 40 = pos
/-- All other circuit and key-derivation calls. -/
def Plain (q : Query) : Prop := queryTag q < 2 ∧ tkl q % 2 ^ 12 ≠ 1 * 2 ^ 8 ∧ tkl q % 2 ^ 12 ≠ 2 * 2 ^ 8 ∧ tkl q % 2 ^ 12 ≠ 6 * 2 ^ 8 ∧ ¬ (tkl q = 5 * 2 ^ 8 ∧ dep q = 0)

theorem tq_HN {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (i k n : Nat) (a b : Node) : TQ l tree (wireHN l tree i k n a b) := by
  obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_H_HT l tree i k n [a, b]
  refine ⟨.inr (h1.trans ?_), h3.trans (Nat.mod_eq_of_lt ht)⟩
  rw [Nat.mod_eq_of_lt (by omega : l < 16)]; rfl
theorem tq_leafN {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (lf n : Nat) (es : List Node) : TQ l tree (Scheme.Fold.wireFoldLeafN l tree lf n es) := by
  unfold Scheme.Fold.wireFoldLeafN
  obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) 1 l tree lf 0 n [es.getD 0 0, es.getD 1 0, es.getD 2 0]
  refine ⟨.inl (h1.trans ?_), h3.trans (Nat.mod_eq_of_lt ht)⟩
  rw [Nat.mod_eq_of_lt (by omega : l < 16)]
theorem tq_ask {l tree : Nat} (hl : l < 4) (ht : tree < 2 ^ 64) (tips : List (List Node)) (k i n : Nat) (a b : Node) : TQ l tree ((htCtx l tree tips).ask k i n a b) := by
  unfold htCtx; dsimp only; split_ifs
  · exact tq_leafN hl ht _ _ _
  · exact tq_HN hl ht _ _ _ _ _
theorem fq_ask {pos : Nat} (hp : pos < 2 ^ 40) (tops : List (Node × Node)) (k i n : Nat) (a b : Node) : FQ pos ((ftsCtx pos tops).ask k i n a b) := by
  have hw : ∀ o, bgsWord1 pos 0 o % 2 ^ 64 % 2 ^ 40 = pos := fun o => by unfold bgsWord1; omega
  unfold ftsCtx; dsimp only; split_ifs
  · obtain ⟨h1, h2, h3⟩ := adr_circ 1 (by decide) KIND_BGS_NODE 0 (bgsWord1 pos 0 i) 0 0 n [a, b]
    exact ⟨.inl ⟨h1, h2⟩, (congrArg (· % 2 ^ 40) h3).trans (hw i)⟩
  · obtain ⟨h1, -, h3⟩ := adr_circ 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) i (k - 1) 0 [a, b]
    exact ⟨.inr h1, (congrArg (· % 2 ^ 40) h3).trans (hw 0)⟩

theorem not_plain_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : ¬ Plain q := fun hp => by
  rcases h.1 with h1 | h1
  · exact hp.2.1 (by rw [h1]; omega)
  · exact hp.2.2.1 (by rw [h1]; omega)
theorem not_plain_FQ {pos : Nat} {q : Query} (h : FQ pos q) : ¬ Plain q := fun hp => by
  rcases h.1 with h | h
  · exact hp.2.2.2.2 h
  · exact hp.2.2.2.1 (by omega)
theorem not_TQ_FQ {l tr pos : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) (h' : FQ pos q) : False := by
  rcases h.1 with h1 | h1 <;> rcases h'.1 with ⟨e, -⟩ | e <;> omega
theorem tag_TQ {l tr : Nat} {q : Query} (_hl : l < 4) (h : TQ l tr q) : queryTag q = 0 := by rw [tag_hd]; rcases h.1 with h1 | h1 <;> omega
theorem tag_FQ {pos : Nat} {q : Query} (h : FQ pos q) : queryTag q = 0 := by rw [tag_hd]; rcases h.1 with ⟨e, -⟩ | e <;> omega

/-! ### Calls of the parts -/

theorem pl_seq {α : Type} {P : Query → Prop} {f : Nat → OracleComp HashSpec α} (hf : ∀ i, OnlyQueries P (f i)) : ∀ n i, OnlyQueries P (seqM f n i)
  | 0, _ => trivial
  | n + 1, i => onlyQueries_bind (hf i) fun _ => onlyQueries_bind (pl_seq hf n (i + 1)) fun _ => onlyQueries_pure _ _

theorem pl_circ {b : Nat} {hb : 1 ≤ b} {k l w i j s : Nat} {ns : List Node} (h : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∧ 0 < j ∧ j < 32) :
    OnlyQueries Plain (hQuery (wireCircuit b hb k l w i j s ns)) := by
  obtain ⟨h1, h2, -⟩ := adr_circ b hb k l w i j s ns
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wireCircuit]; decide, ?_, ?_, ?_, ?_⟩ <;> rw [h1]
  · omega
  · omega
  · omega
  · rw [h2]; omega
theorem pl_prf {b : Bool} {l w i j : Nat} {s : BitVec 128} : OnlyQueries Plain (hQuery (wirePrf b l w i j s)) := by
  have h : tkl (wirePrf b l w i j s) % 256 = 1 := (tag_hd _).symm.trans (queryTag_wirePrf _ _ _ _ _ _)
  refine (onlyQueries_hQuery _ _).mpr ⟨by rw [queryTag_wirePrf]; decide, ?_, ?_, ?_, ?_⟩ <;> omega

theorem pl_coefs (seed : BitVec 128) (l tree g : Nat) : OnlyQueries Plain (coefsM seed l tree g) :=
  onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _
theorem pl_htChain (l tree lf ch : Nat) : ∀ n st nd, OnlyQueries Plain (htChainM l tree lf ch st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => pl_htChain l tree lf ch n _ _
theorem pl_htChainAll (l tree lf ch : Nat) : ∀ n st nd, OnlyQueries Plain (htChainAllM l tree lf ch st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => onlyQueries_bind (pl_htChainAll l tree lf ch n _ _) fun _ => onlyQueries_pure _ _
theorem pl_foldChain (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, OnlyQueries Plain (Scheme.Fold.foldChainM l tree lf ch es st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => pl_foldChain l tree lf ch es n _ _
theorem pl_foldChainAll (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, OnlyQueries Plain (Scheme.Fold.foldChainAllM l tree lf ch es st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inl rfl)) fun _ => onlyQueries_bind (pl_foldChainAll l tree lf ch es n _ _) fun _ => onlyQueries_pure _ _
theorem pl_leafTips (l tree lf : Nat) (co : List Nat) : OnlyQueries Plain (htLeafTipsM l tree lf co) :=
  onlyQueries_bind (pl_seq (fun _ => pl_htChain _ _ _ _ _ _ _) _ _) fun _ => pl_seq (fun _ => pl_foldChain _ _ _ _ _ _ _ _) _ _
theorem pl_leafSaveAll (l tree lf : Nat) (co : List Nat) : OnlyQueries Plain (htLeafSaveAllM l tree lf co) :=
  onlyQueries_bind (pl_seq (fun _ => pl_htChainAll _ _ _ _ _ _ _) _ _) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => pl_foldChainAll _ _ _ _ _ _ _ _) _ _) fun _ => onlyQueries_pure _ _
theorem pl_leafOpen (l tree lf : Nat) (co ds : List Nat) : OnlyQueries Plain (htLeafOpenM l tree lf co ds) :=
  onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_htChain _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
    onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_foldChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_foldChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _) _ _)
      fun _ => onlyQueries_pure _ _

theorem pl_leaves (seed : BitVec 128) (l tree : Nat) (saveLf : Option Nat) : OnlyQueries Plain (htLeavesM seed l tree saveLf) := by
  refine onlyQueries_bind (pl_seq (fun g => ?_) _ _) fun _ => onlyQueries_pure _ _
  refine onlyQueries_bind (pl_coefs _ _ _ _) fun co => pl_seq (fun j => ?_) _ _
  dsimp only
  split_ifs
  · exact pl_leafSaveAll _ _ _ _
  · exact onlyQueries_bind (pl_leafTips _ _ _ _) fun _ => onlyQueries_pure _ _

theorem pl_ftsChain (pos r ow d idx : Nat) : ∀ n st nd, OnlyQueries Plain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _ => trivial
  | n + 1, _, _ => onlyQueries_bind (pl_circ (.inr (.inl rfl))) fun _ => pl_ftsChain pos r ow d idx n _ _
theorem pl_save (pos r ow d idx e : Nat) (nd : Node) : OnlyQueries Plain (ftsChainSaveM pos r ow d idx e nd) :=
  onlyQueries_bind (pl_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (pl_ftsChain _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
theorem pl_climb (pos r ow lf : Nat) (ds : List Nat) : ∀ n ≤ 32, ∀ cur, OnlyQueries Plain (ftsClimbM pos r ow lf ds n cur)
  | 0, _, _ => trivial
  | d + 1, hn, cur => by
    refine onlyQueries_bind (pl_seq (fun _ => pl_save _ _ _ _ _ _ _) _ _) fun _ => ?_
    dsimp only
    split_ifs with h0
    · exact onlyQueries_bind (onlyQueries_pure _ _) fun _ => onlyQueries_bind (pl_climb pos r ow lf ds d (by omega) _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_bind (pl_seq (fun _ => onlyQueries_bind (pl_circ (.inr (.inr (.inr ⟨rfl, by omega, by omega⟩)))) fun _ => onlyQueries_pure _ _) _ _) fun _ =>
        onlyQueries_bind (pl_climb pos r ow lf ds d (by omega) _) fun _ => onlyQueries_pure _ _
theorem roundL_le (r : Nat) : roundL r ≤ 32 := by unfold roundL; split_ifs <;> omega
theorem pl_owner (seed : BitVec 128) (pos r : Nat) (tops : List (Node × Node)) (lf : Nat) (ds : List Nat) (ow : Nat) :
    OnlyQueries Plain (ftsOwnerM seed pos r tops lf ds ow) := by
  refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_climb _ _ _ _ _ _ (roundL_le r) _) fun _ => onlyQueries_pure _ _
  unfold ftsLeavesM
  split_ifs
  · exact onlyQueries_bind pl_prf fun _ => onlyQueries_bind pl_prf fun _ => pl_seq (fun _ => pl_save _ _ _ _ _ _ _) _ _
  · exact pl_seq (fun _ => onlyQueries_bind (pl_circ (.inr (.inr (.inl rfl)))) fun _ => onlyQueries_pure _ _) _ _
theorem pl_rounds (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, OnlyQueries Plain (ftsRoundsM seed gd n tops)
  | 0, _ => trivial
  | n + 1, _ => onlyQueries_bind (pl_seq (fun _ => pl_owner _ _ _ _ _ _ _) _ _) fun _ => onlyQueries_bind (pl_rounds seed gd n _) fun _ => onlyQueries_pure _ _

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
