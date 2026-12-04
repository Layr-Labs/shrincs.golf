/-
EXT stream (extraction / classification). The honest structure of the functional programs (obligation
H1): SPEC-B computes its trees level by level (`Spec.tree`, `Spec.climbAll`, `Spec.levelUp`); the abstract
interface defines the honest nodes by the recursion `merkleNode`. This module identifies the two.

* `merkleNode_succ_shift`, `merkleNode_congr`, `merkleNode_global`: three facts about `merkleNode` (the
  tree over the leaves is the tree over the level-1 nodes; it reads only the leaves below it; local
  indices of a subtree against global indices).
* `climbAll_level`: entry `y` of level `k` of `Spec.climbAll` is `merkleNode .. k y`.
* `tree_root`, `tree_path`: the root of `Spec.tree` is `merkleNode .. h 0`, and its recorded path is the
  list of siblings `merkleNode .. e (sibling (sel / 2^e))`.
* `opk_eq`, `otsTree_root`, `keygen_eq`: one-time public keys, hypertree roots and the output of key
  generation are the honest `opkH`, `onodeH`, `pk` of the instance `schemeOf`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecVerify

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### Three facts about `merkleNode` -/

section Merkle

variable {N : Type*}

/-- The tree over the leaves is the tree over the level-1 nodes, heights shifted by one. -/
theorem merkleNode_succ_shift (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (k : ℕ) : ∀ y : ℕ,
    merkleNode nh leaf (k + 1) y =
      merkleNode (fun e => nh (e + 1)) (fun z => nh 1 z (leaf (2 * z)) (leaf (2 * z + 1))) k y := by
  induction k with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    rw [merkleNode_succ, ih (2 * y), ih (2 * y + 1)]
    rfl

/-- A node of height `k` and index `y < 2^(n-k)` reads only the leaves below `2^n`. -/
theorem merkleNode_congr (nh : ℕ → ℕ → N → N → N) (leaf leaf' : ℕ → N) (n : ℕ)
    (h : ∀ z, z < 2 ^ n → leaf z = leaf' z) (k : ℕ) : k ≤ n → ∀ y, y < 2 ^ (n - k) →
    merkleNode nh leaf k y = merkleNode nh leaf' k y := by
  induction k with
  | zero => intro _ y hy; exact h y (by simpa using hy)
  | succ k ih =>
    intro hk y hy
    have hpow : 2 ^ (n - k) = 2 * 2 ^ (n - (k + 1)) := by
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
      ring
    rw [merkleNode_succ, merkleNode_succ, ih (by omega) (2 * y) (by omega),
      ih (by omega) (2 * y + 1) (by omega)]

/-- Local indices of the subtree of height `h` rooted at `tau` against global indices. -/
theorem merkleNode_global (nhL nhG : ℕ → ℕ → N → N → N) (leafL leafG : ℕ → N) (h tau : ℕ)
    (hn : ∀ e y l r, e ≤ h → nhL e y l r = nhG e (tau * 2 ^ (h - e) + y) l r)
    (hl : ∀ y, y < 2 ^ h → leafL y = leafG (tau * 2 ^ h + y)) (e : ℕ) : e ≤ h → ∀ y, y < 2 ^ (h - e) →
    merkleNode nhL leafL e y = merkleNode nhG leafG e (tau * 2 ^ (h - e) + y) := by
  induction e with
  | zero => intro _ y hy; exact hl y (by simpa using hy)
  | succ e ih =>
    intro he y hy
    have hpow : 2 ^ (h - e) = 2 * 2 ^ (h - (e + 1)) := by
      rw [show h - e = h - (e + 1) + 1 by omega, pow_succ]
      ring
    rw [merkleNode_succ, merkleNode_succ, ih (by omega) (2 * y) (by omega),
      ih (by omega) (2 * y + 1) (by omega), hn (e + 1) y _ _ he]
    have e1 : tau * 2 ^ (h - e) + 2 * y = 2 * (tau * 2 ^ (h - (e + 1)) + y) := by rw [hpow]; ring
    have e2 : tau * 2 ^ (h - e) + (2 * y + 1) = 2 * (tau * 2 ^ (h - (e + 1)) + y) + 1 := by
      rw [hpow]; ring
    rw [e1, e2]

end Merkle

/-! ### The levels of `Spec.climbAll` -/

section Trees

variable (hash : Hash)

/-- The node function of `Spec.climbAll` started at height `e`. -/
def nodeFnAt (word : ℕ → ℕ → ℕ) (e : ℕ) : ℕ → ℕ → BitVec 128 → BitVec 128 → BitVec 128 :=
  fun e' y l r => Spec.T128 (hash (Spec.nodeQuery (word (e + e') y) l r))

theorem nodeFnAt_zero (word : ℕ → ℕ → ℕ) : nodeFnAt hash word 0 = nodeFn hash word := by
  funext e' y l r
  show Spec.T128 (hash (Spec.nodeQuery (word (0 + e') y) l r)) = _
  rw [Nat.zero_add]
  rfl

theorem nodeFnAt_succ (word : ℕ → ℕ → ℕ) (e : ℕ) :
    (fun e' => nodeFnAt hash word e (e' + 1)) = nodeFnAt hash word (e + 1) := by
  funext e' y l r
  simp only [nodeFnAt]
  rw [show e + (e' + 1) = e + 1 + e' by omega]

theorem length_eval_levelUp (word : ℕ → ℕ) (lv : List (BitVec 128)) :
    (Spec.eval hash (Spec.levelUp word lv)).length = lv.length / 2 := by
  simp [Spec.levelUp]

/-- **Entry `y` of level `k` of `Spec.climbAll` is the recursive node of height `k` and index `y`** over
the starting level. -/
theorem climbAll_level (word : ℕ → ℕ → ℕ) : ∀ (n e : ℕ) (lv : List (BitVec 128)), lv.length = 2 ^ n →
    ∀ k, k ≤ n → ∀ y, y < 2 ^ (n - k) →
      ((Spec.eval hash (Spec.climbAll word e n lv)).getD k []).getD y 0 =
        merkleNode (nodeFnAt hash word e) (fun z => lv.getD z 0) k y := by
  intro n
  induction n with
  | zero =>
    intro e lv _ k hk y _
    obtain rfl : k = 0 := by omega
    rfl
  | succ n ih =>
    intro e lv hlen k hk y hy
    rw [Spec.eval_climbAll_succ]
    cases k with
    | zero => rfl
    | succ k =>
      have hlen' : (Spec.eval hash (Spec.levelUp (word (e + 1)) lv)).length = 2 ^ n := by
        rw [length_eval_levelUp, hlen, pow_succ]
        omega
      have hy' : y < 2 ^ (n - k) := by
        have : n + 1 - (k + 1) = n - k := by omega
        rwa [this] at hy
      rw [List.getD_cons_succ, ih (e + 1) _ hlen' k (by omega) y hy', merkleNode_succ_shift,
        nodeFnAt_succ]
      apply merkleNode_congr _ _ _ n _ k (by omega) y hy'
      intro z hz
      rw [Spec.eval_levelUp_getD hash _ _ z (by rw [hlen, pow_succ]; omega)]
      rfl

/-- **The root of `Spec.tree`** is the recursive node of height `h` and index 0 over its leaves. -/
theorem tree_root (leaf : ℕ → Spec.Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel : ℕ) :
    (Spec.eval hash (Spec.tree leaf h word sel)).1 =
      merkleNode (nodeFn hash word) (fun y => (Spec.eval hash (leaf y)).1) h 0 := by
  simp only [Spec.tree, Spec.eval_bind, Spec.eval_mapM, Spec.eval_pure, List.map_map]
  rw [climbAll_level hash word h 0 _ (by simp) h le_rfl 0 (by simp), nodeFnAt_zero]
  apply merkleNode_congr _ _ _ h _ h le_rfl 0 (by simp)
  intro z hz
  rw [Spec.getD_map_range _ _ _ _ hz]
  rfl

/-- **The path that `Spec.tree` records** for leaf `sel`: the sibling of the ancestor at each height. -/
theorem tree_path (leaf : ℕ → Spec.Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel : ℕ) (hsel : sel < 2 ^ h) (e : ℕ) (he : e < h) :
    ((Spec.eval hash (Spec.tree leaf h word sel)).2.2).getD e 0 =
      merkleNode (nodeFn hash word) (fun y => (Spec.eval hash (leaf y)).1) e (sibling (sel / 2 ^ e)) := by
  have hdiv : sel / 2 ^ e < 2 ^ (h - e) := by
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt he)]
    exact hsel
  have hpow : 2 ^ (h - e) = 2 * 2 ^ (h - e - 1) := by
    have hsub : h - e = h - e - 1 + 1 := by omega
    conv_lhs => rw [hsub]
    rw [pow_succ]
    ring
  have hdiv' : sel / 2 ^ e < 2 * 2 ^ (h - e - 1) := by rw [← hpow]; exact hdiv
  have hsib : sibling (sel / 2 ^ e) < 2 ^ (h - e) := by
    rw [hpow]
    generalize sel / 2 ^ e = x at hdiv'
    unfold sibling
    split <;> omega
  have hxor : (sel / 2 ^ e) ^^^ 1 = sibling (sel / 2 ^ e) := by
    unfold sibling
    rcases Spec.xor_one_cases (sel / 2 ^ e) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [if_pos h1, h2]; omega
    · rw [if_neg (by omega), h2]; omega
  simp only [Spec.tree, Spec.eval_bind, Spec.eval_mapM, Spec.eval_pure, List.map_map]
  rw [Spec.getD_map_range _ _ _ _ he, hxor,
    climbAll_level hash word h 0 _ (by simp) e (Nat.le_of_lt he) _ hsib, nodeFnAt_zero]
  apply merkleNode_congr _ _ _ h _ e (Nat.le_of_lt he) _ hsib
  intro z hz
  rw [Spec.getD_map_range _ _ _ _ hz]
  rfl

end Trees

/-! ### One-time keys, hypertree roots, key generation -/

theorem mul_pow_div (tau h e : ℕ) (he : e ≤ h) : tau * 2 ^ h / 2 ^ e = tau * 2 ^ (h - e) := by
  have hp : 2 ^ h = 2 ^ (h - e) * 2 ^ e := by rw [← pow_add, Nat.sub_add_cancel he]
  rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos e)]

section Honest

variable (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child)
  (octr : ℕ → ℕ → ℕ)

/-- The end of a chain that the signer builds without recording: the honest chain value at `w - 1`. -/
theorem chain_none_fst (ws wc c w : ℕ) :
    (Spec.eval hash (Spec.chain ws wc c sk w none)).1 =
      chainVal (stepFn hash wc c) (Spec.T129 (hash (Spec.seedQuery ws c sk))) (w - 1) := by
  simp only [Spec.chain, Spec.chainStart, Spec.eval_bind, Spec.eval_ask, Spec.eval_pure, eval_walk]
  rfl

/-- **`opk(i, q)`**: the one-time public key that SPEC-B's `otsKey` computes is the honest `opkH`. -/
theorem opk_eq (i q : ℕ) :
    (Spec.eval hash (Spec.otsKey (G.layer i) sk i q none)).1 =
      (schemeOf G hash sk conv octr).opkH i q := by
  rw [Spec.otsKey_fst_none]
  have hmap : ((List.range (G.layer i).l).map fun c =>
      (Spec.eval hash (Spec.chain (Spec.wordAH 1 i 0 q) (Spec.wordAH 2 i 0 q) c sk
        ((G.layer i).radix c) none)).1) =
      (List.range (G.layer i).l).map fun c => chainVal (stepFn hash (Spec.wordAH 2 i 0 q) c)
        (Spec.T129 (hash (Spec.seedQuery (Spec.wordAH 1 i 0 q) c sk))) ((G.layer i).radix c - 1) :=
    List.map_congr_left fun c _ => chain_none_fst hash sk _ _ c _
  rw [hmap, ← ofFn_val]
  rfl

/-- **Hypertree roots**: the root of tree `tau` of layer `i` that SPEC-B's `otsTree` computes (whatever
it records) is the honest node `onodeH i h_i tau`. -/
theorem otsTree_root (i tau sel : ℕ) (digits : Option (List ℕ))
    (hd : ∀ x, digits = some x → Spec.DigitsOk (G.layer i) x) :
    (Spec.eval hash (Spec.otsTree (G.layer i) sk i tau sel digits)).1 =
      (schemeOf G hash sk conv octr).onodeH i (G.layer i).h tau := by
  unfold Spec.otsTree
  rw [tree_root]
  have key := merkleNode_global
    (nodeFn hash fun e y => Spec.onodeWord i e (tau * 2 ^ (G.layer i).h / 2 ^ e + y))
    (nodeFn hash (Spec.onodeWord i))
    (fun y => (Spec.eval hash (Spec.otsKey (G.layer i) sk i (tau * 2 ^ (G.layer i).h + y)
      (if y = sel then digits else none))).1)
    ((schemeOf G hash sk conv octr).opkH i) (G.layer i).h tau
    (by
      intro e y l r he
      simp only [nodeFn]
      rw [mul_pow_div tau _ e he])
    (by
      intro y _
      show (Spec.eval hash (Spec.otsKey (G.layer i) sk i (tau * 2 ^ (G.layer i).h + y)
        (if y = sel then digits else none))).1 = _
      split
      · cases hdig : digits with
        | none => exact opk_eq G hash sk conv octr i _
        | some x =>
          rw [Spec.otsKey_fst hash _ _ _ _ _ (hd x hdig)]
          exact opk_eq G hash sk conv octr i _
      · exact opk_eq G hash sk conv octr i _)
    (G.layer i).h le_rfl 0 (by simp)
  rw [key, Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero]
  rfl

/-- **Key generation outputs the honest public key** (the root of the only tree of the top layer). -/
theorem keygen_eq (hd : 0 < G.d) :
    Spec.eval hash (Spec.keygen G sk) = (schemeOf G hash sk conv octr).pk := by
  have h := otsTree_root G hash sk conv octr (G.d - 1) 0 0 none (by intro x hx; cases hx)
  simp only [Spec.keygen, Spec.eval_bind, Spec.eval_pure]
  rw [h]
  show _ = (schemeOf G hash sk conv octr).msgH G.d 0
  obtain ⟨n, hn⟩ : ∃ n, G.d = n + 1 := ⟨G.d - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel]
  rfl

end Honest

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.tree_root
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.tree_path
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.keygen_eq
