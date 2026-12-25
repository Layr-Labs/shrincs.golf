-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.Scheme
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def htTreeBits : Nat → Nat | 0 => 28 | 1 => 18 | 2 => 9 | _ => 0
def posULog (pos : Nat) : Nat := 4 + (shallow 1 (htLeaf 1 pos) + shallow 3 (htLeaf 3 pos))
def posU (pos : Nat) : Nat := 2 ^ posULog pos
theorem shallow_le (l lf : Nat) : shallow l lf ≤ 1 := by unfold shallow; split_ifs <;> decide
theorem posULog_ge (pos : Nat) : 4 ≤ posULog pos := Nat.le_add_right _ _
theorem posULog_le (pos : Nat) : posULog pos ≤ 6 := by
  have := shallow_le 1 (htLeaf 1 pos); have := shallow_le 3 (htLeaf 3 pos); unfold posULog; omega
theorem posU_ge (pos : Nat) : 16 ≤ posU pos := Nat.pow_le_pow_right (n := 2) (by decide) (posULog_ge pos)
theorem posU_le (pos : Nat) : posU pos ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) (posULog_le pos)
theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  unfold posULog; rw [htLeaf_nat p 1 (by decide), htLeaf_nat p 3 (by decide)]; rfl
theorem posU_nat (p : HTPos) : posU p.nat = p.U := by unfold posU HTPos.U; rw [posULog_nat]
theorem nOwners_le {U : Nat} (hU : U ≤ 64) (r : Nat) : nOwners U r ≤ 512 := by unfold nOwners; split_ifs <;> omega
theorem nOwners_posU_le (pos r : Nat) : nOwners (posU pos) r ≤ 512 := nOwners_le (posU_le pos) r
theorem nOwners_last (U : Nat) : nOwners U 14 = 512 := rfl
theorem nOwners_zero (U : Nat) : nOwners U 0 = U := rfl
theorem child_lt {U r o x : Nat} (ho : o < nOwners U r) (hx : x < 2 ^ roundL r) : child r o x < nOwners U (r + 1) := by
  have h512 : child r o x < 512 := Nat.mod_lt _ (by decide)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hx' : x < 16 := hx
    have ho' : o < U := ho
    have hle : child 0 o x ≤ o * 16 + x := Nat.mod_le _ _
    change child 0 o x < min (16 * U) 512
    omega
  · unfold nOwners; rw [if_neg (by omega), if_neg (by omega)]; exact h512
theorem roundL_pos (r : Nat) : 0 < roundL r := by unfold roundL; split_ifs <;> decide
theorem roundL_le (r : Nat) : roundL r ≤ 4 := by unfold roundL; split_ifs <;> decide
theorem cap_bounds : ∀ r < 15, ∀ d < roundL r, 0 < cap r d ∧ cap r d ≤ 14 := by decide
theorem cap_pos {r d : Nat} (hr : r < 15) (hd : d < roundL r) : 0 < cap r d := (cap_bounds r hr d hd).1
theorem cap_le {r d : Nat} (hr : r < 15) (hd : d < roundL r) : cap r d ≤ 14 := (cap_bounds r hr d hd).2
theorem cap_guard : cap 14 2 = 19 := by decide
theorem htHeight_cases (l : Nat) : htHeight l = 9 ∨ htHeight l = 10 := by unfold htHeight; split <;> simp
theorem htL_pos (l : Nat) : 0 < htL l := by unfold htL; split <;> decide
theorem htL_le (l : Nat) : htL l ≤ 22 := by unfold htL; split <;> decide
theorem htW_bounds (l : Nat) : 43 ≤ htW l ∧ htW l ≤ 55 := by unfold htW; split <;> decide
theorem htTreeBits_le (l : Nat) : htTreeBits l ≤ 28 := by unfold htTreeBits; split <;> decide
theorem htN_bounds (l : Nat) : 0 < htN l ∧ htN l ≤ 960 := by unfold htN; split <;> decide
theorem htN_le_pow : ∀ l < 4, htN l ≤ 2 ^ htHeight l := by decide
theorem htDeep_le (l : Nat) : htDeep l ≤ htN l := by
  unfold htDeep htN
  split <;> decide
theorem htDeep_even (l : Nat) : 2 * (htDeep l / 2) = htDeep l := by
  unfold htDeep
  split <;> decide
theorem htDeep_full (l : Nat) : htDeep l / 2 + (htN l - htDeep l) = 2 ^ (htHeight l - 1) := by
  rcases l with _ | _ | _ | l
  · decide
  · decide
  · decide
  · change 334 / 2 + (423 - 334) = 2 ^ (9 - 1); decide
theorem htBits_sum : ∀ l < 4, htBitOffset l + htHeight l + htTreeBits l = 37 := by decide
theorem htBitOffset_succ : ∀ l < 3, htBitOffset (l + 1) = htBitOffset l + htHeight l := by decide
theorem htTreeBits_succ : ∀ l < 3, htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by decide
theorem htTree_lt {l pos : Nat} (hl : l < 4) (hp : pos < 2 ^ 37) : htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBits_sum l hl]; exact hp
theorem htTree_zero_leaf (pos : Nat) : htTree 0 pos * 2 ^ htHeight 0 + htLeaf 0 pos = pos := by
  change pos / 2 ^ 9 * 2 ^ 9 + pos / 1 % 2 ^ 9 = pos; omega
theorem htTree_succ_leaf {l : Nat} (hl : l < 3) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := by
  simp only [htTree, htLeaf, htBitOffset_succ l hl]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm]; exact Nat.div_add_mod _ _
def htCalls (l k : Nat) : Nat := if k = 0 then htDeep l / 2 else 2 ^ (htHeight l - 1 - k)
def htWidth (l k : Nat) : Nat := if k = 0 then htDeep l else 2 ^ (htHeight l - k)
theorem htWidth_zero (l : Nat) : htWidth l 0 = htDeep l := rfl
theorem htWidth_one (l : Nat) : htWidth l 1 = htDeep l / 2 + (htN l - htDeep l) := by rw [htDeep_full]; rfl
theorem htWidth_eq {l k : Nat} (hk : k < htHeight l) : htWidth l k = 2 * htCalls l k := by
  unfold htWidth htCalls
  split_ifs with h
  · exact (htDeep_even l).symm
  · rw [← pow_succ']; congr 1; omega
theorem htWidth_le (l k : Nat) : htWidth l k ≤ 1024 := by
  unfold htWidth
  have := htHeight_cases l; have := htDeep_le l; have := (htN_bounds l).2
  split_ifs
  · omega
  · exact (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : htHeight l - k ≤ 10)).trans (by decide)
theorem htCalls_le {l k : Nat} (hk : k < htHeight l) : htCalls l k ≤ 512 := by have := htWidth_eq hk; have := htWidth_le l k; omega
theorem htWidth_succ {l k : Nat} (hk : k ≠ 0) : htWidth l (k + 1) = htCalls l k := by
  unfold htWidth htCalls; rw [if_neg (Nat.succ_ne_zero k), if_neg hk]; congr 1; omega
theorem leafIdx_lt {l lf : Nat} (h : lf < htN l) : leafIdx l lf < htWidth l (shallow l lf) := by
  unfold leafIdx shallow
  split_ifs with hd
  · rw [htWidth_one]; omega
  · exact Nat.lt_of_not_le hd
theorem xor_one_eq (i : Nat) : i ^^^ 1 = if i % 2 = 0 then i + 1 else i - 1 := by
  have hm : (i ^^^ 1) % 2 = (i % 2) ^^^ 1 := Nat.xor_mod_two_pow (a := i) (b := 1) (n := 1)
  have hd : (i ^^^ 1) / 2 = i / 2 := by have := Nat.xor_div_two (a := i) (b := 1); simpa using this
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h] at hm; rw [if_pos h]; have : (0 ^^^ 1 : Nat) = 1 := rfl; omega
  · rw [h] at hm; rw [if_neg (by omega)]; have : (1 ^^^ 1 : Nat) = 0 := rfl; omega
theorem xor_one_lt {i n : Nat} (h : i < 2 * n) : i ^^^ 1 < 2 * n := by rw [xor_one_eq]; split_ifs <;> omega
theorem xor_one_div (i : Nat) : (i ^^^ 1) / 2 = i / 2 := by rw [xor_one_eq]; split_ifs <;> omega
theorem xor_one_ne (i : Nat) : i ^^^ 1 ≠ i := by rw [xor_one_eq]; split_ifs <;> omega
theorem xor_one_xor (i : Nat) : i ^^^ 1 ^^^ 1 = i := by rw [Nat.xor_assoc]; simp
abbrev PosN : Type := Fin (2 ^ 37)
abbrev TreeN (l : Nat) : Type := Fin (2 ^ htTreeBits l)
abbrev OwnerN (pos r : Nat) : Type := Fin (nOwners (posU pos) r)
def posFin (p : HTPos) : PosN := ⟨p.nat, p.nat_lt⟩
theorem posFin_inj {p q : HTPos} (h : posFin p = posFin q) : p = q := HTPos.nat_inj (congrArg Fin.val h)
structure WotsLeaf where
  l : Fin 4
  tree : TreeN l.val
  leaf : Fin (htN l.val)
  deriving DecidableEq
theorem HTPos.leafAt_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt
  · exact p.lf3.isLt
def wotsLeafAt (l : Fin 4) (p : HTPos) : WotsLeaf :=
  ⟨l, ⟨htTree l.val p.nat, htTree_lt l.isLt p.nat_lt⟩, ⟨p.leafAt l.val, HTPos.leafAt_lt p l.isLt⟩⟩
def WotsLeaf.below (w : WotsLeaf) : Nat := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
theorem WotsLeaf.below_lt (w : WotsLeaf) : w.below < 2 ^ (htTreeBits w.l.val + htHeight w.l.val) := by
  have h1 : w.tree.val + 1 ≤ 2 ^ htTreeBits w.l.val := w.tree.isLt
  have h2 := lt_of_lt_of_le w.leaf.isLt (htN_le_pow w.l.val w.l.isLt)
  unfold WotsLeaf.below
  calc _ < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
    _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
theorem below_wotsLeafAt_zero (p : HTPos) : (wotsLeafAt 0 p).below = p.nat := by
  have h := htTree_zero_leaf p.nat
  rw [htLeaf_nat p 0 (by decide)] at h; exact h
theorem below_wotsLeafAt_succ (p : HTPos) {l : Nat} (hl : l < 3) : (wotsLeafAt ⟨l + 1, by omega⟩ p).below = htTree l p.nat := by
  have h := htTree_succ_leaf hl p.nat
  rw [htLeaf_nat p (l + 1) (by omega)] at h; exact h
theorem below_wotsLeafAt (p : HTPos) (l : Fin 4) : (wotsLeafAt l p).below = p.nat / 2 ^ htBitOffset l.val := by
  obtain ⟨l, hl⟩ := l
  rcases l with _ | l
  · exact (below_wotsLeafAt_zero p).trans (Nat.div_one _).symm
  · rw [below_wotsLeafAt_succ p (by omega), htBitOffset_succ l (by omega)]; rfl
structure GuardSeed where
  pos : PosN
  owner : Fin 512
  leaf : Fin 4
  deriving DecidableEq
structure ChainSeed where
  l : Fin 4
  tree : TreeN l.val
  leaf : Fin (htN l.val)
  ci : Fin (htL l.val)
  deriving DecidableEq
abbrev Seed : Type := GuardSeed ⊕ ChainSeed
inductive Site where
  | bgsGuard (pos : PosN) (owner : Fin 512) (leaf : Fin 4) (step : Fin 19)
  | bgsMerge (pos : PosN) (r : Fin 14) (owner : OwnerN pos.val r.val) (leaf : Fin (2 ^ roundL r.val))
  | bgsEdge (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1)))
      (step : Fin (cap r.val d.val))
  | bgsNode (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ d.val))
      (hr : r.val = 0 ∨ d.val ≠ 0)
  | bgsMerkle (pos : PosN) (h : Fin (posULog pos.val - 1)) (idx : Fin (2 ^ (posULog pos.val - 1 - h.val)))
  | htF (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val)) (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val))
  | htH (l : Fin 4) (tree : TreeN l.val) (h : Fin (htHeight l.val)) (idx : Fin (htCalls l.val h.val))
  deriving DecidableEq
abbrev Label : Type := Seed ⊕ Site
def guardLabel (pos : PosN) (owner : Fin 512) (leaf : Fin 4) : (st : Nat) → st ≤ 19 → Label
  | 0, _ => .inl (.inl ⟨pos, owner, leaf⟩)
  | k + 1, h => .inr (.bgsGuard pos owner leaf ⟨k, h⟩)
def edgeLabel (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1))) :
    (st : Nat) → st ≤ cap r.val d.val → Label
  | 0, _ =>
    if hb : d.val + 1 = roundL r.val then
      if h14 : r.val = 14 then
        .inr (.bgsGuard pos ⟨owner.val, lt_of_lt_of_le owner.isLt (nOwners_posU_le _ _)⟩
          ⟨idx.val, lt_of_lt_of_eq idx.isLt (by rw [hb, h14]; rfl)⟩ ⟨18, by decide⟩)
      else .inr (.bgsMerge pos ⟨r.val, by omega⟩ owner ⟨idx.val, lt_of_lt_of_eq idx.isLt (by rw [hb])⟩)
    else .inr (.bgsNode pos r owner ⟨d.val + 1, by omega⟩ idx (.inr (Nat.succ_ne_zero _)))
  | k + 1, h => .inr (.bgsEdge pos r owner d idx ⟨k, h⟩)
def edgeEnd (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (idx : Fin (2 ^ (d.val + 1))) : Label :=
  .inr (.bgsEdge pos r owner d idx ⟨cap r.val d.val - 1, Nat.sub_lt (cap_pos r.isLt d.isLt) (by decide)⟩)
def topEdges (pos : PosN) (r : Fin 15) (owner : OwnerN pos.val r.val) : List Label :=
  [edgeEnd pos r owner ⟨0, roundL_pos r.val⟩ ⟨0, Nat.two_pos⟩, edgeEnd pos r owner ⟨0, roundL_pos r.val⟩ ⟨1, Nat.one_lt_two⟩]
def ownerRoot (pos : PosN) (o : Fin (posU pos.val)) : Site := .bgsNode pos 0 o ⟨0, by decide⟩ ⟨0, by decide⟩ (.inl rfl)
def ownerNode (pos : PosN) : (k idx : Nat) → k ≤ posULog pos.val - 1 → idx < 2 ^ (posULog pos.val - k) → Site
  | 0, idx, _, hi => ownerRoot pos ⟨idx, hi⟩
  | k + 1, idx, hk, hi => .bgsMerkle pos ⟨k, hk⟩ ⟨idx, lt_of_lt_of_eq hi (by change _ = 2 ^ (posULog pos.val - 1 - k); congr 1; omega)⟩
def chainLabel (l : Fin 4) (tree : TreeN l.val) (leaf : Fin (htN l.val)) (ci : Fin (htL l.val)) :
    (st : Nat) → st ≤ htW l.val - 1 → Label
  | 0, _ => .inl (.inr ⟨l, tree, leaf, ci⟩)
  | k + 1, h => .inr (.htF l tree leaf ci ⟨k, h⟩)
def htNode (l : Fin 4) (tree : TreeN l.val) : (k idx : Nat) → k ≤ htHeight l.val → idx < htWidth l.val k → Site
  | 0, idx, _, hi => .htLeaf l tree ⟨idx, lt_of_lt_of_le hi (htDeep_le l.val)⟩
  | k + 1, idx, hk, hi =>
    if hc : idx < htCalls l.val k then .htH l tree ⟨k, hk⟩ ⟨idx, hc⟩
    else .htLeaf l tree ⟨htDeep l.val + (idx - htDeep l.val / 2), by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · rw [htWidth_one] at hi
        have hc' : ¬ idx < htDeep l.val / 2 := hc
        omega
      · rw [htWidth_succ (by omega)] at hi; exact absurd hi hc⟩
def parents : Site → List Label
  | .bgsGuard pos owner leaf step => [guardLabel pos owner leaf step.val step.isLt.le]
  | .bgsMerge pos r owner leaf =>
    topEdges pos ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ ⟨child r.val owner.val leaf.val, child_lt owner.isLt leaf.isLt⟩
  | .bgsEdge pos r owner d idx step => [edgeLabel pos r owner d idx step.val step.isLt.le]
  | .bgsNode pos r owner d idx _ =>
    [edgeEnd pos r owner d ⟨2 * idx.val, by have := idx.isLt; rw [pow_succ]; omega⟩,
     edgeEnd pos r owner d ⟨2 * idx.val + 1, by have := idx.isLt; rw [pow_succ]; omega⟩]
  | .bgsMerkle pos h idx =>
    have e : 2 ^ (posULog pos.val - h.val) = 2 * 2 ^ (posULog pos.val - 1 - h.val) := by rw [← pow_succ']; congr 1; omega
    [.inr (ownerNode pos h.val (2 * idx.val) h.isLt.le (by have := idx.isLt; omega)),
     .inr (ownerNode pos h.val (2 * idx.val + 1) h.isLt.le (by have := idx.isLt; omega))]
  | .htF l tree leaf ci step => [chainLabel l tree leaf ci step.val step.isLt.le]
  | .htLeaf l tree leaf => (List.finRange (htL l.val)).map fun c => chainLabel l tree leaf c (htW l.val - 1) le_rfl
  | .htH l tree h idx =>
    [.inr (htNode l tree h.val (2 * idx.val) h.isLt.le (by have := idx.isLt; rw [htWidth_eq h.isLt]; omega)),
     .inr (htNode l tree h.val (2 * idx.val + 1) h.isLt.le (by have := idx.isLt; rw [htWidth_eq h.isLt]; omega))]
def arity : Site → Nat
  | .bgsGuard .. | .bgsEdge .. | .htF .. => 1
  | .bgsMerge .. | .bgsNode .. | .bgsMerkle .. | .htH .. => 2
  | .htLeaf l _ _ => htL l.val
@[simp] theorem parents_length (s : Site) : (parents s).length = arity s := by
  cases s <;> first | rfl | simp [parents, arity]
def labelDepth : Label → Nat
  | .inl _ => 0
  | .inr (.bgsGuard _ _ _ step) => 1 + step.val
  | .inr (.bgsMerge _ r _ _) => (14 - r.val) * 100
  | .inr (.bgsEdge _ r _ d _ step) => (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + step.val
  | .inr (.bgsNode _ r _ d _ _) => (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + 16
  | .inr (.bgsMerkle _ h _) => 1500 + h.val
  | .inr (.htF _ _ _ _ step) => 1 + step.val
  | .inr (.htLeaf _ _ _) => 70
  | .inr (.htH _ _ h _) => 71 + h.val
theorem labelDepth_edgeEnd (pos r owner d idx) :
    labelDepth (edgeEnd pos r owner d idx) < (14 - r.val) * 100 + 22 + (3 - d.val) * 18 + 16 := by
  have := cap_le r.isLt d.isLt
  simp only [edgeEnd, labelDepth]; omega
theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) : labelDepth u < labelDepth (.inr s) := by
  cases s with
  | bgsGuard pos ow lf st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨_ | k, hk⟩ <;> simp [guardLabel, labelDepth]
  | bgsMerge pos r ow lf =>
    have hr := r.isLt
    simp only [parents, topEdges, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    all_goals
      refine lt_of_lt_of_le (labelDepth_edgeEnd _ _ _ _ _) ?_
      simp only [labelDepth]; omega
  | bgsEdge pos r ow d idx st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨_ | k, hk⟩
    · have hd := d.isLt; have hl := roundL_le r.val
      simp only [edgeLabel]
      split_ifs with hb h14 <;> simp only [labelDepth] <;> omega
    · simp only [edgeLabel, labelDepth]; omega
  | bgsNode pos r ow d idx hr =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact labelDepth_edgeEnd _ _ _ _ _
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases h with ⟨_ | k, hk⟩ <;> rcases hu with rfl | rfl <;> simp [ownerNode, ownerRoot, labelDepth]
  | htF l tr lf ci st =>
    simp only [parents, List.mem_singleton] at hu; subst hu
    rcases st with ⟨_ | k, hk⟩ <;> simp [chainLabel, labelDepth]
  | htLeaf l tr lf =>
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hu
    have hw := htW_bounds l.val
    obtain ⟨n, hn⟩ : ∃ n, n = htW l.val - 1 := ⟨_, rfl⟩
    have key : ∀ m (hm : m ≤ htW l.val - 1), labelDepth (chainLabel l tr lf c m hm) ≤ m := by
      intro m hm; rcases m with _ | k
      · simp [chainLabel, labelDepth]
      · simp only [chainLabel, labelDepth]; omega
    have := key _ le_rfl
    change _ < 70; omega
  | htH l tr h idx =>
    have key : ∀ k i hk hi, labelDepth (.inr (htNode l tr k i hk hi)) < 71 + k := by
      intro k i hk hi; rcases k with _ | k
      · simp [htNode, labelDepth]
      · simp only [htNode]; split_ifs <;> simp only [labelDepth] <;> omega
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> exact key _ _ _ _
def IsInput (s t : Site) : Prop := .inr s ∈ parents t
theorem isInput_wf : WellFounded IsInput :=
  Subrelation.wf (fun h => labelDepth_parent_lt _ h) (InvImage.wf (fun s : Site => labelDepth (.inr s)) Nat.lt_wfRel.wf)
def siteRed : Site → BitVec 256 → Node
  | .bgsGuard _ _ _ step => if step.val = 0 then step1NodeOf else chainNodeOf
  | .bgsMerge .. | .bgsEdge .. | .htF .. => chainNodeOf
  | .bgsNode _ r _ d _ _ => if r.val = 0 ∧ d.val = 0 then merkleNodeOf 0 else chainNodeOf
  | .bgsMerkle .. | .htLeaf .. => merkleNodeOf 0
  | .htH l _ h _ => merkleNodeOf (htNodeExtra l.val h.val)
def siteQuery : Site → List Node → Query
  | .bgsGuard pos owner leaf step, xs => wireBgsGuard pos.val 14 owner.val 2 leaf.val step.val (xs.getD 0 0)
  | .bgsMerge pos r owner leaf, xs => wireBgsMerge pos.val r.val owner.val leaf.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsEdge pos r owner d idx step, xs => wireBgsGuard pos.val r.val owner.val d.val idx.val step.val (xs.getD 0 0)
  | .bgsNode pos r owner d idx _, xs => wireBgsNode pos.val r.val owner.val d.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsMerkle pos h idx, xs => wireBgsMerkle pos.val h.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf ci step, xs => wireF l.val tree.val leaf.val ci.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf, xs => wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx, xs => wireH l.val tree.val idx.val h.val (xs.getD 0 0) (xs.getD 1 0)
def siteExtra : Site → Nat
  | .htH l _ h _ => htNodeExtra l.val h.val
  | _ => 0
def siteRepQuery : Site → Nat → BitVec 256 → Query
  | .htH l tree h idx, i, x => wireHRep l.val tree.val idx.val h.val i x
  | _, i, x => wireRep 0 0 0 0 0 i x
theorem queryTag_siteQuery (s : Site) (xs : List Node) : queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _
theorem queryTag_siteRepQuery (s : Site) (i : Nat) (x : BitVec 256) : queryTag (siteRepQuery s i x) = TAG_CIRCUIT := by
  cases s <;> exact queryTag_wireRep _ _ _ _ _ _ _
@[simp] theorem blocks_siteRepQuery (s : Site) (i : Nat) (x : BitVec 256) : (siteRepQuery s i x).blocks = 1 := by
  cases s <;> exact blocks_wireRep _ _ _ _ _ _ _
theorem htNodeExtra_le (l k : Nat) : htNodeExtra l k ≤ 1 := by unfold htNodeExtra; split_ifs <;> decide
theorem siteExtra_le (s : Site) : siteExtra s ≤ 1 := by
  cases s <;> first | exact htNodeExtra_le _ _ | exact Nat.zero_le _
theorem siteRed_of_extra {s : Site} (h : 0 < siteExtra s) : siteRed s = merkleNodeOf (siteExtra s) := by
  cases s <;> first | rfl | exact absurd h (lt_irrefl 0)
theorem siteRed_guard (pos ow lf st a) : siteRed (.bgsGuard pos ow lf st) a = ftsRed 14 2 st.val a := by
  unfold siteRed ftsRed; by_cases h : st.val = 0 <;> simp [h]
theorem siteRed_edge (pos r ow d idx st a) : siteRed (.bgsEdge pos r ow d idx st) a = ftsRed r.val d.val st.val a := by
  have hd := d.isLt
  unfold siteRed ftsRed
  rw [if_neg]
  rintro ⟨h1, h2, _⟩
  have h14 : roundL r.val = 2 := by rw [h1]; rfl
  omega
structure CircuitVals where
  gs : GuardSeed → BitVec 128
  st : ChainSeed → Node
  av : Site → BitVec 256
  mv : Site × Nat → BitVec 256
def callAns (v : CircuitVals) (s : Site) (i : Nat) : BitVec 256 := if i = siteExtra s then v.av s else v.mv (s, i)
@[simp] theorem callAns_last (v : CircuitVals) (s : Site) : callAns v s (siteExtra s) = v.av s := if_pos rfl
theorem callAns_zero_of_single (v : CircuitVals) {s : Site} (h : siteExtra s = 0) : callAns v s 0 = v.av s := if_pos h.symm
theorem callAns_of_lt (v : CircuitVals) {s : Site} {i : Nat} (h : i < siteExtra s) : callAns v s i = v.mv (s, i) := if_neg h.ne
def labelNode (v : CircuitVals) : Label → Node
  | .inl (.inl g) => seedNode (v.gs g)
  | .inl (.inr c) => v.st c
  | .inr s => siteRed s (v.av s)
@[simp] theorem labelNode_guard (v : CircuitVals) (g : GuardSeed) : labelNode v (.inl (.inl g)) = seedNode (v.gs g) := rfl
@[simp] theorem labelNode_start (v : CircuitVals) (c : ChainSeed) : labelNode v (.inl (.inr c)) = v.st c := rfl
@[simp] theorem labelNode_site (v : CircuitVals) (s : Site) : labelNode v (.inr s) = siteRed s (v.av s) := rfl
def canonicalQuery (v : CircuitVals) (s : Site) : Query := siteQuery s ((parents s).map (labelNode v))
def topRootSite : Site := .htH 3 ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩
def topChild (b : Fin 2) : Site := htNode 3 ⟨0, by decide⟩ 8 b.val (by decide) (lt_of_lt_of_eq b.isLt (by decide))
theorem parents_topRootSite : parents topRootSite = [.inr (topChild 0), .inr (topChild 1)] := rfl
@[simp] theorem siteExtra_topRootSite : siteExtra topRootSite = 0 := rfl
theorem ne_topRootSite_of_extra {s : Site} (h : 0 < siteExtra s) : s ≠ topRootSite := by rintro rfl; simp at h
def msgChild (w : WotsLeaf) (b : Fin 2) : Site :=
  if h0 : w.l.val = 0 then
    have hp : w.below < 2 ^ 37 := lt_of_lt_of_eq w.below_lt (by rw [h0]; rfl)
    ownerNode ⟨w.below, hp⟩ (posULog w.below - 1) b.val le_rfl (by
      have := posULog_ge w.below
      rw [show posULog w.below - (posULog w.below - 1) = 1 by omega]; exact b.isLt)
  else
    have hl := w.l.isLt
    have hb : w.below < 2 ^ htTreeBits (w.l.val - 1) := lt_of_lt_of_eq w.below_lt (by
      rw [htTreeBits_succ (w.l.val - 1) (by omega), Nat.sub_add_cancel (by omega), Nat.add_comm])
    htNode ⟨w.l.val - 1, by omega⟩ ⟨w.below, hb⟩ (htHeight (w.l.val - 1) - 1) b.val (Nat.sub_le _ _) (by
      have hh := htHeight_cases (w.l.val - 1)
      unfold htWidth
      rw [if_neg (by omega), show htHeight (w.l.val - 1) - (htHeight (w.l.val - 1) - 1) = 1 by omega]; exact b.isLt)
def msgPair (v : CircuitVals) (w : WotsLeaf) : Node × Node := (labelNode v (.inr (msgChild w 0)), labelNode v (.inr (msgChild w 1)))
theorem shallow_lt (l lf : Nat) : shallow l lf < htHeight l := by have := shallow_le l lf; have := htHeight_cases l; omega
def auth0Site (w : WotsLeaf) : Site :=
  htNode w.l w.tree (shallow w.l.val w.leaf.val) (leafIdx w.l.val w.leaf.val ^^^ 1) (shallow_lt _ _).le (by
    have h := leafIdx_lt w.leaf.isLt
    rw [htWidth_eq (shallow_lt _ _)] at h ⊢; exact xor_one_lt h)
def auth0CarryOf (v : CircuitVals) (w : WotsLeaf) : Nat := (auth0Strip w.l.val (labelNode v (.inr (auth0Site w)))).2
def topHalf (lf3 : Nat) : Nat := leafIdx 3 lf3 / 2 ^ (8 - shallow 3 lf3)
def l3CarryOf (v : CircuitVals) (lf3 : Nat) : Nat :=
  (authTopStrip (labelNode v (.inr (topChild (if topHalf lf3 = 0 then 1 else 0))))).2
theorem auth0CarryOf_lt (v : CircuitVals) (w : WotsLeaf) : auth0CarryOf v w < htCarryT w.l.val :=
  Nat.mod_lt _ (by unfold htCarryT; split <;> decide)
theorem l3CarryOf_lt (v : CircuitVals) (lf3 : Nat) : l3CarryOf v lf3 < HMSG_T := Nat.mod_lt _ (by decide)
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite) else siteRed s x = siteRed s (v.av s)
theorem matchesSite_self (v : CircuitVals) (s : Site) : matchesSite v s (v.av s) := by
  unfold matchesSite; split_ifs with hs
  · rw [hs]
  · rfl
theorem matchesSite_of_red {v : CircuitVals} {s : Site} {x : BitVec 256} (hne : s ≠ topRootSite)
    (h : siteRed s x = labelNode v (.inr s)) : matchesSite v s x := by unfold matchesSite; rw [if_neg hne]; exact h
private theorem siteRed_mod_two (s : Site) (x : BitVec 256) : (siteRed s x).toNat % 2 = x.toNat % 2 := by
  have hs : (step1NodeOf x).toNat % 2 = x.toNat % 2 := by rw [step1NodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hc : (chainNodeOf x).toNat % 2 = x.toNat % 2 := by rw [chainNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  have hm : ∀ e, (merkleNodeOf e x).toNat % 2 = x.toNat % 2 := by
    intro e; rw [merkleNodeOf_toNat]; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]; omega
  cases s with
  | bgsGuard _ _ _ st => simp only [siteRed]; split_ifs; exacts [hs, hc]
  | bgsNode _ r _ d _ _ => simp only [siteRed]; split_ifs; exacts [hm 0, hc]
  | bgsMerge | bgsEdge | htF => exact hc
  | bgsMerkle | htLeaf | htH => exact hm _
theorem not_matchesSite_xor (v : CircuitVals) (s : Site) : ¬ matchesSite v s (v.av s ^^^ 1#256) := by
  have hx : ∀ x : BitVec 256, (x ^^^ 1#256).toNat % 2 ≠ x.toNat % 2 := by
    intro x; rw [BitVec.toNat_xor]
    have e := xor_one_eq x.toNat
    change (x.toNat ^^^ 1) % 2 ≠ _
    rw [e]; split_ifs <;> omega
  have hp : ∀ y : BitVec 256, (pkRootOf y).toNat % 2 = y.toNat % 2 := by intro y; simp [pkRootOf, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  unfold matchesSite
  split_ifs with ht
  · subst ht; intro h; exact hx _ ((hp _).symm.trans ((congrArg (fun y => y.toNat % 2) h).trans (hp _)))
  · intro h; exact hx _ ((siteRed_mod_two s _).symm.trans ((congrArg (fun y => y.toNat % 2) h).trans (siteRed_mod_two s _)))
end ShrincsGolfCandidate.S2795.Red
