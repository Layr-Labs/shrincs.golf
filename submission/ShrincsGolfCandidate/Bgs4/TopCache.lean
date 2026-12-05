import ShrincsGolfCandidate.Bgs4.Params

/-!
Full binary tree cache used before the H_MSG trials.  Logical entries (level,index) are represented by heap
indices 1..1023: root 1, the two height-8 nodes 2/3, leaves 512..1023.
Every stored node is reduced with merkleNodeOf; raw roots are retained only as
return values for the existing tree-building refinements.
-/
namespace ShrincsGolfCandidate.Bgs4.TopCache

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4

abbrev Table := (Nat × Nat) → Node

def heapIndex (height level index : Nat) : Nat := 2 ^ (height - level) + index

def build (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256)
  | 0, base => leaf base
  | h + 1, base => do
      let left ← build leaf pair h (2 * base)
      let right ← build leaf pair h (2 * base + 1)
      pair base h (merkleNodeOf left) (merkleNodeOf right)

def buildCached (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) (height : Nat) :
    Nat → Nat → Table → OracleComp HashSpec (BitVec 256 × Table)
  | 0, base, cache => do
      let ans ← leaf base
      return (ans, Function.update cache (0, base) (merkleNodeOf ans))
  | h + 1, base, cache => do
      let left ← buildCached leaf pair height h (2 * base) cache
      let right ← buildCached leaf pair height h (2 * base + 1) left.2
      let ans ← pair base h (merkleNodeOf left.1) (merkleNodeOf right.1)
      return (ans, Function.update right.2 (h + 1, base) (merkleNodeOf ans))

/-- Ignoring the cache leaves the exact original oracle computation, not just
its distribution.  Thus precomputation pays for one full tree, including pads. -/
theorem buildCached_bind_root {α : Type}
    (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) (height : Nat) :
    ∀ h base cache (k : BitVec 256 → OracleComp HashSpec α),
      (buildCached leaf pair height h base cache >>= fun p => k p.1) =
        (build leaf pair h base >>= k) := by
  intro h
  induction h with
  | zero => intro base cache k; simp [buildCached, build, bind_assoc]
  | succ h ih =>
    intro base cache k
    simp only [buildCached, build, bind_assoc, pure_bind]
    trans buildCached leaf pair height h (2 * base) cache >>= fun p =>
      build leaf pair h (2 * base + 1) >>= fun right =>
        pair base h (merkleNodeOf p.1) (merkleNodeOf right) >>= k
    · apply bind_congr
      rintro ⟨left, cL⟩
      simpa only [bind_assoc, pure_bind] using
        ih (2 * base + 1) cL (fun right => pair base h (merkleNodeOf left) (merkleNodeOf right) >>= k)
    · exact ih (2 * base) cache (fun left =>
        build leaf pair h (2 * base + 1) >>= fun right =>
          pair base h (merkleNodeOf left) (merkleNodeOf right) >>= k)

def sibling (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1

def authAt (cache : Table) (height leaf : Nat) : List Node :=
  (List.range height).map fun h => cache (h, sibling (leaf / 2 ^ h))

def auth (cache : Table) (leaf : Nat) : List Node := authAt cache 9 leaf

@[simp] theorem authAt_zero (cache : Table) (leaf : Nat) : authAt cache 0 leaf = [] := rfl

theorem authAt_succ (cache : Table) (h leaf : Nat) :
    authAt cache (h + 1) leaf = authAt cache h leaf ++ [cache (h, sibling (leaf / 2 ^ h))] := by
  simp [authAt, List.range_succ]

theorem sibling_lt_pow {n k : Nat} (hk : 1 ≤ k) (hn : n < 2 ^ k) : sibling n < 2 ^ k := by
  have heven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  unfold sibling
  split_ifs <;> omega

theorem sibling_div_pow_lt {leaf h level : Nat} (hl : leaf < 2 ^ h) (hlevel : level < h) :
    sibling (leaf / 2 ^ level) < 2 ^ (h - level) := by
  apply sibling_lt_pow (by omega)
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show level + (h - level) = h by omega]
  exact hl

def halves (cache : Table) : Bool → Node := fun b => cache (8, if b then 1 else 0)

@[simp] theorem auth_length (cache : Table) (leaf : Nat) : (auth cache leaf).length = 9 := by
  simp [auth, authAt]

theorem heapIndex_lt {height level index : Nat} (hl : level ≤ height)
    (hi : index < 2 ^ (height - level)) : heapIndex height level index < 2 ^ (height + 1) := by
  have hp : 2 ^ (height - level) ≤ 2 ^ height := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  unfold heapIndex
  rw [pow_succ]
  omega

end ShrincsGolfCandidate.Bgs4.TopCache
