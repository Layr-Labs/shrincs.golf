import ShrincsGolfCandidate.ShrincsXmssSecurity

/-! A leaf-first loop characterization of canonical Merkle recovery for
arbitrary authentication paths, including adversarial paths. -/
namespace ShrincsGolfCandidate.ShrincsMerkleClimbLoop
open BinaryTree AddressedMerkleTree PerfectMerkleTree
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {Y : Type}

private theorem root_index_congr {s : Skeleton} (hash : SkeletonInternalIndex s → Y → Y → Y)
    (i j : SkeletonLeafIndex s) (node : Y) (auth : List Y)
    (hi : auth.length = i.depth) (hj : auth.length = j.depth) (he : i = j) :
    getPutativeRootAddressedWithHash hash i node ⟨auth, hi⟩ =
      getPutativeRootAddressedWithHash hash j node ⟨auth, hj⟩ := by
  cases he
  rfl

theorem climb_nil (hash : Nat → Nat → Y → Y → Y) (index : Nat) (node : Y) :
    climb hash index node [] = node := rfl

theorem climb_snoc (hash : Nat → Nat → Y → Y → Y) (index : Nat)
    (node sibling : Y) (auth : List Y) :
    climb hash index node (auth ++ [sibling]) =
      if index / 2 ^ auth.length % 2 = 0 then
        hash (auth.length+1) (index / 2^(auth.length+1))
          (climb hash index node auth) sibling
      else hash (auth.length+1) (index / 2^(auth.length+1))
        sibling (climb hash index node auth) := by
  have hd : index / 2^(auth.length+1) = index / 2^auth.length / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hm := Nat.div_add_mod (index / 2^auth.length) 2
  rw [climb_eq hash index node (auth ++ [sibling]) (z := auth.length+1) (by simp)]
  by_cases he : index / 2^auth.length % 2 = 0
  · have hp : 2*(index / 2^(auth.length+1)) = index / 2^auth.length := by omega
    have hi : SkeletonLeafIndex.ofNat (auth.length+1) index =
        .ofLeft (SkeletonLeafIndex.ofNat auth.length index) := if_pos he
    trans getPutativeRootAddressedWithHash
      (nodeHashAt hash (auth.length+1) (index / 2^(auth.length+1)))
      (.ofLeft (SkeletonLeafIndex.ofNat auth.length index)) node
      ⟨(auth ++ [sibling]).reverse, by simp [SkeletonLeafIndex.depth]⟩
    · exact root_index_congr _ _ _ _ _ _ _ hi
    simp only [getPutativeRootAddressedWithHash, nodeHashAt,
      SkeletonInternalIndex.natAddr, hp, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      he, ↓reduceIte, climb]
    rfl
  · have hp : 2*(index / 2^(auth.length+1))+1 = index / 2^auth.length := by omega
    have hi : SkeletonLeafIndex.ofNat (auth.length+1) index =
        .ofRight (SkeletonLeafIndex.ofNat auth.length index) := if_neg he
    trans getPutativeRootAddressedWithHash
      (nodeHashAt hash (auth.length+1) (index / 2^(auth.length+1)))
      (.ofRight (SkeletonLeafIndex.ofNat auth.length index)) node
      ⟨(auth ++ [sibling]).reverse, by simp [SkeletonLeafIndex.depth]⟩
    · exact root_index_congr _ _ _ _ _ _ _ hi
    simp only [getPutativeRootAddressedWithHash, nodeHashAt,
      SkeletonInternalIndex.natAddr, hp, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      he, ↓reduceIte, climb]
    rfl

def run (hash : Nat → Nat → Y → Y → Y) :
    List Y → Nat → Nat → Y → Y
  | [], _, _, value => value
  | sibling :: auth, level, index, value =>
      run hash auth (level+1) (index/2)
        (if index % 2 = 0 then hash (level+1) (index/2) value sibling
          else hash (level+1) (index/2) sibling value)

theorem run_snoc (hash : Nat → Nat → Y → Y → Y) (auth : List Y)
    (level index : Nat) (node sibling : Y) :
    run hash (auth ++ [sibling]) level index node =
      if index / 2^auth.length % 2 = 0 then
        hash (level+auth.length+1) (index / 2^(auth.length+1))
          (run hash auth level index node) sibling
      else hash (level+auth.length+1) (index / 2^(auth.length+1))
        sibling (run hash auth level index node) := by
  induction auth generalizing level index node with
  | nil => simp [run]
  | cons first auth ih =>
      simp only [List.cons_append, run, List.length_cons]
      rw [ih]
      have hd (n : Nat) : index / 2 / 2^n = index / 2^(n+1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      simp only [hd]
      congr 2 <;> omega

/-- Canonical recovery is exactly the ordered loop on the supplied siblings. -/
theorem run_eq_climb (hash : Nat → Nat → Y → Y → Y) (auth : List Y)
    (index : Nat) (node : Y) :
    run hash auth 0 index node = climb hash index node auth := by
  induction auth using List.reverseRecOn with
  | nil => rfl
  | append_singleton auth sibling ih =>
      rw [run_snoc, climb_snoc, ih]
      simp only [Nat.zero_add]

end ShrincsGolfCandidate.ShrincsMerkleClimbLoop
#print axioms ShrincsGolfCandidate.ShrincsMerkleClimbLoop.run_eq_climb
