import ShrincsGolfCandidate.ShrincsForsAuthRoot

/-! Streaming equations for the specification's canonical Merkle authentication routine. -/
namespace ShrincsGolfCandidate.ShrincsMerkleClimb
open BinaryTree AddressedMerkleTree PerfectMerkleTree
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

theorem climb_eq {Y : Type} {m : Type → Type} [Monad m]
    (nodeHash : Nat → Nat → Y → Y → m Y) (idx : Nat) (node : Y) (auth : List Y)
    (z : Nat) (hz : auth.length = z) :
    climbM nodeHash idx node auth =
      getPutativeRootAddressedM
        (fun a => nodeHash (a.natAddr (idx / 2^z)).height (a.natAddr (idx / 2^z)).index)
        (SkeletonLeafIndex.ofNat z idx) node ⟨auth.reverse, by simp [hz]⟩ := by
  subst z
  rfl

private theorem recover_congr {Y : Type} {m : Type → Type} [Monad m] {s : Skeleton}
    (hash : SkeletonInternalIndex s → Y → Y → m Y)
    (i j : SkeletonLeafIndex s) (hij : i = j) (node : Y)
    (p : List.Vector Y i.depth) (q : List.Vector Y j.depth)
    (hp : p.toList = q.toList) :
    getPutativeRootAddressedM hash i node p = getPutativeRootAddressedM hash j node q := by
  subst j
  have he : p = q := Subtype.ext hp
  subst q
  rfl

theorem climb_snoc {Y : Type} {m : Type → Type} [Monad m]
    (nodeHash : Nat → Nat → Y → Y → m Y) (idx : Nat) (node sibling : Y) (auth : List Y) :
    climbM nodeHash idx node (auth ++ [sibling]) = (do
      let child ← climbM nodeHash idx node auth
      if idx / 2^auth.length % 2 = 0 then
        nodeHash (auth.length+1) (idx / 2^(auth.length+1)) child sibling
      else nodeHash (auth.length+1) (idx / 2^(auth.length+1)) sibling child) := by
  have hdiv : idx / 2^(auth.length+1) = idx / 2^auth.length / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (idx / 2^auth.length) 2
  rw [climb_eq nodeHash idx node (auth ++ [sibling]) (auth.length+1) (by simp)]
  unfold climbM
  let k := fun a : SkeletonInternalIndex (Skeleton.perfect (auth.length+1)) =>
    nodeHash (a.natAddr (idx / 2^(auth.length+1))).height
      (a.natAddr (idx / 2^(auth.length+1))).index
  by_cases h : idx / 2^auth.length % 2 = 0
  · trans getPutativeRootAddressedM k (.ofLeft (SkeletonLeafIndex.ofNat auth.length idx))
      node ⟨sibling :: auth.reverse, by simp [SkeletonLeafIndex.depth]⟩
    · apply recover_congr
      · simp [SkeletonLeafIndex.ofNat, h]
      · simp
    · have heven : 2 * (idx / 2^(auth.length+1)) = idx / 2^auth.length := by
        rw [hdiv]; omega
      simp only [k, getPutativeRootAddressedM, SkeletonInternalIndex.natAddr,
        List.Vector.head, List.Vector.tail, h, if_true]
      rw [heven]
  · trans getPutativeRootAddressedM k (.ofRight (SkeletonLeafIndex.ofNat auth.length idx))
      node ⟨sibling :: auth.reverse, by simp [SkeletonLeafIndex.depth]⟩
    · apply recover_congr
      · simp [SkeletonLeafIndex.ofNat, h]
      · simp
    · have hodd : 2 * (idx / 2^(auth.length+1)) + 1 = idx / 2^auth.length := by
        rw [hdiv]; omega
      simp only [k, getPutativeRootAddressedM, SkeletonInternalIndex.natAddr,
        List.Vector.head, List.Vector.tail, h, if_false]
      rw [hodd]

theorem climb_nil {Y : Type} {m : Type → Type} [Monad m]
    (nodeHash : Nat → Nat → Y → Y → m Y) (idx : Nat) (node : Y) :
    climbM nodeHash idx node [] = pure node := rfl

theorem climb_cons {Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (nodeHash : Nat → Nat → Y → Y → m Y) (idx : Nat) (node sibling : Y) (auth : List Y) :
    climbM nodeHash idx node (sibling :: auth) = (do
      let parent ← if idx % 2 = 0 then nodeHash 1 (idx / 2) node sibling
        else nodeHash 1 (idx / 2) sibling node
      climbM (fun z t => nodeHash (z+1) t) (idx / 2) parent auth) := by
  induction auth using List.reverseRecOn with
  | nil =>
    have h := climb_snoc nodeHash idx node sibling []
    simpa only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.div_one,
      Nat.zero_add, Nat.pow_one, climb_nil, pure_bind, bind_pure] using h
  | append_singleton rest last ih =>
    rw [← List.cons_append, climb_snoc, ih]
    simp only [climb_snoc, List.length_cons]
    have hdiv (n : Nat) : idx / 2 / 2^n = idx / 2^(n+1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    simp only [hdiv]
    by_cases hp : idx % 2 = 0 <;> simp only [hp, if_true, if_false, bind_assoc]

end ShrincsGolfCandidate.ShrincsMerkleClimb
#print axioms ShrincsGolfCandidate.ShrincsMerkleClimb.climb_snoc

#print axioms ShrincsGolfCandidate.ShrincsMerkleClimb.climb_cons
