import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2871 joint counter code (S 2843)

The four hypertree counters are `c_l = k_l * 2^18 + r_l`. The high parts `k = (k0, k1, k2, k3)` (`k0, k1, k2 < 32`,
`k3 < 16` from the per-layer caps) are sent as one joint index `j < JOINT_NA = 15290`: the position of `k` in
`jointList`, the list of all `k` in the box with `18996 k0 + 20424 k1 + 18956 k2 + 23135 k3 ≤ 460124`
(`Spec.JointOK`), in lexicographic order with `k3` fastest. `jointList` is built from the per-prefix column
heights `jointCol a b c` (the sign program's `JS` table) so that the kernel evaluates only `32^3` heights.

Main facts: `jointList_length` (= 15290), `mem_jointList_iff` (box and weight bound), `jointList_nodup`, and the
rank/unrank round trips `jointUnrank_jointRank`, `jointRank_jointUnrank`.
-/

namespace ShrincsGolfCandidate.F5_2871.JointCode

open ShrincsGolfCandidate.F5_2871.Spec

/-- The joint weight of `k`: `18996 k0 + 20424 k1 + 18956 k2 + 23135 k3` (the weights are `minAccept`). -/
def jointW (k : Nat × Nat × Nat × Nat) : Nat :=
  18996 * k.1 + 20424 * k.2.1 + 18956 * k.2.2.1 + 23135 * k.2.2.2

/-- Number of valid `k3` for the prefix `(a, b, c)`: `0` if the prefix alone is over `JOINT_THETA`, else
`min 16 ((JOINT_THETA - prefix weight) / 23135 + 1)`. -/
def jointCol (a b c : Nat) : Nat :=
  if 18996 * a + 20424 * b + 18956 * c ≤ JOINT_THETA then
    min 16 ((JOINT_THETA - (18996 * a + 20424 * b + 18956 * c)) / 23135 + 1)
  else 0

/-- All valid `k` in lexicographic order (`k3` fastest). -/
def jointList : List (Nat × Nat × Nat × Nat) :=
  (List.range 32).flatMap fun a => (List.range 32).flatMap fun b => (List.range 32).flatMap fun c =>
    (List.range (jointCol a b c)).map fun d => (a, b, c, d)

/-- Rank (the joint index) of `k`. -/
def jointRank (k : Nat × Nat × Nat × Nat) : Nat := jointList.idxOf k

/-- Unrank: entry `j` of `jointList` (`(0,0,0,0)` out of range). -/
def jointUnrank (j : Nat) : Nat × Nat × Nat × Nat := jointList.getD j (0, 0, 0, 0)

/-- `k` of four counters: `c_l >>> 18`. -/
def jointK (c0 c1 c2 c3 : Nat) : Nat × Nat × Nat × Nat :=
  (c0 / 2 ^ JOINT_LOW_BITS, c1 / 2 ^ JOINT_LOW_BITS, c2 / 2 ^ JOINT_LOW_BITS, c3 / 2 ^ JOINT_LOW_BITS)

set_option maxRecDepth 100000 in
theorem jointList_length : jointList.length = JOINT_NA := by
  unfold JOINT_NA
  decide +kernel

theorem lt_jointCol_iff (a b c d : Nat) :
    d < jointCol a b c ↔ d < 16 ∧ jointW (a, b, c, d) ≤ JOINT_THETA := by
  unfold jointCol jointW JOINT_THETA
  dsimp only
  split_ifs with h
  · rw [Nat.lt_min]
    generalize hR : 460124 - (18996 * a + 20424 * b + 18956 * c) = R
    have key : d < R / 23135 + 1 ↔ d * 23135 ≤ R := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide : 0 < 23135)]
    rw [key]
    omega
  · constructor
    · intro hd; exact absurd hd (Nat.not_lt_zero _)
    · intro ⟨_, hw⟩; omega

theorem mem_jointList_iff (k : Nat × Nat × Nat × Nat) :
    k ∈ jointList ↔
      k.1 < 32 ∧ k.2.1 < 32 ∧ k.2.2.1 < 32 ∧ k.2.2.2 < 16 ∧ jointW k ≤ JOINT_THETA := by
  rcases k with ⟨a, b, c, d⟩
  simp only [jointList, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, d', hd, rfl, rfl, rfl, rfl⟩
    have := (lt_jointCol_iff a' b' c' d').1 hd
    exact ⟨ha, hb, hc, this.1, this.2⟩
  · rintro ⟨ha, hb, hc, hd, hw⟩
    exact ⟨a, ha, b, hb, c, hc, d, (lt_jointCol_iff a b c d).2 ⟨hd, hw⟩, rfl, rfl, rfl, rfl⟩

/-- Lexicographic key, strictly increasing along `jointList`. -/
def jointKey (k : Nat × Nat × Nat × Nat) : Nat := k.1 * 16384 + k.2.1 * 512 + k.2.2.1 * 16 + k.2.2.2

set_option maxRecDepth 100000 in
theorem jointList_key_chain : List.IsChain (· < ·) (jointList.map jointKey) := by
  decide +kernel

theorem jointList_nodup : jointList.Nodup := by
  have hp : (jointList.map jointKey).Pairwise (· < ·) := List.isChain_iff_pairwise.mp jointList_key_chain
  have hn : (jointList.map jointKey).Nodup := hp.imp (fun h => Nat.ne_of_lt h)
  exact hn.of_map _

private theorem getD_eq (j : Nat) (hl : j < jointList.length) :
    jointList.getD j (0, 0, 0, 0) = jointList[j] := by
  simp [List.getD_eq_getElem?_getD, hl]

theorem jointUnrank_mem (j : Nat) (hj : j < JOINT_NA) : jointUnrank j ∈ jointList := by
  have hl : j < jointList.length := by rw [jointList_length]; exact hj
  unfold jointUnrank
  rw [getD_eq _ hl]
  exact List.getElem_mem hl

theorem jointRank_lt (k : Nat × Nat × Nat × Nat) (hk : k ∈ jointList) : jointRank k < JOINT_NA := by
  rw [← jointList_length]
  exact List.idxOf_lt_length_of_mem hk

theorem jointUnrank_jointRank (k : Nat × Nat × Nat × Nat) (hk : k ∈ jointList) :
    jointUnrank (jointRank k) = k := by
  have hl : jointRank k < jointList.length := List.idxOf_lt_length_of_mem hk
  unfold jointUnrank
  rw [getD_eq _ hl]
  exact List.getElem_idxOf hl

theorem jointRank_jointUnrank (j : Nat) (hj : j < JOINT_NA) : jointRank (jointUnrank j) = j := by
  have hl : j < jointList.length := by rw [jointList_length]; exact hj
  unfold jointRank jointUnrank
  rw [getD_eq _ hl]
  exact jointList_nodup.idxOf_getElem j hl

/-- `JointOK` of four counters below the caps is membership of their high parts in `jointList`. -/
theorem jointK_mem_iff (c0 c1 c2 c3 : Nat) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23)
    (h3 : c3 < 2 ^ 22) : jointK c0 c1 c2 c3 ∈ jointList ↔ JointOK c0 c1 c2 c3 = true := by
  rw [mem_jointList_iff]
  unfold jointK JointOK jointW JOINT_LOW_BITS
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, _, hw⟩; exact hw
  · intro hw
    refine ⟨?_, ?_, ?_, ?_, hw⟩ <;> omega

end ShrincsGolfCandidate.F5_2871.JointCode

#print axioms ShrincsGolfCandidate.F5_2871.JointCode.jointList_length
#print axioms ShrincsGolfCandidate.F5_2871.JointCode.jointList_nodup
#print axioms ShrincsGolfCandidate.F5_2871.JointCode.jointRank_jointUnrank
#print axioms ShrincsGolfCandidate.F5_2871.JointCode.jointUnrank_jointRank
#print axioms ShrincsGolfCandidate.F5_2871.JointCode.jointK_mem_iff
