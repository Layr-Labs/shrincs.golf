/-
EXT stream (extraction / classification). Merkle paths at the level of an abstract addressed node function.

`nh e g left right` is the node function at height `e ≥ 1` and index `g` (the address word of ONODE / FNODE
carries both, `big/SPEC.md` section 3); `merkleNode nh leaf e g` is the honest node of height `e` and index
`g` over the leaves `leaf`. `climb` is the verifier's loop of `big/SPEC.md` section 10: from a node of
height `e` and index `u`, with the transmitted path node `sib`, `(left, right) = (sib, node)` if `u` is
odd and `(node, sib)` if even, and the parent has height `e + 1` and index `u / 2`.

`climb_eq_node_cases` (Merkle binding against the honest tree): a climb that ends on the honest node
either started on the honest node with every path node equal to the honest sibling, or one of its node
calls is a **second preimage**: its input pair is not the pair of honest children at its address and its
output is the honest node at its address.

The statement yields second-preimage steps ONLY. In particular a path node that equals an honest sibling
nobody revealed is not an event here, and nothing in this module needs to know which nodes were revealed:
the node classes ONODE / FNODE / FROOT have no guess term (`big/SECURITY.md` section 3, "hidden siblings",
and section 9 item 6).
-/
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

variable {N : Type*}

/-! ### The honest tree and the verifier's climb -/

/-- The honest node of height `e` and index `g`: height 0 is the leaf level, and node `(e + 1, g)` is the
node function at that address on its children `(e, 2g)` and `(e, 2g + 1)`. -/
def merkleNode (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) : ℕ → ℕ → N
  | 0, g => leaf g
  | e + 1, g => nh (e + 1) g (merkleNode nh leaf e (2 * g)) (merkleNode nh leaf e (2 * g + 1))

@[simp] theorem merkleNode_zero (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (g : ℕ) :
    merkleNode nh leaf 0 g = leaf g := rfl

theorem merkleNode_succ (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (e g : ℕ) :
    merkleNode nh leaf (e + 1) g =
      nh (e + 1) g (merkleNode nh leaf e (2 * g)) (merkleNode nh leaf e (2 * g + 1)) := rfl

/-- The index of the sibling of node `u` (`u xor 1`). -/
def sibling (u : ℕ) : ℕ := if u % 2 = 1 then u - 1 else u + 1

/-- One node call: height (at least 1), index, left and right input. -/
structure NodeCall (N : Type*) where
  /-- height of the node that the call computes -/
  height : ℕ
  /-- index of that node within its height -/
  index : ℕ
  /-- left input -/
  left : N
  /-- right input -/
  right : N

/-- The output of a node call. -/
def NodeCall.out (nh : ℕ → ℕ → N → N → N) (c : NodeCall N) : N := nh c.height c.index c.left c.right

/-- The node call of one climb step from the node `x` of height `e` and index `u` with the path node
`sib`: the path node is the left input iff `u` is odd. -/
def climbCall (e u : ℕ) (x sib : N) : NodeCall N :=
  if u % 2 = 1 then ⟨e + 1, u / 2, sib, x⟩ else ⟨e + 1, u / 2, x, sib⟩

/-- One climb step. -/
def climbStep (nh : ℕ → ℕ → N → N → N) (e u : ℕ) (x sib : N) : N := (climbCall e u x sib).out nh

/-- The verifier's climb: `n` levels up from the node `x` of height `e` and index `u`; `path e'` is the
transmitted path node of height `e'`. The result has height `e + n` and index `u / 2 ^ n`. -/
def climb (nh : ℕ → ℕ → N → N → N) (path : ℕ → N) : ℕ → ℕ → ℕ → N → N
  | _, _, 0, x => x
  | e, u, n + 1, x => climb nh path (e + 1) (u / 2) n (climbStep nh e u x (path e))

/-- The node calls of a climb, in order. -/
def climbCalls (nh : ℕ → ℕ → N → N → N) (path : ℕ → N) : ℕ → ℕ → ℕ → N → List (NodeCall N)
  | _, _, 0, _ => []
  | e, u, n + 1, x =>
      climbCall e u x (path e) :: climbCalls nh path (e + 1) (u / 2) n (climbStep nh e u x (path e))

@[simp] theorem climb_zero (nh : ℕ → ℕ → N → N → N) (path : ℕ → N) (e u : ℕ) (x : N) :
    climb nh path e u 0 x = x := rfl

theorem climb_succ (nh : ℕ → ℕ → N → N → N) (path : ℕ → N) (e u n : ℕ) (x : N) :
    climb nh path e u (n + 1) x = climb nh path (e + 1) (u / 2) n (climbStep nh e u x (path e)) := rfl

theorem length_climbCalls (nh : ℕ → ℕ → N → N → N) (path : ℕ → N) (e u n : ℕ) (x : N) :
    (climbCalls nh path e u n x).length = n := by
  induction n generalizing e u x with
  | zero => rfl
  | succ n ih => simp [climbCalls, ih]

theorem climbCall_height (e u : ℕ) (x sib : N) : (climbCall e u x sib).height = e + 1 := by
  unfold climbCall
  split <;> rfl

theorem climbCall_index (e u : ℕ) (x sib : N) : (climbCall e u x sib).index = u / 2 := by
  unfold climbCall
  split <;> rfl

/-- The calls of a climb of `n` levels from height `e` and index `u` compute the nodes of heights
`e + 1, ..., e + n` above the starting node: call `t` has height `e + t + 1` and index `u / 2 ^ (t + 1)`. -/
theorem address_of_mem_climbCalls {nh : ℕ → ℕ → N → N → N} {path : ℕ → N} {e u n : ℕ} {x : N}
    {c : NodeCall N} (hc : c ∈ climbCalls nh path e u n x) :
    ∃ t, t < n ∧ c.height = e + t + 1 ∧ c.index = u / 2 ^ (t + 1) := by
  induction n generalizing e u x with
  | zero => simp [climbCalls] at hc
  | succ n ih =>
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact ⟨0, by omega, by rw [climbCall_height], by rw [climbCall_index]; simp⟩
    · obtain ⟨t, ht, hh, hi⟩ := ih hc'
      refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [hi, Nat.div_div_eq_div_mul, ← pow_succ']

/-! ### Events of a node call with respect to the honest tree -/

/-- The call is on the two honest children of the node at its address. -/
def NodeCall.Honest (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (c : NodeCall N) : Prop :=
  ∃ e, c.height = e + 1 ∧ c.left = merkleNode nh leaf e (2 * c.index) ∧
    c.right = merkleNode nh leaf e (2 * c.index + 1)

/-- **Second preimage** at a node call (`big/SECURITY.md` section 3, rows ONODE / FNODE): the input pair
is not the pair of honest children of the node at this address, and the output is the honest node at
this address. This is the only event of a node call. -/
def NodeCall.SecondPreimage (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (c : NodeCall N) : Prop :=
  ∃ e, c.height = e + 1 ∧
    ¬ (c.left = merkleNode nh leaf e (2 * c.index) ∧ c.right = merkleNode nh leaf e (2 * c.index + 1)) ∧
    c.out nh = merkleNode nh leaf (e + 1) c.index

theorem NodeCall.not_honest_of_secondPreimage {nh : ℕ → ℕ → N → N → N} {leaf : ℕ → N} {c : NodeCall N}
    (h : c.SecondPreimage nh leaf) : ¬ c.Honest nh leaf := by
  obtain ⟨e, he, hne, -⟩ := h
  rintro ⟨e', he', hl, hr⟩
  have : e = e' := by omega
  subst this
  exact hne ⟨hl, hr⟩

/-! ### Merkle binding -/

theorem climbCall_odd {u : ℕ} (h : u % 2 = 1) (e : ℕ) (x sib : N) :
    climbCall e u x sib = ⟨e + 1, u / 2, sib, x⟩ := if_pos h

theorem climbCall_even {u : ℕ} (h : ¬ u % 2 = 1) (e : ℕ) (x sib : N) :
    climbCall e u x sib = ⟨e + 1, u / 2, x, sib⟩ := if_neg h

/-- An odd node is the right child of its parent, and its sibling the left child. -/
theorem children_of_odd {u : ℕ} (h : u % 2 = 1) : 2 * (u / 2) = sibling u ∧ 2 * (u / 2) + 1 = u := by
  unfold sibling
  rw [if_pos h]
  omega

/-- An even node is the left child of its parent, and its sibling the right child. -/
theorem children_of_even {u : ℕ} (h : ¬ u % 2 = 1) : 2 * (u / 2) = u ∧ 2 * (u / 2) + 1 = sibling u := by
  unfold sibling
  rw [if_neg h]
  omega

/-- The honest parent is the climb step on the honest node and its honest sibling. -/
theorem merkleNode_parent (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (e u : ℕ) :
    merkleNode nh leaf (e + 1) (u / 2) =
      climbStep nh e u (merkleNode nh leaf e u) (merkleNode nh leaf e (sibling u)) := by
  rw [merkleNode_succ]
  unfold climbStep
  by_cases h : u % 2 = 1
  · obtain ⟨h1, h2⟩ := children_of_odd h
    rw [h2, h1, climbCall_odd h]
    rfl
  · obtain ⟨h1, h2⟩ := children_of_even h
    rw [h2, h1, climbCall_even h]
    rfl

/-- A climb step on a pair other than (honest node, honest sibling) that outputs the honest parent is a
second preimage. -/
theorem climbCall_secondPreimage (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (e u : ℕ) (x sib : N)
    (hne : ¬ (x = merkleNode nh leaf e u ∧ sib = merkleNode nh leaf e (sibling u)))
    (hout : climbStep nh e u x sib = merkleNode nh leaf (e + 1) (u / 2)) :
    (climbCall e u x sib).SecondPreimage nh leaf := by
  refine ⟨e, climbCall_height e u x sib, ?_, ?_⟩
  · rw [climbCall_index]
    by_cases h : u % 2 = 1
    · obtain ⟨h1, h2⟩ := children_of_odd h
      rw [h2, h1, climbCall_odd h]
      exact fun hh => hne ⟨hh.2, hh.1⟩
    · obtain ⟨h1, h2⟩ := children_of_even h
      rw [h2, h1, climbCall_even h]
      exact hne
  · rw [climbCall_index]
    exact hout

/-- A climb step on the honest node and the honest sibling is an honest call. -/
theorem climbCall_honest (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (e u : ℕ) :
    (climbCall e u (merkleNode nh leaf e u) (merkleNode nh leaf e (sibling u))).Honest nh leaf := by
  refine ⟨e, climbCall_height _ _ _ _, ?_⟩
  rw [climbCall_index]
  by_cases h : u % 2 = 1
  · obtain ⟨h1, h2⟩ := children_of_odd h
    rw [h2, h1, climbCall_odd h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := children_of_even h
    rw [h2, h1, climbCall_even h]
    exact ⟨rfl, rfl⟩

/-- **Merkle binding against the honest tree.** If the climb of `n` levels from the node `x` of height
`e` and index `u` ends on the honest node of height `e + n` and index `u / 2 ^ n`, then either `x` is the
honest node `(e, u)`, every path node used is the honest sibling, and every node call is on its honest
input; or some node call of the climb is a second preimage. -/
theorem climb_eq_node_cases (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (path : ℕ → N) (e u n : ℕ) (x : N)
    (h : climb nh path e u n x = merkleNode nh leaf (e + n) (u / 2 ^ n)) :
    (x = merkleNode nh leaf e u ∧
        (∀ t, t < n → path (e + t) = merkleNode nh leaf (e + t) (sibling (u / 2 ^ t))) ∧
        ∀ c ∈ climbCalls nh path e u n x, c.Honest nh leaf) ∨
      ∃ c ∈ climbCalls nh path e u n x, c.SecondPreimage nh leaf := by
  induction n generalizing e u x with
  | zero =>
    refine Or.inl ⟨by simpa using h, fun t ht => absurd ht (Nat.not_lt_zero t), fun c hc => ?_⟩
    simp [climbCalls] at hc
  | succ n ih =>
    rw [climb_succ] at h
    have hidx : u / 2 ^ (n + 1) = u / 2 / 2 ^ n := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hh : e + (n + 1) = e + 1 + n := by omega
    rw [hidx, hh] at h
    rcases ih (e + 1) (u / 2) _ h with ⟨hx', hpath, hcalls⟩ | ⟨c, hc, hsp⟩
    · by_cases hpair : x = merkleNode nh leaf e u ∧ path e = merkleNode nh leaf e (sibling u)
      · refine Or.inl ⟨hpair.1, fun t ht => ?_, fun c hc => ?_⟩
        · cases t with
          | zero => simpa using hpair.2
          | succ t =>
            have := hpath t (by omega)
            have e1 : e + (t + 1) = e + 1 + t := by omega
            have e2 : u / 2 ^ (t + 1) = u / 2 / 2 ^ t := by
              rw [Nat.div_div_eq_div_mul, ← pow_succ']
            rw [e1, e2]
            exact this
        · rcases List.mem_cons.1 hc with rfl | hc'
          · rw [hpair.1, hpair.2]
            exact climbCall_honest nh leaf e u
          · exact hcalls c hc'
      · exact Or.inr ⟨climbCall e u x (path e), List.mem_cons_self,
          climbCall_secondPreimage nh leaf e u x (path e) hpair hx'⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, hsp⟩

/-- **A different leaf or sibling under the same root gives a second-preimage step** (and nothing else):
if the climb reaches the honest node from anything but the honest node with the honest path, one of its
node calls is a second preimage. -/
theorem climb_secondPreimage_of_ne (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (path : ℕ → N) (e u n : ℕ)
    (x : N) (h : climb nh path e u n x = merkleNode nh leaf (e + n) (u / 2 ^ n))
    (hne : ¬ (x = merkleNode nh leaf e u ∧
      ∀ t, t < n → path (e + t) = merkleNode nh leaf (e + t) (sibling (u / 2 ^ t)))) :
    ∃ c ∈ climbCalls nh path e u n x, c.SecondPreimage nh leaf := by
  rcases climb_eq_node_cases nh leaf path e u n x h with ⟨hx, hpath, -⟩ | hsp
  · exact absurd ⟨hx, hpath⟩ hne
  · exact hsp

/-- The climb from the honest node along the honest path reaches the honest node (completeness of the
honest path; not used by the extraction). -/
theorem climb_honest (nh : ℕ → ℕ → N → N → N) (leaf : ℕ → N) (path : ℕ → N) (e u n : ℕ)
    (hpath : ∀ t, t < n → path (e + t) = merkleNode nh leaf (e + t) (sibling (u / 2 ^ t))) :
    climb nh path e u n (merkleNode nh leaf e u) = merkleNode nh leaf (e + n) (u / 2 ^ n) := by
  induction n generalizing e u with
  | zero => simp
  | succ n ih =>
    have h0 : path e = merkleNode nh leaf e (sibling u) := by simpa using hpath 0 (by omega)
    rw [climb_succ, h0, ← merkleNode_parent, ih (e + 1) (u / 2)]
    · have hidx : u / 2 ^ (n + 1) = u / 2 / 2 ^ n := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      have hh : e + (n + 1) = e + 1 + n := by omega
      rw [hidx, hh]
    · intro t ht
      have := hpath (t + 1) (by omega)
      have e1 : e + (t + 1) = e + 1 + t := by omega
      have e2 : u / 2 ^ (t + 1) = u / 2 / 2 ^ t := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [e1, e2] at this
      exact this

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.climb_eq_node_cases
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.climb_secondPreimage_of_ne
