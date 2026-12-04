import ShrincsGolfCandidate.W3.Spec.Scheme

/-!
# Wave 3 CPORS (Octopus) Functional Completeness

For any fixed oracle `H : Hash` (evaluated via `evalWithAnswerFn`):
* `cpHarvest_padZero`: unused Octopus auth slots `octSize .. 91` of `cpSign` are zero.
* `cpCanonical_cpSign`: an honest `cpSign` signature on an accepted digest passes `cpCanonical`.
* `cpVerify_honest`: `cpVerify` recovers the exact CPORS root produced by `cpSign`.
* `verifyTrace_honest_of_sign_some`: full Wave 3 scheme functional completeness.
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf OracleComp

/-! ### Honest value tables -/

/-- Honest chain value `x_h` of leaf `g`. -/
def cpChainVal (H : Hash) (pos : BitVec 43) (sk : SecretKey) : Nat → Nat → Bytes 16
  | g, 0 =>
      if g % 2 = 0 then (evalWithAnswerFn H (hashPrf2Cp pos (g / 2) sk)).1
      else (evalWithAnswerFn H (hashPrf2Cp pos (g / 2) sk)).2
  | g, h + 1 => evalWithAnswerFn H (hashCpChain pos g h (cpChainVal H pos sk g h))

/-- Honest node value at height `l`, index `n` (`l = 0` is the leaf `x₂`). -/
def cpNodeVal (H : Hash) (pos : BitVec 43) (sk : SecretKey) : Nat → Nat → Bytes 16
  | 0, g => cpChainVal H pos sk g 2
  | l + 1, n => evalWithAnswerFn H
      (hashCpNode pos (l + 1) n (cpNodeVal H pos sk l (2 * n)) (cpNodeVal H pos sk l (2 * n + 1)))

section
variable (H : Hash) (pos : BitVec 43) (sk : SecretKey)

theorem eval_cpChain (g : Nat) : ∀ (steps start : Nat),
    evalWithAnswerFn H (cpChain pos g start steps (cpChainVal H pos sk g start)) =
      cpChainVal H pos sk g (start + steps)
  | 0, start => by simp [cpChain]
  | steps + 1, start => by
      simp only [cpChain, evalWithAnswerFn_bind]
      rw [show start + (steps + 1) = (start + 1) + steps by omega]
      exact eval_cpChain g steps (start + 1)

theorem cpChainVal_zero_even (k : Nat) :
    cpChainVal H pos sk (2 * k) 0 = (evalWithAnswerFn H (hashPrf2Cp pos k sk)).1 := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [cpChainVal, h1, h2, if_true]

theorem cpChainVal_zero_odd (k : Nat) :
    cpChainVal H pos sk (2 * k + 1) 0 = (evalWithAnswerFn H (hashPrf2Cp pos k sk)).2 := by
  have h1 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [cpChainVal, h1, h2, if_false]

theorem eval_cpLeaf (g : Nat) :
    evalWithAnswerFn H (cpLeaf pos g (cpChainVal H pos sk g 0)) =
      (cpNodeVal H pos sk 0 g, fun h => if h = 0 then cpChainVal H pos sk g 0
        else cpChainVal H pos sk g 1) := by
  simp only [cpLeaf, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

theorem eval_cpTree (t : Nat) : ∀ k : Nat,
    (evalWithAnswerFn H (cpTree pos sk t (k * 2 ^ t))).1 = cpNodeVal H pos sk (t + 1) k ∧
    (∀ g h, 2 * (k * 2 ^ t) ≤ g → g < 2 * (k * 2 ^ t) + 2 ^ (t + 1) → h < 2 →
      (evalWithAnswerFn H (cpTree pos sk t (k * 2 ^ t))).2.chain g h = cpChainVal H pos sk g h) ∧
    (∀ l n, l ≤ t + 1 → 2 * (k * 2 ^ t) ≤ n * 2 ^ l →
      n * 2 ^ l < 2 * (k * 2 ^ t) + 2 ^ (t + 1) →
      (evalWithAnswerFn H (cpTree pos sk t (k * 2 ^ t))).2.node l n = cpNodeVal H pos sk l n) := by
  induction t with
  | zero =>
      intro k
      simp only [Nat.pow_zero, Nat.mul_one, cpTree, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [← cpChainVal_zero_even, ← cpChainVal_zero_odd, eval_cpLeaf, eval_cpLeaf]
      refine ⟨rfl, ?_, ?_⟩
      · intro g h hg1 hg2 hh
        have hg : g = 2 * k ∨ g = 2 * k + 1 := by omega
        have hh' : h = 0 ∨ h = 1 := by omega
        rcases hg with rfl | rfl <;> rcases hh' with rfl | rfl <;> simp
      · intro l n hl h1 h2
        have hl' : l = 0 ∨ l = 1 := by omega
        rcases hl' with rfl | rfl
        · simp only [Nat.pow_zero, Nat.mul_one] at h1 h2
          have hn : n = 2 * k ∨ n = 2 * k + 1 := by omega
          rcases hn with rfl | rfl
          · simp
          · simp
        · simp only [Nat.pow_one] at h1 h2
          have hn : n = k := by omega
          subst hn
          simp only [Nat.one_ne_zero, if_false]
          rfl
  | succ t ih =>
      intro k
      obtain ⟨hL1, hL2, hL3⟩ := ih (2 * k)
      obtain ⟨hR1, hR2, hR3⟩ := ih (2 * k + 1)
      have hK : 0 < 2 ^ t := by positivity
      have hdiv : k * 2 ^ (t + 1) / 2 ^ (t + 1) = k := Nat.mul_div_cancel k (by positivity)
      have hk1 : k * 2 ^ (t + 1) = (2 * k) * 2 ^ t := by rw [Nat.pow_succ]; ring
      have hk2 : 2 * k * 2 ^ t + 2 ^ t = (2 * k + 1) * 2 ^ t := by ring
      simp only [cpTree, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hdiv]
      rw [hk1, hk2, hL1, hR1]
      refine ⟨rfl, ?_, ?_⟩
      · intro g h hg1 hg2 hh
        simp only [Nat.pow_succ] at hg2 hL2 hR2
        split_ifs with hlt
        · exact hL2 g h hg1 (by linarith) hh
        · exact hR2 g h (by linarith) (by linarith) hh
      · intro l n hl h1 h2
        split_ifs with hl2 hlt
        · subst hl2
          have h4 : 2 ^ (t + 1 + 1) = 4 * 2 ^ t := by rw [Nat.pow_succ, Nat.pow_succ]; ring
          rw [h4] at h1 h2
          have ha : k * (4 * 2 ^ t) ≤ n * (4 * 2 ^ t) := by linarith
          have hb : n * (4 * 2 ^ t) < (k + 1) * (4 * 2 ^ t) := by linarith
          have hc := Nat.le_of_mul_le_mul_right ha (by positivity)
          have hd := Nat.lt_of_mul_lt_mul_right hb
          have hn : n = k := by omega
          subst hn
          rfl
        · simp only [Nat.pow_succ] at h2 hL3
          exact hL3 l n (by omega) h1 (by linarith)
        · simp only [Nat.pow_succ] at h2 hR3
          exact hR3 l n (by omega) (by linarith) (by linarith)

/-! ### Pure Octopus combinatorics -/

theorem pairwise_of_ascStrict : ∀ l : List Nat, ascStrict l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
      rw [ascStrict] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := pairwise_of_ascStrict (y :: rest) h.2
      refine List.Pairwise.cons ?_ ih
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h.1
      · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hz)
termination_by l => l.length

theorem octStep_mem : ∀ (l : List Nat) (p : Nat), p ∈ (octStep l).1 → ∃ x ∈ l, p = x / 2
  | [], p, h => by rw [octStep] at h; simp at h
  | [x], p, h => by
      rw [octStep] at h
      simp only [List.mem_singleton] at h
      exact ⟨x, by simp, h⟩
  | x :: y :: rest, p, h => by
      rw [octStep] at h
      split_ifs at h with hxy
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨x, by simp, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := octStep_mem rest p h
          exact ⟨z, by simp [hz], rfl⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨x, by simp, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := octStep_mem (y :: rest) p h
          exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
termination_by l => l.length

theorem octStep_pairwise : ∀ l : List Nat, l.Pairwise (· < ·) → (octStep l).1.Pairwise (· < ·)
  | [], _ => by rw [octStep]; exact List.Pairwise.nil
  | [x], _ => by rw [octStep]; exact List.pairwise_singleton _ _
  | x :: y :: rest, h => by
      rw [octStep]
      have hxy : x < y := List.rel_of_pairwise_cons h (by simp)
      have hy : ∀ z ∈ rest, y < z := fun z hz => List.rel_of_pairwise_cons h.of_cons hz
      split_ifs with he
      · refine List.Pairwise.cons ?_ (octStep_pairwise rest h.of_cons.of_cons)
        intro p hp
        obtain ⟨z, hz, rfl⟩ := octStep_mem rest p hp
        have := hy z hz
        omega
      · refine List.Pairwise.cons ?_ (octStep_pairwise (y :: rest) h.of_cons)
        intro p hp
        obtain ⟨z, hz, rfl⟩ := octStep_mem (y :: rest) p hp
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := hy z hz
          omega
termination_by l => l.length

theorem octStep_ne_nil : ∀ l : List Nat, l ≠ [] → (octStep l).1 ≠ []
  | [], h => absurd rfl h
  | [x], _ => by rw [octStep]; simp
  | x :: y :: rest, _ => by rw [octStep]; split_ifs <;> simp

theorem octHarvestStep_octStep (tab : CpTab) (l : Nat) : ∀ nodes : List Nat,
    (octHarvestStep tab l nodes).1 = (octStep nodes).1 ∧
      (octHarvestStep tab l nodes).2.length = (octStep nodes).2
  | [] => by rw [octHarvestStep, octStep]; simp
  | [x] => by rw [octHarvestStep, octStep]; simp
  | x :: y :: rest => by
      have h1 := octHarvestStep_octStep tab l rest
      have h2 := octHarvestStep_octStep tab l (y :: rest)
      rw [octHarvestStep, octStep]
      split_ifs <;> simp [h1, h2]
termination_by nodes => nodes.length

theorem octHarvestAux_length (tab : CpTab) : ∀ (rem l : Nat) (nodes : List Nat),
    (octHarvestAux tab rem l nodes).length = octSizeAux rem nodes
  | 0, _, _ => by simp [octHarvestAux, octSizeAux]
  | rem + 1, l, nodes => by
      simp only [octHarvestAux, octSizeAux, List.length_append,
        (octHarvestStep_octStep tab l nodes).2, octHarvestAux_length tab rem (l + 1),
        (octHarvestStep_octStep tab l nodes).1]

theorem sibIdx_lt (x K : Nat) (hx : x < 2 * K) : sibIdx x < 2 * K := by
  unfold sibIdx; split_ifs <;> omega

/-! ### Verifier Octopus levels -/

theorem eval_parent_even (l x : Nat) (h : x % 2 = 0) :
    evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l x)
      (cpNodeVal H pos sk l (sibIdx x))) = cpNodeVal H pos sk (l + 1) (x / 2) := by
  show _ = evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l (2 * (x / 2)))
    (cpNodeVal H pos sk l (2 * (x / 2) + 1)))
  unfold sibIdx
  rw [if_pos h, show 2 * (x / 2) = x by omega]

theorem eval_parent_odd (l x : Nat) (h : ¬ x % 2 = 0) :
    evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l (sibIdx x))
      (cpNodeVal H pos sk l x)) = cpNodeVal H pos sk (l + 1) (x / 2) := by
  show _ = evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l (2 * (x / 2)))
    (cpNodeVal H pos sk l (2 * (x / 2) + 1)))
  unfold sibIdx
  rw [if_neg h, show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega]

theorem eval_parent_pair (l x y : Nat) (hxy : x < y) (he : x / 2 = y / 2) :
    evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l x)
      (cpNodeVal H pos sk l y)) = cpNodeVal H pos sk (l + 1) (x / 2) := by
  show _ = evalWithAnswerFn H (hashCpNode pos (l + 1) (x / 2) (cpNodeVal H pos sk l (2 * (x / 2)))
    (cpNodeVal H pos sk l (2 * (x / 2) + 1)))
  rw [show 2 * (x / 2) = x by omega, show x + 1 = y by omega]

theorem eval_octLevel (tab : CpTab) (l : Nat) : ∀ (nodes : List Nat) (rest : List (Bytes 16)),
    nodes.Pairwise (· < ·) →
    (∀ x ∈ nodes, tab.node l (sibIdx x) = cpNodeVal H pos sk l (sibIdx x)) →
    evalWithAnswerFn H (octLevel pos l (nodes.map fun x => (x, cpNodeVal H pos sk l x))
        ((octHarvestStep tab l nodes).2 ++ rest)) =
      ((octHarvestStep tab l nodes).1.map fun p => (p, cpNodeVal H pos sk (l + 1) p), rest)
  | [], rest, _, _ => by
      rw [octHarvestStep]
      simp only [List.map_nil, List.nil_append]
      rw [octLevel]
      simp
  | [x], rest, _, hs => by
      rw [octHarvestStep]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [octLevel]
      simp only [List.headD_cons, List.tail_cons, hs x (by simp)]
      by_cases h0 : x % 2 = 0
      · simp only [h0, if_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          eval_parent_even H pos sk l x h0]
      · simp only [h0, if_false, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
          eval_parent_odd H pos sk l x h0]
  | x :: y :: rest', rest, hp, hs => by
      have hxy : x < y := List.rel_of_pairwise_cons hp (by simp)
      simp only [List.map_cons]
      rw [octHarvestStep]
      split_ifs with he
      · rw [octLevel, if_pos he]
        have ih := eval_octLevel tab l rest' rest hp.of_cons.of_cons
          (fun z hz => hs z (by simp [hz]))
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih, eval_parent_pair H pos sk l x y hxy he,
          List.map_cons]
      · rw [octLevel, if_neg he]
        have ih := eval_octLevel tab l (y :: rest') rest hp.of_cons
          (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        simp only [List.map_cons] at ih
        simp only [List.cons_append, List.headD_cons, List.tail_cons, hs x (by simp)]
        by_cases h0 : x % 2 = 0
        · simp only [h0, if_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            eval_parent_even H pos sk l x h0, ih, List.map_cons]
        · simp only [h0, if_false, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            eval_parent_odd H pos sk l x h0, ih, List.map_cons]
termination_by nodes => nodes.length

theorem eval_octClimb (tab : CpTab) (ht : Nat)
    (htab : ∀ l n, l < ht → n < 2 ^ (ht - l) → tab.node l n = cpNodeVal H pos sk l n) :
    ∀ (rem l : Nat) (nodes : List Nat) (rest : List (Bytes 16)),
    l + rem ≤ ht → nodes.Pairwise (· < ·) → (∀ x ∈ nodes, x < 2 ^ (ht - l)) →
    ∃ ns : List Nat, ns.Pairwise (· < ·) ∧ (∀ x ∈ ns, x < 2 ^ (ht - (l + rem))) ∧
      (nodes ≠ [] → ns ≠ []) ∧
      evalWithAnswerFn H (octClimb pos rem l (nodes.map fun x => (x, cpNodeVal H pos sk l x))
        (octHarvestAux tab rem l nodes ++ rest)) =
        (ns.map fun p => (p, cpNodeVal H pos sk (l + rem) p), rest)
  | 0, l, nodes, rest, _, hp, hb =>
      ⟨nodes, hp, by simpa using hb, id, by simp [octClimb, octHarvestAux]⟩
  | rem + 1, l, nodes, rest, hle, hp, hb => by
      have hpow : 2 ^ (ht - l) = 2 * 2 ^ (ht - (l + 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have hsib : ∀ x ∈ nodes, tab.node l (sibIdx x) = cpNodeVal H pos sk l (sibIdx x) := by
        intro x hx
        apply htab l _ (by omega)
        rw [hpow]; apply sibIdx_lt; rw [← hpow]; exact hb x hx
      have hst := octHarvestStep_octStep tab l nodes
      simp only [octClimb, octHarvestAux, List.append_assoc, evalWithAnswerFn_bind]
      rw [eval_octLevel H pos sk tab l nodes _ hp hsib]
      obtain ⟨ns, h1, h2, h3, h4⟩ := eval_octClimb tab ht htab rem (l + 1)
        (octHarvestStep tab l nodes).1 rest
        (by omega) (by rw [hst.1]; exact octStep_pairwise nodes hp)
        (by
          intro p hp'
          rw [hst.1] at hp'
          obtain ⟨z, hz, rfl⟩ := octStep_mem nodes p hp'
          have := hb z hz
          rw [hpow] at this
          omega)
      have hl : l + (rem + 1) = l + 1 + rem := by omega
      refine ⟨ns, h1, by rw [hl]; exact h2,
        fun hne => h3 (by rw [hst.1]; exact octStep_ne_nil nodes hne), ?_⟩
      rw [hl]
      exact h4

/-! ### Leaves, signing table, and padding -/

theorem eval_cpLeavesV (c : Fin 9 → Bytes 16) : ∀ (fs : List Nat) (j : Nat),
    (∀ i (hi : i < fs.length), c ⟨(j + i) % 9, Nat.mod_lt _ (by decide)⟩ =
      cpChainVal H pos sk (fs[i] / CP_C) (fs[i] % CP_C)) →
    evalWithAnswerFn H (cpLeavesV pos c fs j) =
      fs.map fun f => (f / CP_C, cpNodeVal H pos sk 0 (f / CP_C))
  | [], _, _ => by simp [cpLeavesV]
  | f :: fs, j, hc => by
      have h0 := hc 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      have ih := eval_cpLeavesV c fs (j + 1) (fun i hi => by
        have := hc (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [show j + (i + 1) = j + 1 + i by omega] at this
        exact this)
      have hs : f % CP_C + (CP_C - f % CP_C) = 2 := by unfold CP_C; omega
      simp only [cpLeavesV, evalWithAnswerFn_bind, evalWithAnswerFn_pure, List.map_cons, h0,
        eval_cpChain, hs, ih]
      rfl

private theorem eval_bind_prod_fst {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : β → γ) :
    (evalWithAnswerFn H (do let (a, b) ← c; pure (a, f b))).1 = (evalWithAnswerFn H c).1 := by
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_bind_prod_snd {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : β → γ) :
    (evalWithAnswerFn H (do let (a, b) ← c; pure (a, f b))).2 = f (evalWithAnswerFn H c).2 := by
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_cpSign_fst (sorted : List Nat) :
    (evalWithAnswerFn H (cpSign pos sorted sk)).1 =
      (evalWithAnswerFn H (cpTree pos sk (CP_HEIGHT - 1) 0)).1 :=
  eval_bind_prod_fst H (cpTree pos sk (CP_HEIGHT - 1) 0) (fun tab => cpHarvest tab sorted)

theorem eval_cpSign_snd (sorted : List Nat) :
    (evalWithAnswerFn H (cpSign pos sorted sk)).2 =
      cpHarvest (evalWithAnswerFn H (cpTree pos sk (CP_HEIGHT - 1) 0)).2 sorted :=
  eval_bind_prod_snd H (cpTree pos sk (CP_HEIGHT - 1) 0) (fun tab => cpHarvest tab sorted)

end

theorem cpSorted_lt (d : BitVec 256) : ∀ f ∈ cpSorted d, f < 262144 := by
  intro f hf
  unfold cpSorted at hf
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_ofFn] at hf
  obtain ⟨j, rfl⟩ := hf
  exact (hmsgField d j).isLt

theorem ofFn_getD_eq (L : List (Bytes 16)) (hL : L.length ≤ 92) :
    List.ofFn (fun i : Fin 92 => L.getD i.val 0#128) =
      L ++ List.replicate (92 - L.length) 0#128 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getElem_append]
    split_ifs with h
    · simp [List.getElem?_eq_getElem h]
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem cpHarvest_oct_length (tab : CpTab) (d : BitVec 256) :
    (octHarvestAux tab CP_A 0 ((cpSorted d).map (· / CP_C))).length = octSize (cpIdxs d) := by
  unfold octSize cpIdxs
  exact octHarvestAux_length tab CP_A 0 _

theorem octPadZero_cpHarvest (tab : CpTab) (sorted : List Nat) :
    octPadZero (cpHarvest tab sorted).oct (octSize (sorted.map (· / CP_C))) = true := by
  unfold octPadZero octSize
  rw [List.all_eq_true]
  intro i _
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases hi : i.val < octSizeAux CP_A (sorted.map (· / CP_C))
  · exact Or.inl hi
  · right
    simp only [cpHarvest]
    have hlen : (octHarvestAux tab CP_A 0 (sorted.map (· / CP_C))).length ≤ i.val := by
      rw [octHarvestAux_length]; omega
    simp [List.getD, List.getElem?_eq_none hlen]

/-- Unused Octopus slots in an honest CPORS signature are all zero. -/
theorem cpHarvest_padZero (H : Hash) (pos : BitVec 43) (sk : SecretKey) (d : BitVec 256) :
    octPadZero (evalWithAnswerFn H (cpSign pos (cpSorted d) sk)).2.oct (octSize (cpIdxs d)) =
      true := by
  rw [eval_cpSign_snd]
  unfold cpIdxs
  exact octPadZero_cpHarvest _ (cpSorted d)

/-- An honest CPORS signature on an accepted digest passes `cpCanonical`. -/
theorem cpCanonical_cpSign (H : Hash) (pos : BitVec 43) (sk : SecretKey) (d : BitVec 256)
    (hacc : cpAccept d = true) :
    cpCanonical d (evalWithAnswerFn H (cpSign pos (cpSorted d) sk)).2 = true := by
  simp only [cpCanonical, hacc, cpHarvest_padZero, Bool.and_self]

private theorem cpVerify_honest_gen (H : Hash) (pos : BitVec 43) (sk : SecretKey)
    (t a : Nat) (ha : a = t + 1) (sorted : List Nat)
    (hlen : sorted.length = 9)
    (hflt : ∀ f ∈ sorted, f < 2 * 2 ^ (t + 1))
    (hasc : ascStrict (sorted.map (· / CP_C)) = true)
    (hmsize : octSizeAux a (sorted.map (· / CP_C)) ≤ 92) :
    evalWithAnswerFn H (do
      let leaves ← cpLeavesV pos (fun j : Fin 9 =>
          let f := sorted.getD j.val 0
          (evalWithAnswerFn H (cpTree pos sk t 0)).2.chain (f / CP_C) (f % CP_C)) sorted 0
      let (top, _) ← octClimb pos a 0 leaves
        (List.ofFn fun i : Fin 92 =>
          (octHarvestAux (evalWithAnswerFn H (cpTree pos sk t 0)).2 a 0
            (sorted.map (· / CP_C))).getD i.val 0#128)
      pure (top.headD (0, 0#128)).2) = (evalWithAnswerFn H (cpTree pos sk t 0)).1 := by
  subst ha
  have htree := eval_cpTree H pos sk t 0
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at htree
  generalize evalWithAnswerFn H (cpTree pos sk t 0) = tr at htree ⊢
  obtain ⟨hroot, hchain, hnode⟩ := htree
  let idxs := sorted.map (· / CP_C)
  have hleaves :
      evalWithAnswerFn H (cpLeavesV pos (fun j =>
          let f := sorted.getD j.val 0
          tr.2.chain (f / CP_C) (f % CP_C)) sorted 0) =
        idxs.map (fun x => (x, cpNodeVal H pos sk 0 x)) := by
    rw [eval_cpLeavesV H pos sk]
    · simp only [idxs, List.map_map, Function.comp_def]
    · intro i hi
      have hi9 : i < 9 := hlen ▸ hi
      have hmod : (0 + i) % 9 = i := by omega
      simp only [hmod, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hfi : sorted[i] < 2 * 2 ^ (t + 1) := hflt _ (List.getElem_mem hi)
      exact hchain _ _ (Nat.zero_le _) (by unfold CP_C; omega) (by unfold CP_C; omega)
  have htab : ∀ l n, l < t + 1 → n < 2 ^ (t + 1 - l) →
      tr.2.node l n = cpNodeVal H pos sk l n := by
    intro l n hl hn
    apply hnode l n (by omega) (Nat.zero_le _)
    have hmul : n * 2 ^ l < 2 ^ (t + 1 - l) * 2 ^ l :=
      Nat.mul_lt_mul_of_pos_right hn (by positivity)
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
    exact hmul
  have hoct_len : (octHarvestAux tr.2 (t + 1) 0 idxs).length ≤ 92 := by
    rw [octHarvestAux_length]; exact hmsize
  have hofFn :
      List.ofFn (fun i : Fin 92 => (octHarvestAux tr.2 (t + 1) 0 idxs).getD i.val 0#128) =
        octHarvestAux tr.2 (t + 1) 0 idxs ++
          List.replicate (92 - (octHarvestAux tr.2 (t + 1) 0 idxs).length) 0#128 :=
    ofFn_getD_eq _ hoct_len
  have hidxs_lt : ∀ x ∈ idxs, x < 2 ^ (t + 1 - 0) := by
    intro x hx
    simp only [idxs, List.mem_map] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    have hfi := hflt f hf
    simp only [Nat.sub_zero]
    unfold CP_C; omega
  obtain ⟨ns, _, hns_lt, hns_ne, hclimb⟩ :=
    eval_octClimb H pos sk tr.2 (t + 1) htab (t + 1) 0 idxs
      (List.replicate (92 - (octHarvestAux tr.2 (t + 1) 0 idxs).length) 0#128)
      (by omega) (pairwise_of_ascStrict _ hasc) hidxs_lt
  have hidxs_ne : idxs ≠ [] := by
    intro hempty
    have := congrArg List.length hempty
    simp only [idxs, List.length_map, hlen, List.length_nil] at this
    omega
  have hns_nonempty : ns ≠ [] := hns_ne hidxs_ne
  cases ns with
  | nil => exact absurd rfl hns_nonempty
  | cons x xs =>
      have hx0 : x = 0 := by
        have := hns_lt x (by simp)
        simp only [Nat.zero_add, Nat.sub_self, Nat.pow_zero] at this
        omega
      subst hx0
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [hleaves, hofFn, hclimb]
      simp only [List.map_cons, List.headD_cons, Nat.zero_add]
      exact hroot.symm

private theorem cpAccept_eq (d : BitVec 256) :
    cpAccept d =
      (powGood d && ascStrict (cpIdxs d) && decide (octSize (cpIdxs d) ≤ CP_MMAX)) := rfl

private theorem cpIdxs_eq (d : BitVec 256) : cpIdxs d = (cpSorted d).map (· / CP_C) := rfl

private theorem octSize_eq (l : List Nat) : octSize l = octSizeAux CP_A l := rfl

private theorem cpVerify_eq (pos : BitVec 43) (sorted : List Nat) (sig : CpSig) :
    cpVerify pos sorted sig = (do
      let leaves ← cpLeavesV pos sig.chain sorted 0
      let (top, _) ← octClimb pos CP_A 0 leaves (List.ofFn sig.oct)
      pure (top.headD (0, 0#128)).2) := rfl

private theorem cpHarvest_chain (tab : CpTab) (sorted : List Nat) :
    (cpHarvest tab sorted).chain = fun j =>
      let f := sorted.getD j.val 0
      tab.chain (f / CP_C) (f % CP_C) := rfl

private theorem cpHarvest_oct (tab : CpTab) (sorted : List Nat) :
    (cpHarvest tab sorted).oct = fun i =>
      (octHarvestAux tab CP_A 0 (sorted.map (· / CP_C))).getD i.val 0#128 := rfl

private theorem cpVerify_honest_aux (H : Hash) (pos : BitVec 43) (sk : SecretKey) (d : BitVec 256)
    (hacc : cpAccept d = true) :
    evalWithAnswerFn H (cpVerify pos (cpSorted d)
        (evalWithAnswerFn H (cpSign pos (cpSorted d) sk)).2) =
      (evalWithAnswerFn H (cpSign pos (cpSorted d) sk)).1 := by
  rw [cpAccept_eq, octSize_eq, cpIdxs_eq] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨⟨_, hasc⟩, hmsize⟩ := hacc
  rw [eval_cpSign_fst, eval_cpSign_snd, cpVerify_eq, cpHarvest_chain, cpHarvest_oct]
  exact cpVerify_honest_gen H pos sk (CP_HEIGHT - 1) CP_A (by decide) (cpSorted d)
    (cpSorted_length d)
    (fun f hf => lt_of_lt_of_eq (cpSorted_lt d f hf) (by decide))
    hasc hmsize

/-- **CPORS functional completeness:** for any fixed oracle `H` and accepted digest `d`,
`cpVerify` recovers the exact CPORS root produced by `cpSign`. -/
theorem cpVerify_honest (H : Hash) (pos : BitVec 43) (sk : SecretKey) (d : BitVec 256)
    (hacc : cpAccept d = true) :
    let res := evalWithAnswerFn H (cpSign pos (cpSorted d) sk)
    evalWithAnswerFn H (cpVerify pos (cpSorted d) res.2) = res.1 :=
  cpVerify_honest_aux H pos sk d hacc

private theorem verifyTrace_honest_core (H : Hash) (pk : PublicKey) (msg : Message)
    (rlo : Bytes 16) (rhc : Bytes 4) (d : BitVec 256)
    (cpRoot : Bytes 16) (cpSig : CpSig) (htSig : HtSig)
    (hhmsg : evalWithAnswerFn H (hashHmsg rlo rhc msg) = d)
    (hcan : cpCanonical d cpSig = true)
    (hcp : evalWithAnswerFn H (cpVerify (hmsgPos d) (cpSorted d) cpSig) = cpRoot)
    (hht : (evalWithAnswerFn H (htVerify (hmsgPos d) cpRoot htSig)).1 = some pk) :
    (evalWithAnswerFn H (verifyTrace msg pk (encodeSig ⟨rlo, cpSig, htSig, rhc⟩))).output =
      some () := by
  simp only [verifyTrace, decodeSig_encodeSig, evalWithAnswerFn_bind, hhmsg, hcan,
    Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hcp, hht]
  simp only [evalWithAnswerFn_pure, beq_self_eq_true, ite_true]

/-- **Full Wave 3 scheme functional completeness:** for any fixed oracle `H`, secret key `sk`, and
message `msg`, whenever `signTrace` returns `some sig`, `verifyTrace` accepts `(msg, pk, sig)` for
`pk = keygenCore`. -/
theorem verifyTrace_honest_of_sign_some (H : Hash) (sk : SecretKey) (msg : Message)
    (sig : Bytes SIG_BYTES)
    (hsign : (evalWithAnswerFn H (signTrace sk msg)).output = some sig) :
    (evalWithAnswerFn H (verifyTrace msg (evalWithAnswerFn H (keygenCore sk)) sig)).output =
      some () := by
  simp only [signTrace, evalWithAnswerFn_bind] at hsign
  set r := evalWithAnswerFn H (hashR sk msg)
  cases hg : (evalWithAnswerFn H (hmsgGrind msg r.1 r.2)).1 with
  | none =>
      rw [hg] at hsign
      simp only [evalWithAnswerFn_pure] at hsign
      cases hsign
  | some p =>
      rcases p with ⟨ctr, d⟩
      have ⟨hhmsg, hacc⟩ := eval_hmsgGrindLoop_some H msg r.1 r.2 T_CPORS 0 ctr d hg
      rw [hg] at hsign
      simp only [evalWithAnswerFn_bind] at hsign
      cases hht : (evalWithAnswerFn H (htSign sk (hmsgPos d)
          (evalWithAnswerFn H (cpSign (hmsgPos d) (cpSorted d) sk)).1)).1 with
      | none =>
          rw [hht] at hsign
          simp only [evalWithAnswerFn_pure] at hsign
          cases hsign
      | some htSig =>
          rw [hht] at hsign
          simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsign
          subst hsign
          exact verifyTrace_honest_core H (evalWithAnswerFn H (keygenCore sk)) msg
            r.1 (rhcOf r.2 ctr) d
            (evalWithAnswerFn H (cpSign (hmsgPos d) (cpSorted d) sk)).1
            (evalWithAnswerFn H (cpSign (hmsgPos d) (cpSorted d) sk)).2
            htSig hhmsg
            (cpCanonical_cpSign H (hmsgPos d) sk d hacc)
            (cpVerify_honest H (hmsgPos d) sk d hacc)
            (htVerify_honest H sk (hmsgPos d) _ htSig hht)


end ShrincsGolfCandidate.W3.Spec
