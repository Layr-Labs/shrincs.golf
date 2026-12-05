import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Eval

/-!
# RHO-B1 · generic correctness of the kernel DFS evaluators

`dfs1` / `pdfs` (`Eval.lean`) are shown to equal a *semantic recursion* `Phi` summed over the kept
codewords (single) or kept codeword pairs (pair, target `max(e1, e2)`).  Everything is stated for
`(pos, neg)` pairs of naturals, exactly as the evaluators compute them; `sg s` puts a sign on a pair.

* `dfs1_spec`: `dfs1 leaf (rows k n) k ⟨[a], [q], D, fs, s⟩ = sg s (Σ_{r ∈ q} Phi (L r) (digs r) k n a D fs)`.
* `pdfs_spec`: `pdfs leaf (rows k n) k ⟨[a], [q1], [q2], D, s⟩ = sg s (Σ_{r1 ∈ q1} Σ_{r2 ∈ q2} Phi … (emx r1 r2) …)`.

Here `[p]` is `bitsOf keptList p` (EXT-4 spread bitsets).  Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-! ### 0. Signed pairs -/

def swp (p : Nat × Nat) : Nat × Nat := (p.2, p.1)
def sg (s : Bool) (p : Nat × Nat) : Nat × Nat := if s then p else swp p

theorem add2_eq (a b : Nat × Nat) : add2 a b = a + b := rfl

theorem swp_add (a b : Nat × Nat) : swp (a + b) = swp a + swp b := rfl
theorem swp_zero : swp 0 = 0 := rfl
theorem swp_swp (a : Nat × Nat) : swp (swp a) = a := rfl
theorem sg_add (s : Bool) (a b : Nat × Nat) : sg s (a + b) = sg s a + sg s b := by
  cases s <;> rfl
theorem sg_zero (s : Bool) : sg s 0 = 0 := by cases s <;> rfl
theorem sg_not (s : Bool) (a : Nat × Nat) : sg (!s) a = sg s (swp a) := by cases s <;> rfl
theorem sgnPair_eq (s : Bool) (w0 w1 : Nat) : sgnPair s w0 w1 = sg s (w0, w1) := by cases s <;> rfl

theorem sum_sg_swp (s : Bool) (l : List Nat) (F : Nat → Nat × Nat) :
    (l.map fun c => sg s (swp (F c))).sum = sg s (swp (l.map F).sum) := by
  induction l with
  | nil => cases s <;> rfl
  | cons c l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, swp_add, sg_add]

theorem swp_list_sum (l : List (Nat × Nat)) : swp l.sum = (l.map swp).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.sum_cons, List.map_cons, swp_add, ih]

/-! ### 1. Counting over the kept list -/

/-- Number of kept codewords (ranks) satisfying `p`. -/
def cnt (p : Nat → Bool) : Nat := keptList.countP p

/-- `Σ_{r ∈ keptList, q r} f r` (pairs). -/
def ksum (q : Nat → Bool) (f : Nat → Nat × Nat) : Nat × Nat := ((keptList.filter q).map f).sum

theorem pop_kl (p : Nat → Bool) : pop (bitsOf keptList p) = cnt p :=
  pop_bitsOf keptList p (by rw [keptList_length]; decide)

theorem cnt_zero_of_bits {p : Nat → Bool} (h : bitsOf keptList p = 0) : cnt p = 0 := by
  rw [← pop_kl, h]; rfl

theorem bitsOf_congr (l : List Nat) {p p' : Nat → Bool} (h : ∀ r ∈ l, p r = p' r) :
    bitsOf l p = bitsOf l p' := by
  unfold bitsOf; congr 1; apply List.map_congr_left; intro r hr; rw [h r hr]

theorem land_kl (p q : Nat → Bool) :
    bitsOf keptList p &&& bitsOf keptList q = bitsOf keptList (fun r => p r && q r) :=
  bitsOf_land _ _ _

theorem digNat_cap (r k : Nat) (hk : k < 7) : digNat r k ≤ bgsCap k := by
  unfold digNat
  split_ifs with h1
  · exact bgsUnrank_cap ⟨r, h1⟩ ⟨k, hk⟩
  · omega

theorem ones_kl : tbLit.ones = bitsOf keptList (fun _ => true) := tbLit_valid.1

theorem pqP_kl {k c : Nat} (hk : k < 7) (h1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqP pqLit k c = bitsOf keptList (fun r => decide (digNat r k < c)) :=
  pqP_mkPQ tbLit_valid hk h1 hc

theorem pqQ_kl {k c : Nat} (hk : k < 7) (h1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqQ pqLit k c = bitsOf keptList (fun r => decide (digNat r k = c)) :=
  pqQ_mkPQ tbLit_valid hk h1 hc

theorem leB_kl {k c : Nat} (hk : k < 7) (h1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    leB k c = bitsOf keptList (fun r => decide (digNat r k ≤ c)) := by
  unfold leB
  split_ifs with h
  · rw [ones_kl]; apply bitsOf_congr; intro r _
    have := digNat_cap r k hk; simp only [true_eq_decide_iff]; omega
  · rw [pqP_kl hk (by omega) (by omega)]; apply bitsOf_congr; intro r _
    simp only [decide_eq_decide]; omega

theorem cnt_and_le (a b : Nat → Bool) : cnt (fun r => a r && b r) ≤ cnt a := by
  unfold cnt
  exact List.countP_mono_left (fun r _ h => by simp only [Bool.and_eq_true] at h; exact h.1)

theorem ksum_eq_zero_of_cnt {q : Nat → Bool} (h : cnt q = 0) (f : Nat → Nat × Nat) : ksum q f = 0 := by
  unfold ksum
  have : keptList.filter q = [] := by
    unfold cnt at h
    rw [List.countP_eq_length_filter] at h; exact List.eq_nil_of_length_eq_zero h
  rw [this]; rfl

theorem ksum_add (q : Nat → Bool) (f g : Nat → Nat × Nat) :
    ksum q (fun r => f r + g r) = ksum q f + ksum q g := by
  unfold ksum; rw [List.sum_map_add]

theorem ksum_swp (q : Nat → Bool) (f : Nat → Nat × Nat) : ksum q (fun r => swp (f r)) = swp (ksum q f) := by
  unfold ksum; rw [swp_list_sum, List.map_map]; rfl

theorem ksum_zero (q : Nat → Bool) : ksum q (fun _ => 0) = 0 := by
  unfold ksum; simp

theorem ksum_congr {q : Nat → Bool} {f g : Nat → Nat × Nat} (h : ∀ r, q r = true → f r = g r) :
    ksum q f = ksum q g := by
  unfold ksum; congr 1; apply List.map_congr_left; intro r hr
  exact h r (List.of_mem_filter hr)

theorem sum_filter_and (l : List Nat) (q p : Nat → Bool) (f : Nat → Nat × Nat) :
    ((l.filter fun r => q r && p r).map f).sum = ((l.filter q).map fun r => if p r then f r else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hq : q x <;> by_cases hp : p x <;> simp [List.filter_cons, hq, hp, ih]

theorem ksum_and (q p : Nat → Bool) (f : Nat → Nat × Nat) :
    ksum (fun r => q r && p r) f = ksum q (fun r => if p r then f r else 0) :=
  sum_filter_and keptList q p f

theorem ksum_ite (q : Nat → Bool) (P : Prop) [Decidable P] (f : Nat → Nat × Nat) :
    (if P then ksum q f else 0) = ksum q (fun r => if P then f r else 0) := by
  split_ifs
  · rfl
  · exact (ksum_zero q).symm

theorem ksum_list_sum (q : Nat → Bool) (cs : List Nat) (G : Nat → Nat → Nat × Nat) :
    (cs.map fun c => ksum q (G c)).sum = ksum q (fun r => (cs.map fun c => G c r).sum) := by
  induction cs with
  | nil => simp [ksum_zero]
  | cons c cs ih => simp only [List.map_cons, List.sum_cons, ih, ← ksum_add]

/-- `Σ_{c ∈ [s, s+n)} [d = c] · g c = [s ≤ d < s+n] · g d`. -/
theorem sum_range'_ite (g : Nat → Nat × Nat) (d : Nat) : ∀ (n s : Nat),
    ((List.range' s n).map fun c => if d = c then g c else 0).sum = if s ≤ d ∧ d < s + n then g d else 0
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_range'_ite g d n (s + 1)]
    by_cases h1 : d = s
    · subst h1; rw [if_pos rfl, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : s + 1 ≤ d ∧ d < s + 1 + n
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem sum_range'1_ite (g : Nat → Nat × Nat) (cap d : Nat) (h : d ≤ cap) :
    ((List.range' 1 cap).map fun c => if d = c then g c else 0).sum = if 1 ≤ d then g d else 0 := by
  rw [sum_range'_ite]
  by_cases h1 : 1 ≤ d
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg h1]

/-- Single split: `Σ_c Σ_{r ∈ q, d_k r = c} G c r = Σ_{r ∈ q} [1 ≤ d_k r] G (d_k r) r`. -/
theorem ksum_split1 (q : Nat → Bool) (k : Nat) (hk : k < 7) (G : Nat → Nat → Nat × Nat) :
    ((List.range' 1 (bgsCap k)).map fun c => ksum (fun r => q r && decide (digNat r k = c)) (G c)).sum =
      ksum q (fun r => if 1 ≤ digNat r k then G (digNat r k) r else 0) := by
  simp only [ksum_and]
  rw [ksum_list_sum]
  apply ksum_congr; intro r _
  have := sum_range'1_ite (fun c => G c r) (bgsCap k) (digNat r k) (digNat_cap r k hk)
  rw [← this]; congr 1; apply List.map_congr_left; intro c _
  by_cases h : digNat r k = c <;> simp [h]

/-- Pair split (`max` case A / case B): exactly one of `(d1 = c ∧ d2 ≤ c)`, `(d1 < c ∧ d2 = c)` holds
for `c = max d1 d2`, none for other `c`. -/
theorem split2_key (d1 d2 c : Nat) (x : Nat × Nat) :
    ((if d1 = c then (if d2 ≤ c then x else 0) else 0) + (if d1 < c then (if d2 = c then x else 0) else 0)) =
      (if max d1 d2 = c then x else 0) := by
  rcases le_total d1 d2 with h | h
  · rw [max_eq_right h]
    split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)
  · rw [max_eq_left h]
    split_ifs <;> first | rfl | (simp; done) | (exfalso; omega)

theorem ksum_split2 (q1 q2 : Nat → Bool) (k : Nat) (hk : k < 7) (G : Nat → Nat → Nat → Nat × Nat) :
    ((List.range' 1 (bgsCap k)).map fun c =>
        ksum (fun r => q1 r && decide (digNat r k = c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k ≤ c)) (G c r1)) +
          ksum (fun r => q1 r && decide (digNat r k < c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k = c)) (G c r1))).sum =
      ksum q1 (fun r1 => ksum q2 (fun r2 =>
        if 1 ≤ max (digNat r1 k) (digNat r2 k) then G (max (digNat r1 k) (digNat r2 k)) r1 r2 else 0)) := by
  have hsplit : ∀ c, ksum (fun r => q1 r && decide (digNat r k = c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k ≤ c)) (G c r1)) +
          ksum (fun r => q1 r && decide (digNat r k < c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k = c)) (G c r1)) =
        ksum q1 (fun r1 => ksum q2 (fun r2 =>
          if max (digNat r1 k) (digNat r2 k) = c then G c r1 r2 else 0)) := by
    intro c
    simp only [ksum_and]
    rw [← ksum_add]; apply ksum_congr; intro r1 _
    simp only [decide_eq_true_eq, ksum_ite]
    rw [← ksum_add]; apply ksum_congr; intro r2 _
    exact split2_key _ _ _ _
  simp only [hsplit]
  rw [ksum_list_sum]; apply ksum_congr; intro r1 _
  rw [ksum_list_sum]; apply ksum_congr; intro r2 _
  have hm : max (digNat r1 k) (digNat r2 k) ≤ bgsCap k := max_le (digNat_cap r1 k hk) (digNat_cap r2 k hk)
  rw [← sum_range'1_ite (fun c => G c r1 r2) (bgsCap k) _ hm]

/-! ### 2. The semantic recursion -/

def wt (k : Nat) : Nat := if k < 6 then 2 ^ (5 - k) else 0
def wf (k : Nat) : Nat := if k < 6 then 2 ^ (16 * k) else 0

/-- `a ∧ (y_k < c)`. -/
abbrev andLt (a : Nat → Bool) (k c : Nat) : Nat → Bool := fun y => a y && decide (digNat y k < c)

/-- Semantic recursion over coordinates `k, …, k+n-1` for the target digits `t`
(branch `k ∉ S`: the LCA-depth-`k` leaves join `D`/`fs`; branch `k ∈ S` (needs `t k ≥ 1`): sign flips). -/
def Phi (L : (Nat → Bool) → Nat → Nat → Nat × Nat) (t : Nat → Nat) :
    Nat → Nat → (Nat → Bool) → Nat → Nat → Nat × Nat
  | _, 0, a, D, fs => L a D fs
  | k, n + 1, a, D, fs =>
      Phi L t (k + 1) n a (D + wt k * cnt a) (fs + cnt a * wf k) +
        swp (if 1 ≤ t k then Phi L t (k + 1) n (andLt a k (t k)) D fs else 0)

theorem Phi_zero (L : (Nat → Bool) → Nat → Nat → Nat × Nat) (hL : ∀ a D fs, cnt a = 0 → L a D fs = 0)
    (t : Nat → Nat) : ∀ n k a D fs, cnt a = 0 → Phi L t k n a D fs = 0
  | 0, k, a, D, fs, h => by simp only [Phi]; exact hL a D fs h
  | n + 1, k, a, D, fs, h => by
    simp only [Phi]
    rw [Phi_zero L hL t n (k + 1) a _ _ h]
    split_ifs
    · rw [Phi_zero L hL t n (k + 1) _ _ _ (Nat.eq_zero_of_le_zero (h ▸ cnt_and_le a _))]; rfl
    · rfl

/-- Leaves composed with a further `Phi`. -/
theorem Phi_comp (L : (Nat → Bool) → Nat → Nat → Nat × Nat) (t : Nat → Nat) (m : Nat) :
    ∀ n k a D fs, Phi (fun a D fs => Phi L t (k + n) m a D fs) t k n a D fs = Phi L t k (n + m) a D fs
  | 0, k, a, D, fs => by simp [Phi]
  | n + 1, k, a, D, fs => by
    rw [show n + 1 + m = (n + m) + 1 from by omega]
    simp only [Phi]
    rw [show k + (n + 1) = (k + 1) + n from by omega, Phi_comp L t m n (k + 1), Phi_comp L t m n (k + 1)]

/-! ### 3. Single DFS -/

abbrev digs (r : Nat) : Nat → Nat := fun i => digNat r i

theorem rows_succ (k n : Nat) : rows k (n + 1) = rowOf k :: rows (k + 1) n := by
  simp [rows, List.range'_succ]

theorem foldl_cond (row : List (Nat × Nat × Nat)) (dead : Nat × Nat × Nat → Bool)
    (ch : Nat × Nat × Nat → Nat × Nat) (init : Nat × Nat) :
    row.foldl (fun acc t => if dead t = true then acc else add2 acc (ch t)) init =
      init + (row.map fun t => if dead t = true then 0 else ch t).sum := by
  induction row generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; split_ifs <;> simp [add2_eq, add_assoc]

theorem dfs1_spec (leaf : SSt → Nat × Nat) (L : Nat → (Nat → Bool) → Nat → Nat → Nat × Nat)
    (hleaf : ∀ a q D fs s, leaf ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ =
      sg s (ksum q fun r => L r a D fs))
    (hz : ∀ r a D fs, cnt a = 0 → L r a D fs = 0) :
    ∀ n k, k + n ≤ 6 → ∀ a q D fs s,
      dfs1 leaf (rows k n) k ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ =
        sg s (ksum q fun r => Phi (L r) (digs r) k n a D fs)
  | 0, k, _, a, q, D, fs, s => by
    simp only [rows, List.range'_zero, List.map_nil, dfs1, Phi]; exact hleaf a q D fs s
  | n + 1, k, hkn, a, q, D, fs, s => by
    have hk6 : k < 6 := by omega
    rw [rows_succ]
    simp only [dfs1]
    rw [foldl_cond]
    -- the `ch = 0` child
    have h0 : s0 k ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ =
        ⟨bitsOf keptList a, bitsOf keptList q, D + wt k * cnt a, fs + cnt a * wf k, s⟩ := by
      simp only [s0, pop_kl, wt, wf, if_pos hk6]
    rw [h0, dfs1_spec leaf L hleaf hz n (k + 1) (by omega)]
    -- the value children
    have hc : ∀ c ∈ List.range' 1 (bgsCap k),
        (if (sC (pqP pqLit k c, pqQ pqLit k c, leB k c) ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩).dead = true
          then 0 else dfs1 leaf (rows (k + 1) n) (k + 1)
            (sC (pqP pqLit k c, pqQ pqLit k c, leB k c) ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩)) =
        sg s (swp (ksum (fun r => q r && decide (digNat r k = c))
          (fun r => Phi (L r) (digs r) (k + 1) n (andLt a k c) D fs))) := by
      intro c hcm
      simp only [List.mem_range'] at hcm
      have hP := pqP_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hQ := pqQ_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hst : sC (pqP pqLit k c, pqQ pqLit k c, leB k c) ⟨bitsOf keptList a, bitsOf keptList q, D, fs, s⟩ =
          ⟨bitsOf keptList (andLt a k c), bitsOf keptList (fun r => q r && decide (digNat r k = c)), D, fs, !s⟩ := by
        simp only [sC, hP, hQ, land_kl] <;> rfl
      rw [hst, ← sg_not]
      split_ifs with hd
      · simp only [SSt.dead, Bool.or_eq_true, beq_iff_eq] at hd
        rcases hd with hd | hd
        · rw [ksum_congr (g := fun _ => 0) (fun r _ => Phi_zero (L r) (hz r) (digs r) n (k + 1) _ D fs
            (cnt_zero_of_bits hd)), ksum_zero, sg_zero]
        · rw [ksum_eq_zero_of_cnt (cnt_zero_of_bits hd), sg_zero]
      · exact dfs1_spec leaf L hleaf hz n (k + 1) (by omega) _ _ D fs (!s)
    simp only [rowOf, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun c hcm => hc c hcm)]
    -- collect
    have hsum : ((List.range' 1 (bgsCap k)).map fun c => sg s (swp (ksum (fun r => q r && decide (digNat r k = c))
          (fun r => Phi (L r) (digs r) (k + 1) n (andLt a k c) D fs)))).sum =
        sg s (swp (ksum q (fun r => if 1 ≤ digNat r k then
          Phi (L r) (digs r) (k + 1) n (andLt a k (digNat r k)) D fs else 0))) := by
      rw [← ksum_split1 q k (by omega) (fun c r => Phi (L r) (digs r) (k + 1) n (andLt a k c) D fs)]
      generalize List.range' 1 (bgsCap k) = l
      induction l with
      | nil => simp [sg_zero, swp_zero]
      | cons c l ih => simp only [List.map_cons, List.sum_cons, ih, swp_add, sg_add]
    rw [hsum, ← sg_add, ← ksum_swp, ← ksum_add]
    congr 1

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
