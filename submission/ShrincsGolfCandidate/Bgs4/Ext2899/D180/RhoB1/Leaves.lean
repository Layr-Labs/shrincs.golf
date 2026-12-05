import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Frame

/-!
# RHO-B1 · pair DFS correctness and the coordinate-6 leaf collapses

* `pdfs_spec`: the pair DFS equals `Σ_{r1 ∈ q1} Σ_{r2 ∈ q2} Phi … (emx r1 r2) …` (target `max(e1, e2)`).
* `leaf1_spec`: the single leaves (`leafF3`, `leafH` shape) equal one more `Phi` level (coordinate 6).
* `leafF2_spec`: the pair leaf of `f2` equals one more `Phi` level of the pair target.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-- Coordinatewise maximum of two codewords' digits. -/
abbrev emx (r1 r2 : Nat) : Nat → Nat := fun i => max (digNat r1 i) (digNat r2 i)

/-- `Phi` does not see `fs` when the leaf ignores it. -/
theorem Phi_fs (L : (Nat → Bool) → Nat → Nat × Nat) (t : Nat → Nat) :
    ∀ n k a D fs fs', Phi (fun a D _ => L a D) t k n a D fs = Phi (fun a D _ => L a D) t k n a D fs'
  | 0, _, _, _, _, _ => rfl
  | n + 1, k, a, D, fs, fs' => by
    simp only [Phi]
    rw [Phi_fs L t n (k + 1) a _ _ (fs' + cnt a * wf k)]
    split_ifs
    · rw [Phi_fs L t n (k + 1) _ D fs fs']
    · rfl

theorem foldl_cond2 (row : List (Nat × Nat × Nat)) (dA dB : Nat × Nat × Nat → Bool)
    (cA cB : Nat × Nat × Nat → Nat × Nat) (init : Nat × Nat) :
    row.foldl (fun acc t => if dB t = true then (if dA t = true then acc else add2 acc (cA t))
        else add2 (if dA t = true then acc else add2 acc (cA t)) (cB t)) init =
      init + (row.map fun t => (if dA t = true then 0 else cA t) + (if dB t = true then 0 else cB t)).sum := by
  induction row generalizing init with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]; split_ifs <;> simp [add2_eq, add_assoc]

theorem pdfs_spec (leaf : PSt → Nat × Nat) (L : Nat → Nat → (Nat → Bool) → Nat → Nat × Nat)
    (hleaf : ∀ a q1 q2 D s, leaf ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
      sg s (ksum q1 fun r1 => ksum q2 fun r2 => L r1 r2 a D))
    (hz : ∀ r1 r2 a D, cnt a = 0 → L r1 r2 a D = 0) :
    ∀ n k, k + n ≤ 6 → ∀ a q1 q2 D s,
      pdfs leaf (rows k n) k ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
        sg s (ksum q1 fun r1 => ksum q2 fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) k n a D 0)
  | 0, k, _, a, q1, q2, D, s => by
    simp only [rows, List.range'_zero, List.map_nil, pdfs, Phi]; exact hleaf a q1 q2 D s
  | n + 1, k, hkn, a, q1, q2, D, s => by
    have hk6 : k < 6 := by omega
    have hz' : ∀ r1 r2 a D fs, cnt a = 0 → (fun a D (_ : Nat) => L r1 r2 a D) a D fs = 0 :=
      fun r1 r2 a D _ h => hz r1 r2 a D h
    rw [rows_succ]
    simp only [pdfs]
    rw [foldl_cond2]
    have h0 : p0 k ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
        ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D + wt k * cnt a, s⟩ := by
      simp only [p0, pop_kl, wt, if_pos hk6]
    rw [h0, pdfs_spec leaf L hleaf hz n (k + 1) (by omega)]
    have hc : ∀ c ∈ List.range' 1 (bgsCap k),
        (if (pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩).dead = true then 0
          else pdfs leaf (rows (k + 1) n) (k + 1) (pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩)) +
        (if (pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩).dead = true then 0
          else pdfs leaf (rows (k + 1) n) (k + 1) (pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
              ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩)) =
        sg s (swp (ksum (fun r => q1 r && decide (digNat r k = c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k ≤ c))
              (fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)) +
          ksum (fun r => q1 r && decide (digNat r k < c))
            (fun r1 => ksum (fun r => q2 r && decide (digNat r k = c))
              (fun r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)))) := by
      intro c hcm
      simp only [List.mem_range'] at hcm
      have hP := pqP_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hQ := pqQ_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hL := leB_kl (k := k) (c := c) (by omega) (by omega) (by omega)
      have hA : pA (pqP pqLit k c, pqQ pqLit k c, leB k c)
            ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
          ⟨bitsOf keptList (andLt a k c), bitsOf keptList (fun r => q1 r && decide (digNat r k = c)),
            bitsOf keptList (fun r => q2 r && decide (digNat r k ≤ c)), D, !s⟩ := by
        simp only [pA, hP, hQ, hL, land_kl] <;> rfl
      have hB : pB (pqP pqLit k c, pqQ pqLit k c, leB k c)
            ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
          ⟨bitsOf keptList (andLt a k c), bitsOf keptList (fun r => q1 r && decide (digNat r k < c)),
            bitsOf keptList (fun r => q2 r && decide (digNat r k = c)), D, !s⟩ := by
        simp only [pB, hP, hQ, land_kl] <;> rfl
      rw [hA, hB, swp_add, sg_add, ← sg_not, ← sg_not]
      have hdead : ∀ (x1 x2 : Nat → Bool),
          (if (⟨bitsOf keptList (andLt a k c), bitsOf keptList x1, bitsOf keptList x2, D, !s⟩ : PSt).dead = true
            then 0 else pdfs leaf (rows (k + 1) n) (k + 1)
              ⟨bitsOf keptList (andLt a k c), bitsOf keptList x1, bitsOf keptList x2, D, !s⟩) =
          sg (!s) (ksum x1 fun r1 => ksum x2 fun r2 =>
            Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0) := by
        intro x1 x2
        split_ifs with hd
        · simp only [PSt.dead, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with (hd | hd) | hd
          · have h0 := cnt_zero_of_bits hd
            rw [ksum_congr (g := fun _ => 0) (fun r1 _ => by
              rw [ksum_congr (g := fun _ => 0) (fun r2 _ =>
                Phi_zero _ (hz' r1 r2) (emx r1 r2) n (k + 1) _ D 0 h0), ksum_zero]), ksum_zero, sg_zero]
          · rw [ksum_eq_zero_of_cnt (cnt_zero_of_bits hd), sg_zero]
          · rw [ksum_congr (g := fun _ => 0) (fun r1 _ => ksum_eq_zero_of_cnt (cnt_zero_of_bits hd) _),
              ksum_zero, sg_zero]
        · exact pdfs_spec leaf L hleaf hz n (k + 1) (by omega) _ _ _ D (!s)
      rw [hdead, hdead]
    simp only [rowOf, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun c hcm => hc c hcm)]
    have hsum := ksum_split2 q1 q2 k (by omega)
      (fun c r1 r2 => Phi (fun a D _ => L r1 r2 a D) (emx r1 r2) (k + 1) n (andLt a k c) D 0)
    rw [sum_sg_swp, hsum, ← sg_add, ← ksum_swp, ← ksum_add]
    congr 1; apply ksum_congr; intro r1 _
    rw [← ksum_swp, ← ksum_add]; apply ksum_congr; intro r2 _
    rw [Phi.eq_2, Phi_fs (L r1 r2) (emx r1 r2) n (k + 1) a _ (0 + cnt a * wf k) 0]

/-! ### Histogram bins of digit 6 -/

def hb (c : Nat) : Nat := bitsOf keptList (fun r => decide (digNat r 6 = c))

theorem h6_eq : h6 = (List.range' 0 9).map hb := by
  have h0 : pqP pqLit 6 1 = hb 0 := by
    rw [pqP_kl (by decide) (by decide) (by decide)]; unfold hb; apply bitsOf_congr; intro r _
    simp only [decide_eq_decide]; omega
  have h1 : ((List.range' 1 8).map (pqQ pqLit 6)) = (List.range' 1 8).map hb := by
    apply List.map_congr_left; intro c hc; simp only [List.mem_range'] at hc
    exact pqQ_kl (by decide) (by omega) (by show c ≤ 8; omega)
  unfold h6; rw [h0, h1]; rfl

theorem countP_add_of (l : List Nat) (p1 p2 p3 : Nat → Bool)
    (h : ∀ x, (if p1 x = true then 1 else 0) = (if p2 x = true then 1 else 0) + (if p3 x = true then 1 else 0)) :
    l.countP p1 = l.countP p2 + l.countP p3 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.countP_cons, ih]; have := h x; omega

theorem cnt_lt_succ (a : Nat → Bool) (k c : Nat) :
    cnt (andLt a k (c + 1)) = cnt (andLt a k c) + cnt (fun r => a r && decide (digNat r k = c)) := by
  unfold cnt andLt
  apply countP_add_of; intro x
  by_cases ha : a x = true
  · simp only [ha, Bool.true_and, decide_eq_true_eq]
    by_cases h1 : digNat x k < c
    · have h2 : digNat x k ≠ c := by omega
      have h3 : digNat x k < c + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : digNat x k = c
      · have h3 : digNat x k < c + 1 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ digNat x k < c + 1 := by omega
        simp [h1, h2, h3]
  · simp [ha]

theorem cnt_andLt_zero (a : Nat → Bool) (k : Nat) : cnt (andLt a k 0) = 0 := by
  unfold cnt andLt; rw [List.countP_eq_zero]; intro x _; simp

theorem ksum_const (q : Nat → Bool) (x : Nat) : ksum q (fun _ => (x, 0)) = (cnt q * x, 0) := by
  unfold ksum cnt
  rw [List.countP_eq_length_filter]
  generalize keptList.filter q = l
  induction l with
  | nil => simp; rfl
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    ext <;> simp <;> ring

theorem cnt_le_eq (q : Nat → Bool) (k c : Nat) :
    cnt (fun r => q r && decide (digNat r k ≤ c)) = cnt (andLt q k (c + 1)) := by
  unfold cnt andLt; congr 1; funext r; congr 1; simp only [decide_eq_decide]; omega

theorem modland_hb (x : Nat → Bool) (c : Nat) :
    Nat.mod (Nat.land (bitsOf keptList x) (hb c)) 16383 = cnt (fun r => x r && decide (digNat r 6 = c)) := by
  unfold hb; rw [show Nat.land (bitsOf keptList x) (bitsOf keptList fun r => decide (digNat r 6 = c)) =
    bitsOf keptList x &&& bitsOf keptList (fun r => decide (digNat r 6 = c)) from rfl, land_kl]
  exact pop_kl _

/-- The single leaf pass over the bins `c0 .. c0+n-1`. -/
theorem lsum1_spec (Y : Nat) (q a : Nat → Bool) : ∀ (n c0 acc : Nat),
    lsum1 Y (bitsOf keptList q) (bitsOf keptList a) ((List.range' c0 n).map hb) (cnt (andLt a 6 c0)) acc =
      acc + ((List.range' c0 n).map fun c =>
        cnt (fun r => q r && decide (digNat r 6 = c)) * qaN Y (cnt (andLt a 6 c))).sum
  | 0, c0, acc => by simp [lsum1]
  | n + 1, c0, acc => by
    rw [List.range'_succ, List.map_cons, lsum1, modland_hb, modland_hb, Nat.add_eq, ← cnt_lt_succ,
      lsum1_spec Y q a n (c0 + 1), List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [h]; ring
    · rw [Nat.add_eq, Nat.mul_eq]; ring

/-- The pair leaf pass over the bins. -/
theorem lsum2_spec (Y : Nat) (q1 q2 a : Nat → Bool) : ∀ (n c0 acc : Nat),
    lsum2 Y (bitsOf keptList q1) (bitsOf keptList q2) (bitsOf keptList a) ((List.range' c0 n).map hb)
        (cnt (andLt q1 6 c0)) (cnt (andLt q2 6 c0)) (cnt (andLt a 6 c0)) acc =
      acc + ((List.range' c0 n).map fun c =>
        (cnt (fun r => q1 r && decide (digNat r 6 = c)) * cnt (fun r => q2 r && decide (digNat r 6 ≤ c)) +
          cnt (andLt q1 6 c) * cnt (fun r => q2 r && decide (digNat r 6 = c))) * qaN Y (cnt (andLt a 6 c))).sum
  | 0, c0, acc => by simp [lsum2]
  | n + 1, c0, acc => by
    rw [List.range'_succ, List.map_cons, lsum2, modland_hb, modland_hb, modland_hb, Nat.add_eq, Nat.add_eq,
      Nat.add_eq, ← cnt_lt_succ, ← cnt_lt_succ, ← cnt_lt_succ, lsum2_spec Y q1 q2 a n (c0 + 1),
      List.map_cons, List.sum_cons]
    rw [cnt_le_eq q2 6 c0]
    simp only [Nat.add_eq, Nat.mul_eq]
    split_ifs with h
    · rw [h]; ring
    · ring

theorem ksum_pair_fst (q : Nat → Bool) (f : Nat → Nat) : ksum q (fun r => (f r, 0)) = (((keptList.filter q).map f).sum, 0) := by
  unfold ksum
  generalize keptList.filter q = l
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

theorem Phi_six (L : (Nat → Bool) → Nat → Nat → Nat × Nat) (t : Nat → Nat) (a : Nat → Bool) (D fs : Nat) :
    Phi L t 6 1 a D fs = L a D fs + swp (if 1 ≤ t 6 then L (andLt a 6 (t 6)) D fs else 0) := by
  simp [Phi, wt, wf]

theorem bgsCap_six : bgsCap 6 = 8 := rfl

theorem qaN_zero (Y : Nat) : qaN Y 0 = 0 := by simp [qaN]

theorem lsum1_h6 (Y : Nat) (q a : Nat → Bool) :
    lsum1 Y (bitsOf keptList q) (bitsOf keptList a) h6 0 0 =
      ((List.range' 1 8).map fun c => cnt (fun r => q r && decide (digNat r 6 = c)) * qaN Y (cnt (andLt a 6 c))).sum := by
  have := lsum1_spec Y q a 9 0 0
  simp only [cnt_andLt_zero] at this
  rw [h6_eq, this, show (List.range' 0 9) = 0 :: List.range' 1 8 from rfl, List.map_cons, List.sum_cons]
  simp only [cnt_andLt_zero, qaN_zero, mul_zero, zero_add]

theorem lsum2_h6 (Y : Nat) (q1 q2 a : Nat → Bool) :
    lsum2 Y (bitsOf keptList q1) (bitsOf keptList q2) (bitsOf keptList a) h6 0 0 0 0 =
      ((List.range' 1 8).map fun c =>
        (cnt (fun r => q1 r && decide (digNat r 6 = c)) * cnt (fun r => q2 r && decide (digNat r 6 ≤ c)) +
          cnt (andLt q1 6 c) * cnt (fun r => q2 r && decide (digNat r 6 = c))) * qaN Y (cnt (andLt a 6 c))).sum := by
  have := lsum2_spec Y q1 q2 a 9 0 0
  simp only [cnt_andLt_zero] at this
  rw [h6_eq, this, show (List.range' 0 9) = 0 :: List.range' 1 8 from rfl, List.map_cons, List.sum_cons]
  simp only [cnt_andLt_zero, qaN_zero, mul_zero, zero_add]

theorem sum_pair_fst (l : List Nat) (f : Nat → Nat) : (l.map fun c => ((f c, 0) : Nat × Nat)).sum = ((l.map f).sum, 0) := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; rfl

/-- Single-leaf collapse (`leafF3`, `leafH` shape): `G` is any function of `(D, fs)`. -/
theorem leaf1_spec (Y : Nat) (G : Nat → Nat → Nat) (a q : Nat → Bool) (D fs : Nat) (s : Bool) :
    sgnPair s (Nat.mul (Nat.mul (pop (bitsOf keptList q)) (qaN Y (pop (bitsOf keptList a)))) (G D fs))
        (Nat.mul (lsum1 Y (bitsOf keptList q) (bitsOf keptList a) h6 0 0) (G D fs)) =
      sg s (ksum q fun r => Phi (fun a D fs => (qaN Y (cnt a) * G D fs, 0)) (digs r) 6 1 a D fs) := by
  rw [sgnPair_eq]; congr 1
  simp only [Phi_six]
  rw [ksum_add, ksum_const, ksum_swp]
  have hs := ksum_split1 q 6 (by decide) (fun c _ => ((qaN Y (cnt (andLt a 6 c)) * G D fs, 0) : Nat × Nat))
  rw [← hs, bgsCap_six]
  simp only [ksum_const]
  rw [sum_pair_fst, lsum1_h6, pop_kl, pop_kl, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq]
  simp only [swp, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [← List.sum_map_mul_right]; congr 1; apply List.map_congr_left; intro c _; ring

/-- Pair-leaf collapse (generic in `Y` and the `D`-factor `G`). -/
theorem leaf2_spec (Y : Nat) (G : Nat → Nat) (a q1 q2 : Nat → Bool) (D : Nat) (s : Bool) :
    sgnPair s (Nat.mul (Nat.mul (Nat.mul (pop (bitsOf keptList q1)) (pop (bitsOf keptList q2)))
          (qaN Y (pop (bitsOf keptList a)))) (G D))
        (Nat.mul (lsum2 Y (bitsOf keptList q1) (bitsOf keptList q2) (bitsOf keptList a) h6 0 0 0 0) (G D)) =
      sg s (ksum q1 fun r1 => ksum q2 fun r2 =>
        Phi (fun a D _ => (qaN Y (cnt a) * G D, 0)) (emx r1 r2) 6 1 a D 0) := by
  rw [sgnPair_eq]; congr 1
  simp only [Phi_six]
  have hin : ∀ r1, (ksum q2 fun r2 => ((qaN Y (cnt a) * G D, 0) : Nat × Nat) +
      swp (if 1 ≤ emx r1 r2 6 then (qaN Y (cnt (andLt a 6 (emx r1 r2 6))) * G D, 0) else 0)) =
      (cnt q2 * (qaN Y (cnt a) * G D), 0) +
        swp (ksum q2 fun r2 => if 1 ≤ max (digNat r1 6) (digNat r2 6) then
          ((qaN Y (cnt (andLt a 6 (max (digNat r1 6) (digNat r2 6)))) * G D, 0) : Nat × Nat) else 0) := by
    intro r1; rw [ksum_add, ksum_const, ksum_swp]
  simp only [hin]
  rw [ksum_add, ksum_const, ksum_swp]
  have hs := ksum_split2 q1 q2 6 (by decide)
    (fun c _ _ => ((qaN Y (cnt (andLt a 6 c)) * G D, 0) : Nat × Nat))
  rw [← hs, bgsCap_six]
  simp only [ksum_const, Prod.mk_add_mk, add_zero]
  rw [sum_pair_fst, lsum2_h6, pop_kl, pop_kl, pop_kl]
  simp only [swp, Prod.mk_add_mk, add_zero, zero_add, Nat.mul_eq, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [← List.sum_map_mul_right]; congr 1; apply List.map_congr_left; intro c _; ring

theorem leafF2_spec (a q1 q2 : Nat → Bool) (D : Nat) (s : Bool) :
    leafF2 ⟨bitsOf keptList a, bitsOf keptList q1, bitsOf keptList q2, D, s⟩ =
      sg s (ksum q1 fun r1 => ksum q2 fun r2 =>
        Phi (fun a D _ => (qaN (XB ^ 10) (cnt a) * pwN XB D, 0)) (emx r1 r2) 6 1 a D 0) :=
  leaf2_spec (XB ^ 10) (pwN XB) a q1 q2 D s

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
