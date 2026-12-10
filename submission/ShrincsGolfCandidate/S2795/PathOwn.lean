import ShrincsGolfCandidate.S2795.PathCnt
import ShrincsGolfCandidate.S2795.PairSound
/-! # The program for own signatures computes the grid sums `OZ` (`PathOwn.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
open P512S (rl force3_eq at3)

/-! ### Lists and sums -/
theorem sumv_eq (n : ℕ) (f : ℕ → ℕ) : sumv n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem nth_tb {α : Type} (d : α) (n : ℕ) (f : ℕ → α) (i : ℕ) : nth d (tb n f) i = if i < n then f i else d := by
  rw [tb_rl]
  split_ifs with h
  · exact nth_rl d f h
  · exact nth_out d _ (by simp [rl]; omega)
theorem g4_tb (n0 n1 n2 n3 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (a b c d : ℕ) : g4 (tb4 n0 n1 n2 n3 f) a b c d = if a < n0 ∧ b < n1 ∧ c < n2 ∧ d < n3 then f a b c d else 0 := by
  have nl : ∀ {α : Type} (d : α) i, nth d [] i = d := fun d i => nth_out _ _ (Nat.zero_le _)
  unfold g4 tb4
  rw [nth_tb]
  by_cases h0 : a < n0
  · rw [if_pos h0, nth_tb]
    by_cases h1 : b < n1
    · rw [if_pos h1, nth_tb]
      by_cases h2 : c < n2
      · rw [if_pos h2, nth_tb]; simp [h0, h1, h2]
      · rw [if_neg h2, nl]; simp [h2]
    · rw [if_neg h1, nl, nl]; simp [h1]
  · rw [if_neg h0, nl, nl, nl]; simp [h0]
theorem map_tb4 (g : ℕ → ℕ) (n0 n1 n2 n3 : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : mp (mp (mp (mp g))) (tb4 n0 n1 n2 n3 f) = tb4 n0 n1 n2 n3 fun a b c d => g (f a b c d) := by
  simp only [tb4, tb_rl, mp_rl]
theorem gw_eq (N m B T : ℕ) : gw N m B T = gZ m (sN N) B T := by cases T <;> rfl

theorem acS_cons (f : List ℕ → ℕ) (e : List ℕ) (l : List (List ℕ)) : acS f (e :: l) = f e + acS f l := rfl
/-- A loop that adds entries to a list adds a sum to the total. -/
theorem fo_sum (f : List ℕ → ℕ) (st : ℕ → List (List ℕ) → List (List ℕ)) (H : ℕ → ℕ) (h : ∀ a r, acS f (st a r) = H a + acS f r) (z : List (List ℕ)) : ∀ l : List ℕ, acS f (fo st z l) = (l.map H).sum + acS f z
  | [] => by simp [fo]
  | a :: l => by
    have := h a (fo st z l)
    rw [fo_sum f st H h z l] at this
    rw [List.map_cons, List.sum_cons, add_assoc]; exact this
theorem beq_t {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a
theorem beq_f {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by rw [Bool.eq_false_iff]; exact fun h' => h (Nat.eq_of_beq_eq_true h')
theorem sum_lrZ (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, sum_range_succ, List.map_append, List.sum_append, ih]; simp
/-- `rgS` lists the thresholds that fit to the bit. -/
theorem rgS_sum (S k c : ℕ) (H : ℕ → ℤ) : ((rgS S k c).map H).sum = ∑ a ∈ range (c + 2), if a ≤ c ↔ S / k % 2 = 1 then H a else 0 := by
  unfold rgS
  by_cases h : S / k % 2 = 1
  · rw [beq_t (show Nat.mod (Nat.div S k) 2 = 1 from h), sum_range_succ, if_neg (by omega), add_zero]
    exact (sum_lrZ H (c + 1)).trans (sum_congr rfl fun a ha => (if_pos (by rw [mem_range] at ha; omega)).symm)
  · rw [beq_f (show Nat.mod (Nat.div S k) 2 ≠ 1 from h), sum_range_succ, if_pos (by omega), sum_eq_zero fun a ha => if_neg (by rw [mem_range] at ha; omega), zero_add]
    simp

/-! ### Grid points -/
section
variable {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (c0 c1 c2 c3 : ℕ)
theorem nu_PN (G : List (List (List (List ℕ)))) (f : ℕ → ℕ → ℕ → ℕ → ℤ) (h : ∀ a b c d, f a b c d = g4 G a b c d) (a b c d : ℕ) : nu f a b c d = (dP4 G a b c d : ℤ) - dN4 G a b c d := by
  have e : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
  simp only [nu, dd, dP4, dN4, cor, cod, h, e, Nat.succ_eq_add_one]; push_cast; ring

theorem flv_iff (a b c d S : ℕ) : flv ![c0, c1, c2, c3] a b c d = Sb4 S ↔ (a ≤ c0 ↔ S / 1 % 2 = 1) ∧ (b ≤ c1 ↔ S / 2 % 2 = 1) ∧ (c ≤ c2 ↔ S / 4 % 2 = 1) ∧ (d ≤ c3 ↔ S / 8 % 2 = 1) := by
  have tb : ∀ j, (S.testBit j = true) ↔ S / 2 ^ j % 2 = 1 := fun j => by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  unfold flv Sb4
  rw [Finset.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [mem_filter, mem_univ, true_and, tb]
  simp

/-- Words that leave the path at one level: a count with the later levels full. -/
theorem ow_T {cp : Fin 4 → ℕ} (hc : ∀ w j, dg w j ≤ cp j) (a b c d : ℕ) :
    ow dg cp ![a, b, c, d] 0 = (if cp 0 < a then Tc dg ![cp 0 + 1, cp 1 + 1, cp 2 + 1, cp 3 + 1] else 0) ∧
    ow dg cp ![a, b, c, d] 1 = (if cp 1 < b then Tc dg ![a, cp 1 + 1, cp 2 + 1, cp 3 + 1] else 0) ∧
    ow dg cp ![a, b, c, d] 2 = (if cp 2 < c then Tc dg ![a, b, cp 2 + 1, cp 3 + 1] else 0) ∧
    ow dg cp ![a, b, c, d] 3 = (if cp 3 < d then Tc dg ![a, b, c, cp 3 + 1] else 0) := by
  have k : ∀ w j, dg w j < cp j + 1 := fun w j => Nat.lt_succ_of_le (hc w j)
  have f4 : ∀ p : Fin 4 → Prop, (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := fun p => by rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold ow Tc
    split_ifs with h
    · refine sum_congr rfl fun w _ => ind_iff ?_
      rw [f4, f4]
      simp [h, k]
    · exact sum_eq_zero fun w _ => ind_f fun h' => h (by simpa using h'.1)
end

/-- What the grid program needs from a code. -/
structure CodeOK {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (N c0 c1 c2 c3 : ℕ) : Prop where
  cap : ∀ w j, dg w j ≤ (![c0, c1, c2, c3] : Fin 4 → ℕ) j
  card : Fintype.card Om = N
  wb : ∀ a ≤ c0 + 1, ∀ b ≤ c1 + 1, ∀ c ≤ c2 + 1, ∀ d ≤ c3 + 1, Tc dg ![a, b, c, d] = wbl a b c d

/-- `[v][w][S]` for one sign. -/
noncomputable def OWT (N m W neg c0 c1 c2 c3 z0 z1 z2 z3 : ℕ) : List (List (List ℕ)) :=
  ownT (tb 16 (ptS (tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wbl) (mp (mp (mp (mp (gw N m (2 ^ W))))) (tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wbl)) neg c0 c1 c2 c3 z0 z1 z2 z3))

theorem ptS_sum (T X : List (List (List (List ℕ)))) (neg c0 c1 c2 c3 z0 z1 z2 z3 S v w : ℕ) :
    (acS (fun e => Nat.mul (nth 0 e 0) (Nat.mul (Nat.pow (nth 0 e 1) v) (Nat.pow (nth 0 e 2) w))) (ptS T X neg c0 c1 c2 c3 z0 z1 z2 z3 S) : ℤ) =
    ∑ a ∈ range (c0 + 2), ∑ b ∈ range (c1 + 2), ∑ c ∈ range (c2 + 2), ∑ d ∈ range (c3 + 2), if flv ![c0, c1, c2, c3] a b c d = Sb4 S then
      (((Nat.rec (motive := fun _ => ℕ) (dP4 X a b c d - dN4 X a b c d) (fun _ _ => dN4 X a b c d - dP4 X a b c d) neg : ℕ) : ℤ) *
        ((g4 T a b c d : ℤ) ^ v * (ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d : ℤ) ^ w)) else 0 := by
  set f : List ℕ → ℕ := fun e => Nat.mul (nth 0 e 0) (Nat.mul (Nat.pow (nth 0 e 1) v) (Nat.pow (nth 0 e 2) w)) with hf
  set u : ℕ → ℕ → ℕ → ℕ → ℕ := fun a b c d => Nat.rec (motive := fun _ => ℕ) (dP4 X a b c d - dN4 X a b c d) (fun _ _ => dN4 X a b c d - dP4 X a b c d) neg with hu
  set F : ℕ → ℕ → ℕ → ℕ → ℕ := fun a b c d => u a b c d * (g4 T a b c d ^ v * ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d ^ w) with hF
  have s0 : ∀ a b c d r, acS f (force (u a b c d) fun u => cond (Nat.beq u 0) r (force1 [u, g4 T a b c d, ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d] fun p => p :: r)) = F a b c d + acS f r := fun a b c d r => by
    rw [force_eq, force1_eq]
    rcases Nat.eq_zero_or_pos (u a b c d) with h | h
    · simp only [hF, h]; simp [cond]
    · rw [beq_f h.ne']; rfl
  have s3 := fun a b c z => fo_sum f _ (F a b c) (s0 a b c) z (rgS S 8 c3)
  have s2 := fun a b z => fo_sum f _ _ (s3 a b) z (rgS S 4 c2)
  have s1 := fun a z => fo_sum f _ _ (s2 a) z (rgS S 2 c1)
  have e := fo_sum f _ _ s1 [] (rgS S 1 c0)
  have e' : acS f (ptS T X neg c0 c1 c2 c3 z0 z1 z2 z3 S) = ((rgS S 1 c0).map fun a => ((rgS S 2 c1).map fun b => ((rgS S 4 c2).map fun c => ((rgS S 8 c3).map fun d => F a b c d).sum).sum).sum).sum + 0 := e
  have cs : ∀ (l : List ℕ) (g : ℕ → ℕ), (((l.map g).sum : ℕ) : ℤ) = (l.map fun a => (g a : ℤ)).sum := fun l g => by induction l <;> simp_all
  rw [e', add_zero]
  simp only [cs, rgS_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ≤ c0 ↔ S / 1 % 2 = 1
  swap
  · rw [if_neg ha]; exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => sum_eq_zero fun d _ => if_neg fun h => ha ((flv_iff c0 c1 c2 c3 a b c d S).mp h).1).symm
  rw [if_pos ha]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : b ≤ c1 ↔ S / 2 % 2 = 1
  swap
  · rw [if_neg hb]; exact (sum_eq_zero fun c _ => sum_eq_zero fun d _ => if_neg fun h => hb ((flv_iff c0 c1 c2 c3 a b c d S).mp h).2.1).symm
  rw [if_pos hb]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c ≤ c2 ↔ S / 4 % 2 = 1
  swap
  · rw [if_neg hc]; exact (sum_eq_zero fun d _ => if_neg fun h => hc ((flv_iff c0 c1 c2 c3 a b c d S).mp h).2.2.1).symm
  rw [if_pos hc]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ c3 ↔ S / 8 % 2 = 1
  · rw [if_pos hd, if_pos ((flv_iff c0 c1 c2 c3 a b c d S).mpr ⟨ha, hb, hc, hd⟩)]; simp only [hF]; push_cast; rfl
  · rw [if_neg hd, if_neg fun h => hd ((flv_iff c0 c1 c2 c3 a b c d S).mp h).2.2.2]

/-- **The two tables of own signatures**: their difference is the grid sum. -/
theorem own_ok {Om : Type} [Fintype Om] {dg : Om → Fin 4 → ℕ} {N c0 c1 c2 c3 : ℕ} (C : CodeOK dg N c0 c1 c2 c3) {mo z0 z1 z2 z3 V : ℕ} (hz : ∀ d : Fin 4, ((![z0, z1, z2, z3] d : ℕ) : ℤ) = eL mo d * (V : ℤ) + rL mo d)
    (m W : ℕ) {v w S : ℕ} (hv : v + w < 8) (hS : S < 16) :
    (at3 (OWT N m W 0 c0 c1 c2 c3 z0 z1 z2 z3) v w S : ℤ) - at3 (OWT N m W 1 c0 c1 c2 c3 z0 z1 z2 z3) v w S = OZ dg ![c0, c1, c2, c3] mo (fun T => (gZ m (sN N) (2 ^ W) T.toNat : ℤ)) V v w S := by
  set T := tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wbl with hT
  set X := mp (mp (mp (mp (gw N m (2 ^ W))))) T with hX
  have t : ∀ neg, (at3 (OWT N m W neg c0 c1 c2 c3 z0 z1 z2 z3) v w S : ℤ) = (((v + w).choose v : ℕ) : ℤ) * (acS (fun e => Nat.mul (nth 0 e 0) (Nat.mul (Nat.pow (nth 0 e 1) v) (Nat.pow (nth 0 e 2) w))) (ptS T X neg c0 c1 c2 c3 z0 z1 z2 z3 S) : ℤ) := fun neg => by
    unfold at3 OWT ownT
    rw [tb_rl, nth_rl _ _ (by omega), tb_rl, nth_rl _ _ (by simp only [Nat.sub_eq]; omega), tb_rl, nth_rl _ _ hS, tb_rl, nth_rl _ _ hS]
    exact Nat.cast_mul _ _
  rw [t, t, ptS_sum, ptS_sum, ← mul_sub]
  unfold OZ bxS
  congr 1
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
  have ha' : a ≤ c0 + 1 := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' : b ≤ c1 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have hc' : c ≤ c2 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hc)
  have hd' : d ≤ c3 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have gT : ∀ a ≤ c0 + 1, ∀ b ≤ c1 + 1, ∀ c ≤ c2 + 1, ∀ d ≤ c3 + 1, (g4 T a b c d : ℤ) = Tc dg ![a, b, c, d] := fun a ha b hb c hc d hd => by
    rw [hT, g4_tb, if_pos ⟨by omega, by omega, by omega, by omega⟩, C.wb a ha b hb c hc d hd]
  have gX : ∀ a b c d, gr dg ![c0, c1, c2, c3] (fun T => (gZ m (sN N) (2 ^ W) T.toNat : ℤ)) a b c d = g4 X a b c d := fun a b c d => by
    rw [hX, hT, map_tb4, g4_tb]
    change (if a < c0 + 2 ∧ b < c1 + 2 ∧ c < c2 + 2 ∧ d < c3 + 2 then _ else _) = _
    by_cases h : a < c0 + 2 ∧ b < c1 + 2 ∧ c < c2 + 2 ∧ d < c3 + 2
    · rw [if_pos h, if_pos h, C.wb a (by omega) b (by omega) c (by omega) d (by omega), gw_eq]; simp only [Int.toNat_natCast]
    · rw [if_neg h, if_neg h]; rfl
  have eE : (ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d : ℤ) = ew dg ![c0, c1, c2, c3] mo ![a, b, c, d] V := by
    obtain ⟨o0, o1, o2, o3⟩ := ow_T dg C.cap a b c d
    have e2 : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
    have e3 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
    unfold ew ewt
    rw [Fin.sum_univ_four, o0, o1, o2, o3, ← hz 0, ← hz 1, ← hz 2, ← hz 3]
    simp only [Matrix.cons_val, cond_ble, e2, e3, Nat.succ_eq_add_one]
    push_cast
    rw [gT _ le_rfl _ le_rfl _ le_rfl _ le_rfl, gT a ha' _ le_rfl _ le_rfl _ le_rfl, gT a ha' b hb' _ le_rfl _ le_rfl, gT a ha' b hb' c hc' _ le_rfl]
    have i : ∀ (p q : ℕ) (x y : ℤ), (if p ≤ q then 0 else x * y) = (if q < p then x else 0) * y := fun p q x y => by split_ifs <;> first | omega | simp
    simp only [i]; ring
  split_ifs with h
  · rw [eE, gT a ha' b hb' c hc' d hd', nu_PN X _ gX, ← sub_mul]
    congr 1
    change ((dP4 X a b c d - dN4 X a b c d : ℕ) : ℤ) - ((dN4 X a b c d - dP4 X a b c d : ℕ) : ℤ) = _
    omega
  · simp

/-- Generalized grid code specification with custom cumulative weight function `wb`. -/
structure CodeOKW {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ) (wb : ℕ → ℕ → ℕ → ℕ → ℕ) (N c0 c1 c2 c3 : ℕ) : Prop where
  cap : ∀ w j, dg w j ≤ (![c0, c1, c2, c3] : Fin 4 → ℕ) j
  card : Fintype.card Om = N
  wb : ∀ a ≤ c0 + 1, ∀ b ≤ c1 + 1, ∀ c ≤ c2 + 1, ∀ d ≤ c3 + 1, Tc dg ![a, b, c, d] = wb a b c d

/-- `[v][w][S]` for one sign with custom `wb`. -/
noncomputable def OWTW (wb : ℕ → ℕ → ℕ → ℕ → ℕ) (N m W neg c0 c1 c2 c3 z0 z1 z2 z3 : ℕ) : List (List (List ℕ)) :=
  ownT (tb 16 (ptS (tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wb) (mp (mp (mp (mp (gw N m (2 ^ W))))) (tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wb)) neg c0 c1 c2 c3 z0 z1 z2 z3))

theorem own_okW {Om : Type} [Fintype Om] {dg : Om → Fin 4 → ℕ} {wb : ℕ → ℕ → ℕ → ℕ → ℕ} {N c0 c1 c2 c3 : ℕ} (C : CodeOKW dg wb N c0 c1 c2 c3) {mo z0 z1 z2 z3 V : ℕ} (hz : ∀ d : Fin 4, ((![z0, z1, z2, z3] d : ℕ) : ℤ) = eL mo d * (V : ℤ) + rL mo d)
    (m W : ℕ) {v w S : ℕ} (hv : v + w < 8) (hS : S < 16) :
    (at3 (OWTW wb N m W 0 c0 c1 c2 c3 z0 z1 z2 z3) v w S : ℤ) - at3 (OWTW wb N m W 1 c0 c1 c2 c3 z0 z1 z2 z3) v w S = OZ dg ![c0, c1, c2, c3] mo (fun T => (gZ m (sN N) (2 ^ W) T.toNat : ℤ)) V v w S := by
  set T := tb4 (c0 + 2) (c1 + 2) (c2 + 2) (c3 + 2) wb with hT
  set X := mp (mp (mp (mp (gw N m (2 ^ W))))) T with hX
  have t : ∀ neg, (at3 (OWTW wb N m W neg c0 c1 c2 c3 z0 z1 z2 z3) v w S : ℤ) = (((v + w).choose v : ℕ) : ℤ) * (acS (fun e => Nat.mul (nth 0 e 0) (Nat.mul (Nat.pow (nth 0 e 1) v) (Nat.pow (nth 0 e 2) w))) (ptS T X neg c0 c1 c2 c3 z0 z1 z2 z3 S) : ℤ) := fun neg => by
    unfold at3 OWTW ownT
    rw [tb_rl, nth_rl _ _ (by omega), tb_rl, nth_rl _ _ (by simp only [Nat.sub_eq]; omega), tb_rl, nth_rl _ _ hS, tb_rl, nth_rl _ _ hS]
    exact Nat.cast_mul _ _
  rw [t, t, ptS_sum, ptS_sum, ← mul_sub]
  unfold OZ bxS
  congr 1
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun c hc => sum_congr rfl fun d hd => ?_
  have ha' : a ≤ c0 + 1 := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hb' : b ≤ c1 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hb)
  have hc' : c ≤ c2 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hc)
  have hd' : d ≤ c3 + 1 := Nat.lt_succ_iff.mp (mem_range.mp hd)
  have gT : ∀ a ≤ c0 + 1, ∀ b ≤ c1 + 1, ∀ c ≤ c2 + 1, ∀ d ≤ c3 + 1, (g4 T a b c d : ℤ) = Tc dg ![a, b, c, d] := fun a ha b hb c hc d hd => by
    rw [hT, g4_tb, if_pos ⟨by omega, by omega, by omega, by omega⟩, C.wb a ha b hb c hc d hd]
  have gX : ∀ a b c d, gr dg ![c0, c1, c2, c3] (fun T => (gZ m (sN N) (2 ^ W) T.toNat : ℤ)) a b c d = g4 X a b c d := fun a b c d => by
    rw [hX, hT, map_tb4, g4_tb]
    change (if a < c0 + 2 ∧ b < c1 + 2 ∧ c < c2 + 2 ∧ d < c3 + 2 then _ else _) = _
    by_cases h : a < c0 + 2 ∧ b < c1 + 2 ∧ c < c2 + 2 ∧ d < c3 + 2
    · rw [if_pos h, if_pos h, C.wb a (by omega) b (by omega) c (by omega) d (by omega), gw_eq]; simp only [Int.toNat_natCast]
    · rw [if_neg h, if_neg h]; rfl
  have eE : (ewt T c0 c1 c2 c3 z0 z1 z2 z3 a b c d : ℤ) = ew dg ![c0, c1, c2, c3] mo ![a, b, c, d] V := by
    obtain ⟨o0, o1, o2, o3⟩ := ow_T dg C.cap a b c d
    have e2 : ∀ x y : ℕ, Nat.add x y = x + y := fun _ _ => rfl
    have e3 : ∀ x y : ℕ, Nat.mul x y = x * y := fun _ _ => rfl
    unfold ew ewt
    rw [Fin.sum_univ_four, o0, o1, o2, o3, ← hz 0, ← hz 1, ← hz 2, ← hz 3]
    simp only [Matrix.cons_val, cond_ble, e2, e3, Nat.succ_eq_add_one]
    push_cast
    rw [gT _ le_rfl _ le_rfl _ le_rfl _ le_rfl, gT a ha' _ le_rfl _ le_rfl _ le_rfl, gT a ha' b hb' _ le_rfl _ le_rfl, gT a ha' b hb' c hc' _ le_rfl]
    have i : ∀ (p q : ℕ) (x y : ℤ), (if p ≤ q then 0 else x * y) = (if q < p then x else 0) * y := fun p q x y => by split_ifs <;> first | omega | simp
    simp only [i]; ring
  split_ifs with h
  · rw [eE, gT a ha' b hb' c hc' d hd', nu_PN X _ gX, ← sub_mul]
    congr 1
    change ((dP4 X a b c d - dN4 X a b c d : ℕ) : ℤ) - ((dN4 X a b c d - dP4 X a b c d : ℕ) : ℤ) = _
    omega
  · simp
end P512E
