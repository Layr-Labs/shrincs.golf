import ShrincsGolfCandidate.Match.Unsent60RootChecks
import ShrincsGolfCandidate.Match.PairEval
import ShrincsGolfCandidate.Match.PairStop
open Lean in
local elab "h6% " s:str : term => do
  let mut x := 0
  for c in s.getString.toUTF8 do
    let v := c.toNat
    let d := if 65 ≤ v && v ≤ 90 then v-65 else if 97 ≤ v && v ≤ 122 then v-71 else if 48 ≤ v && v ≤ 57 then v+4 else if v == 43 then 62 else 63
    x := (x <<< 6) + d
  return mkRawNatLit (x >>> (s.getString.utf8ByteSize*6%8))
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Match.Pair
open Finset BigOperators
set_option Elab.async false
namespace Split5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def seed (N K q p Y u : ℕ) : ℕ :=
  bld (Y ^ (2 * N)) (fun n => bld Y (fun j =>
    bif Nat.blt (n * j) K then q ^ (n * j) % p ^ K * inv N K p u n * inv N K p u j % p ^ K
    else 0) 7 N 0) 7 N 0
def agree (K p Y : ℕ) (d : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | t, r :: l =>
    Nat.beq (((d.getD ((t + 1) / 2) 0 / Y ^ (t / 2) % Y) * ((t + 1) / 2).factorial *
      (t / 2).factorial) % p ^ K) (r % p ^ K) && agree K p Y d (t + 1) l
def test (N K q s p u : ℕ) (ws : List ℕ) : Bool :=
  let Y := 2 ^ s
  let z0 := seed N K q p Y u
  let z1 := next N K p s Y z0
  let z2 := next N K p s Y z1
  let z3 := next N K p s Y z2
  let z4 := next N K p s Y z3
  Nat.blt 0 p && Nat.beq (q % p) 0 && Nat.beq (u * (N - 1).factorial % p ^ K) 1 &&
    Nat.blt (N ^ 4 * (p ^ K * p ^ K)) Y &&
    agree K p Y (digs (s * (2 * N)) (Y ^ (2 * N)) 7 N
      (lowD (Y ^ (2 * N)) N (z4 * z4))) 0 ws
/- PairEval's convolution invariant with the evaluation point q separated
   from the modulus B^K. The square and digit reductions are unchanged. -/
section
variable (N K B Y q : ℕ)
def State (b Z : ℕ) : Prop := ∃ e : ℕ → ℕ → ℕ, (∀ n j, e n j < B ^ K) ∧
  (∀ n < N, ∀ j < N, (e n j * n.factorial * j.factorial : ZMod (B ^ K)) = zz q b n j) ∧
  Z = ∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n
variable {N K B Y q} {s u : ℕ}
lemma seed_state (hB : 0 < B) (hd : B ∣ q) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7)
    (hu : u * (N - 1).factorial % B ^ K = 1) :
    State N K B Y q 0 (seed N K q B Y u) := by
  refine ⟨fun n j => q ^ (n * j) % B ^ K * inv N K B u n * inv N K B u j % B ^ K,
    fun n j => Nat.mod_lt _ (by positivity), fun n hn j hj => ?_, ?_⟩
  · have h1 := inv_mul hu hn
    have h2 := inv_mul hu hj
    rw [ZMod.natCast_mod, zz]
    push_cast
    rw [ZMod.natCast_mod, Nat.cast_pow]
    linear_combination (q : ZMod (B ^ K)) ^ (n * j) * (inv N K B u j * j.factorial) * h1
      + (q : ZMod (B ^ K)) ^ (n * j) * h2
  · simp only [seed, bld_eq _ _ 7 N _ hN hN7, zero_add]
    refine sum_congr rfl fun n _ => congrArg (· * _) (sum_congr rfl fun j _ => ?_)
    cases e : Nat.blt (n * j) K with
    | true => rfl
    | false =>
      have hk : K ≤ n * j := by
        by_contra! h
        have : Nat.blt (n * j) K = true := Nat.ble_eq_true_of_le h
        simp [e] at this
      have hz := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hd K).trans (pow_dvd_pow q hk))
      simp [hz]
lemma next_state (hs : Y = 2 ^ s) (hB : 0 < B) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hu : u * (N - 1).factorial % B ^ K = 1)
    (hY : N ^ 4 * (B ^ K * B ^ K) < Y) {b Z : ℕ} (h : State N K B Y q b Z) :
    State N K B Y q (b + 1) (next N K B s Y Z) := by
  obtain ⟨e, he, hz, rfl⟩ := h
  have hP : 0 < B ^ K := by positivity
  set c : ℕ → ℕ → ℕ := fun n j => ∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = n then
    (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0) else 0 with hc
  have hcY : ∀ n j, c n j < Y := by
    intro n j
    refine lt_of_le_of_lt ?_ hY
    have h1 : ∀ a a', (∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then e a i * e a' i' else 0)
        ≤ N * (N * (B ^ K * B ^ K)) := by
      intro a a'
      refine (sum_le_card_nsmul _ _ (N * (B ^ K * B ^ K)) fun i _ => ?_).trans (by simp)
      refine (sum_le_card_nsmul _ _ (B ^ K * B ^ K) fun i' _ => ?_).trans (by simp)
      split_ifs
      · exact Nat.mul_le_mul (he _ _).le (he _ _).le
      · exact Nat.zero_le _
    refine (sum_le_card_nsmul _ _ (N * (N * (N * (B ^ K * B ^ K)))) fun a _ => ?_).trans
      (le_of_eq (by simp; ring))
    refine (sum_le_card_nsmul _ _ (N * (N * (B ^ K * B ^ K))) fun a' _ => ?_).trans (by simp)
    split_ifs
    · exact h1 a a'
    · exact Nat.zero_le _
  have hsq : (∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
      * (∑ n ∈ range N, (∑ j ∈ range N, e n j * Y ^ j) * (Y ^ (2 * N)) ^ n)
      = ∑ n ∈ range (2 * N), (∑ j ∈ range (2 * N), c n j * Y ^ j) * (Y ^ (2 * N)) ^ n := by
    rw [mul_dig]
    refine sum_congr rfl fun n _ => ?_
    congr 1
    simp only [hc, sum_mul]
    rw [sum_comm (s := range (2 * N))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (s := range (2 * N))]
    refine sum_congr rfl fun a' _ => ?_
    split_ifs
    · rw [← sum_mul, mul_dig]
    · simp
  refine ⟨fun n j => c n j % B ^ K, fun n j => Nat.mod_lt _ hP, fun n hn j hj => ?_, ?_⟩
  · -- binomial weights
    have key : ∀ (m : ℕ) (_ : m < N) (F : ℕ → ℕ → ZMod (B ^ K)),
        (∑ a ∈ range N, ∑ a' ∈ range N, if a + a' = m then F a a' else 0)
          = ∑ a ∈ range (m + 1), F a (m - a) := by
      intro m hm F
      rw [← sum_subset (range_subset_range.2 (show m + 1 ≤ N by omega))]
      · refine sum_congr rfl fun a ha => ?_
        rw [mem_range] at ha
        rw [sum_eq_single (m - a) (fun k _ hk => if_neg (by omega))
          (fun h => absurd (mem_range.2 (by omega)) h), if_pos (by omega)]
      · intro a _ ha
        rw [mem_range] at ha
        exact sum_eq_zero fun a' _ => if_neg (by omega)
    have un : ∀ m < N, IsUnit (m.factorial : ZMod (B ^ K)) := fun m hm =>
      IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (inv_mul hu hm))
    rw [ZMod.natCast_mod, hc]
    push_cast
    rw [key n hn fun a a' => ∑ i ∈ range N, ∑ i' ∈ range N, if i + i' = j then (e a i * e a' i' : ZMod (B ^ K)) else 0]
    simp only [key j hj, zz, sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun i hi => ?_
    rw [mem_range] at ha hi
    have h1 := hz a (by omega) i (by omega)
    have h2 := hz (n - a) (by omega) (j - i) (by omega)
    have h3 : (n.choose a * a.factorial * (n - a).factorial : ZMod (B ^ K)) = n.factorial := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ n))
    have h4 : (j.choose i * i.factorial * (j - i).factorial : ZMod (B ^ K)) = j.factorial := by
      exact_mod_cast congrArg (Nat.cast (R := ZMod (B ^ K))) (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ j))
    push_cast
    rw [← h1, ← h2, ← h3, ← h4]
    ring
  · have hX : 0 < Y ^ (2 * N) := pow_pos ((Nat.zero_le _).trans_lt (hcY 0 0)) _
    unfold next
    have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
    rw [red_eq hs' _ 7 N _ hN hN7, lowD_eq hs', hsq]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    rw [dig_low _ _ _ _ hn, dig_sum (Y ^ (2 * N)) (2 * N) (fun n => ∑ j ∈ range (2 * N), c n j * Y ^ j)
      (fun n => sum_lt Y (c n) (hcY n) _) n (by omega), red_eq hs _ 7 N _ hN hN7]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [dig_sum Y (2 * N) (c n) (hcY n) j (by omega)]
lemma State.read (hs : Y = 2 ^ s) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ} (h : State N K B Y q b Z) {n j : ℕ}
    (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N Z).getD n 0 / Y ^ j % Y) * n.factorial * j.factorial % B ^ K = zz q b n j % B ^ K := by
  obtain ⟨e, he, hz, rfl⟩ := h
  have heY : ∀ n j, e n j < Y := fun n j => (he n j).trans_le hY
  have hY0 : 0 < Y := (Nat.zero_le _).trans_lt (heY 0 0)
  rw [digs_eq (show Y ^ (2 * N) = 2 ^ (s * (2 * N)) by rw [hs, ← pow_mul]) 7 N _ hN hN7, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range,
    dig_sum (Y ^ (2 * N)) N (fun n => ∑ j ∈ range N, e n j * Y ^ j)
      (fun n => (sum_lt Y (e n) (heY n) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N (e n) (heY n) j hj]
  have := hz n hn j hj
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact this)
lemma read_sq (hs : Y = 2 ^ s) (hB : 0 < B) (hY : B ^ K ≤ Y) (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) {b Z : ℕ}
    (h : State N K B Y q b (next N K B s Y Z)) {n j : ℕ} (hn : n < N) (hj : j < N) :
    ((digs (s * (2 * N)) (Y ^ (2 * N)) 7 N (lowD (Y ^ (2 * N)) N (Z * Z))).getD n 0 / Y ^ j % Y) * n.factorial
      * j.factorial % B ^ K = zz q b n j % B ^ K := by
  have hs' : Y ^ (2 * N) = 2 ^ (s * (2 * N)) := by rw [hs, ← pow_mul]
  have hP : 0 < B ^ K := by positivity
  have hY0 : 0 < Y := hP.trans_le hY
  rw [← h.read hs hY hN hN7 hn hj]
  simp only [digs_eq hs' 7 N _ hN hN7]
  rw [List.getD_eq_getElem _ _ (by simpa using hn), List.getD_eq_getElem _ _ (by simpa using hn)]
  simp only [List.getElem_map, List.getElem_range]
  have hc : ∀ r j, r / Y ^ j % Y % B ^ K < Y := fun r j => (Nat.mod_lt _ hP).trans_le hY
  conv_rhs =>
    rw [next, red_eq hs' _ 7 N _ hN hN7]
    simp only [red_eq hs _ 7 N _ hN hN7]
  generalize lowD (Y ^ (2 * N)) N (Z * Z) = S
  rw [dig_sum (Y ^ (2 * N)) N
      (fun n => ∑ j ∈ range N, (S / (Y ^ (2 * N)) ^ n % Y ^ (2 * N)) / Y ^ j % Y % B ^ K * Y ^ j)
      (fun n => (sum_lt Y _ (hc _) N).trans_le (Nat.pow_le_pow_right hY0 (by omega))) n hn,
    dig_sum Y N _ (hc _) j hj]
  simp [Nat.mul_mod]
end
section
variable {N K q s p u : ℕ} {ws : List ℕ}
def Residue (K q p : ℕ) (ws : List ℕ) : Prop :=
  ∀ i (hi : i < ws.length), zz q 5 ((i + 1) / 2) (i / 2) ≡ ws[i] [MOD p ^ K]
lemma agree_read {Y : ℕ} {d : List ℕ} :
    ∀ (l : List ℕ) (t : ℕ), agree K p Y d t l = true → ∀ i (hi : i < l.length),
    (d.getD ((t + i + 1) / 2) 0 / Y ^ ((t + i) / 2) % Y) * ((t + i + 1) / 2).factorial *
      ((t + i) / 2).factorial % p ^ K = l[i] % p ^ K
  | [], _, _, _, hi => by simp at hi
  | r :: l, t, h, i, hi => by
    rw [agree, Bool.and_eq_true] at h
    cases i with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ i =>
      have := agree_read l (t + 1) h.2 i (by simpa using hi)
      simpa [add_assoc, add_comm 1 i] using this
lemma test_sound (hN : 0 < N) (hN7 : N ≤ 2 ^ 7) (hl : ws.length < 2 * N)
    (h : test N K q s p u ws = true) : Residue K q p ws := by
  simp only [test, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, hd⟩, hu⟩, hy⟩, ha⟩ := h
  have hb : 0 < p := Nat.le_of_ble_eq_true hb
  have hd := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
  have hu := Nat.eq_of_beq_eq_true hu
  have hy : N ^ 4 * (p ^ K * p ^ K) < 2 ^ s := Nat.le_of_ble_eq_true hy
  have hy' : p ^ K ≤ 2 ^ s := by
    have hh : 1 * (1 * p ^ K) ≤ N ^ 4 * (p ^ K * p ^ K) :=
      Nat.mul_le_mul (show 0 < N ^ 4 by positivity) (Nat.mul_le_mul_right _ (show 0 < p ^ K by positivity))
    omega
  have step {b Z : ℕ} (h : State N K p (2 ^ s) q b Z) := next_state rfl hb hN hN7 hu hy h
  have z0 := seed_state (Y := 2 ^ s) hb hd hN hN7 hu
  have z5 := step (step (step (step (step z0))))
  intro i hi
  have e := agree_read ws 0 ha i hi
  rw [zero_add, read_sq rfl hb hy' hN hN7 z5 (by omega) (by omega)] at e
  exact e
lemma join {a b : ℕ} (hc : Nat.Coprime a b) (ha : Residue K q a ws)
    (hb : Residue K q b ws) : Residue K q (a * b) ws := by
  intro i hi
  rw [mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow K K)).mp ⟨ha i hi, hb i hi⟩
end
def rounded (q C : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, w, a, r =>
    Nat.beq (r % 2 ^ 21) (((a + w % q) * 2 ^ 20 + C - 1) / C) &&
      rounded q C k (w / q) (a + w % q) (r / 2 ^ 21)
lemma rounded_eq (q C : ℕ) : ∀ k w a r, rounded q C k w a r = true → ∀ T < k,
    r / (2 ^ 21) ^ T % 2 ^ 21 =
      ((a + ∑ j ∈ range (T + 1), w / q ^ j % q) * 2 ^ 20 + C - 1) / C
  | 0, _, _, _, _, _, hT => by omega
  | k + 1, w, a, r, h, T, hT => by
    rw [rounded, Bool.and_eq_true] at h
    cases T with
    | zero => simpa using Nat.eq_of_beq_eq_true h.1
    | succ T =>
      have := rounded_eq q C k _ _ _ h.2 T (by omega)
      rw [sum_range_succ']
      simp only [Nat.div_div_eq_div_mul, ← pow_succ'] at this
      simpa only [pow_zero, Nat.div_one, add_assoc, add_comm, add_left_comm] using this
lemma round_real (a C : ℕ) (hC : 0 < C) :
    (a * 2 ^ 20 + C - 1) / C = ⌈(2 : ℝ) ^ 20 * (a / (C : ℝ))⌉₊ := by
  refine eq_of_forall_ge_iff fun b => ?_
  rw [Nat.ceil_le, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm ((2 : ℝ) ^ 20),
    ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hC, Nat.succ_mul]
  norm_cast
  omega
def audit (K q : ℕ) (ws tab : List ℕ) (t : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => Nat.blt (32 ^ t) q &&
    rounded q (32 ^ t) K (ws.getD t 0 % q ^ K) 0 (tab.getD t 0) &&
    audit K q ws tab (t + 1) n
lemma audit_at (K q : ℕ) (ws tab : List ℕ) : ∀ t n, audit K q ws tab t n = true →
    ∀ i, t ≤ i → i < t + n → 32 ^ i < q ∧
      rounded q (32 ^ i) K (ws.getD i 0 % q ^ K) 0 (tab.getD i 0) = true
  | _, 0, _, _, _, _ => by omega
  | t, n + 1, h, i, hi, hi' => by
    rw [audit, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | ht
    · exact ⟨Nat.le_of_ble_eq_true h.1.1, h.1.2⟩
    · exact audit_at K q ws tab (t + 1) n h.2 i ht (by omega)
lemma audited {K q : ℕ} {ws tab : List ℕ} (h : Residue K q q ws) (hl : tab.length ≤ ws.length)
    (ha : ∀ i < tab.length, 32 ^ i < q ∧
      rounded q (32 ^ i) K (ws.getD i 0 % q ^ K) 0 (tab.getD i 0) = true)
    (i : ℕ) (hi : i < tab.length) (T : ℕ) (hT : T < K) :
    ent tab[i] T = ⌈(2 : ℝ) ^ 20 * pT (Fin (2 ^ 5)) ((i + 1) / 2) (i / 2) (T + 1)⌉₊ := by
  have hw := hi.trans_le hl
  obtain ⟨hq, hr⟩ := ha i hi
  have e : (i + 1) / 2 + i / 2 = i := by omega
  have hm : zz q 5 ((i + 1) / 2) (i / 2) % q ^ K = ws[i] % q ^ K := h i hw
  rw [List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hi, ← hm] at hr
  have hb : (2 ^ 5) ^ ((i + 1) / 2 + i / 2) < q := by rw [e]; exact hq
  have he := rounded_eq _ _ _ _ _ _ hr T hT
  rw [zero_add, sum_congr rfl fun j hj => dig_num hb (by rw [mem_range] at hj; omega),
    round_real _ _ (by positivity)] at he
  rw [ent, he, pT_num, e, Fintype.card_fin, Nat.cast_pow]
  rfl
end Split5
set_option maxRecDepth 8192 in
theorem tab5_len : tab5.length = 145 := by decide
namespace Cert32
open Cyclic
lemma wide_entry (k r T : ℕ) (hT : T < k) :
    Triangle.entry (wide k r) T = scale (ent r T) := by
  induction k generalizing r T with
  | zero => omega
  | succ k ih =>
    have h : scale (r % 2^21) < 2^33 := by
      have := Nat.mod_lt r (by decide : 0 < 2^21)
      unfold scale
      cases Nat.beq (r % 2^21) (2^20) <;> simp only [cond_true, cond_false] <;> omega
    rw [wide, Triangle.entry]
    cases T with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, ent, pow_zero, Nat.div_one]
    | succ T =>
      rw [pow_succ' (2^33 : ℕ) T, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h, zero_add]
      have he := ih (r / 2^21) T (by omega)
      simp only [Triangle.entry, ent, Nat.div_div_eq_div_mul, ← pow_succ'] at he
      exact he
theorem read {n h i : ℕ} (ht : Triangle.Upper32 32 160 n h (rows32 n h))
    (hi : i < tab5.length) (ha : 2*n < i) (hb : i ≤ 2*(n+h)) (T : ℕ) (hT : T < 160) :
    pT (Fin (2 ^ 5)) ((i+1)/2) (i/2) (T+1) ≤ (ent tab5[i] T : ℝ) / 2^20 := by
  have he := ht i ha hb T hT
  have hl : i-2*n-1 < (rows32 n h).length := by
    simp only [rows32,List.length_map,List.length_take,List.length_drop]
    omega
  rw [List.getD_eq_getElem _ _ hl] at he
  simp only [rows32, List.getElem_map, List.getElem_take, List.getElem_drop,
    show 2*n+1+(i-2*n-1) = i by omega, wide_entry _ _ T hT, scale] at he
  cases h : Nat.beq (ent tab5[i] T) (2^20)
  · rw [h,cond_false,Nat.cast_mul] at he
    refine he.trans_eq ?_
    push_cast
    ring
  · rw [Nat.beq_eq.mp h, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    exact pr_le_one _
theorem first (i : ℕ) (hi : i < tab5.length) (h : i < 33) (T : ℕ) (hT : T < 160) :
    pT (Fin (2 ^ 5)) ((i+1)/2) (i/2) (T+1) ≤ (ent tab5[i] T : ℝ) / 2^20 := by
  have e := check_sound early 4 (by simp) i (by simp [hi,h]) T hT
  simpa only [List.getElem_cons_succ,List.getElem_cons_zero,List.getElem_take] using e
theorem grid16 : Triangle.Upper32 32 160 16 13 (rows32 16 13) :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok16
theorem grid29 : Triangle.Upper32 32 160 29 13 (rows32 29 13) :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok29
theorem grid42 : Triangle.Upper32 32 160 42 9 (rows32 42 9) :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok42
theorem grid51 : Triangle.Upper32 32 160 51 11 (rows32 51 11) :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok51
theorem grid62 : Triangle.Upper32 32 160 62 10 (rows32 62 10) :=
  Grid.block_sound ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩ (by decide) (by decide) (by decide) (by decide) ok62
end Cert32
open Cert32 in
theorem tab5_bound (i : ℕ) (hi : i < tab5.length) (T : ℕ) (hT : T < 160) :
    pT (Fin (2 ^ 5)) ((i + 1) / 2) (i / 2) (T + 1) ≤ (ent tab5[i] T : ℝ) / 2 ^ 20 := by
  by_cases a : i < 33
  · exact first i hi a T hT
  by_cases b : i ≤ 58
  · exact read grid16 hi (by omega) b T hT
  by_cases c : i ≤ 84
  · exact read grid29 hi (by omega) c T hT
  by_cases d : i ≤ 102
  · exact read grid42 hi (by omega) d T hT
  by_cases e : i ≤ 124
  · exact read grid51 hi (by omega) e T hT
  have := tab5_len
  exact read grid62 hi (by omega) (by omega) T hT
theorem pair_law5 {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = 2 ^ 5)
    {t : ℕ} (ht : t < tab5.length) {T : ℕ} (hT : T < 160) :
    pT R ((t + 1) / 2) (t / 2) (T + 1) ≤ (ent tab5[t] T : ℝ) / 2 ^ 20 := by
  rw [pT_congr (S := Fin (2 ^ 5)) (by simpa using hR)]
  exact tab5_bound t ht T hT
namespace Cyclic.Grid
def reduced (p : Grid) : Tree → ℕ × Bool
  | .one => (p.makeBase, true)
  | .add a b =>
    let x := p.reduced a
    let y := p.reduced b
    let z := bif Nat.ble 2 a.count && Nat.ble a.count 32 then
        short p.b p.size x.1 y.1 else fold p.b p.size (x.1*y.1)
    (round (2^p.b) p.size p.f p.f z, x.2 && y.2 &&
      Nat.beq (Nat.land (Nat.shiftRight z (p.f+p.f)) (mask (2^p.b) p.size (p.b-(p.f+p.f)))) 0)
theorem reduced_eq (p : Grid) (a : Tree) : p.reduced a = p.power a := by
  induction a with
  | one => rfl
  | add a b ha hb =>
    simp only [reduced, power, ha, hb, short_eq, Bool.cond_self]
    rfl
theorem reduced_ok {p : Grid} {a : Tree} {c K n h : ℕ} {rows : List ℕ}
    (ok : (let v := p.reduced a
           v.2 && p.checks c v.1 K (n+h) n (sides p.L c (n+h)) rows h) = true) :
    p.block a c K n h rows = true := by
  rw [reduced_eq] at ok
  exact certified ok
end Cyclic.Grid
namespace GF
open Cyclic
set_option exponentiation.threshold 5000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def v64 := Grid.Tree.add Cert32.t32 Cert32.t32
def v128 := Grid.Tree.add v64 v64
def v256 := Grid.Tree.add v128 v128
def v512 := Grid.Tree.add v256 v256
def v33 := Grid.Tree.add Cert32.t32 .one
def v66 := Grid.Tree.add v33 v33
def v67 := Grid.Tree.add v66 .one
def v134 := Grid.Tree.add v67 v67
def v135 := Grid.Tree.add v134 .one
def v270 := Grid.Tree.add v135 v135
def v540 := Grid.Tree.add v270 v270
def g512x0 : List ℕ := [
  padded 72 0 72 4294967296 0x0,
  padded 72 0 1 4286578689 0x0,
  padded 72 0 1 4278206465 0x3fff,
  padded 72 0 1 4261511073 0x7c0000003e00017f5f,
  padded 72 0 1 4244880865 0x17c000002be0003bc21,
  padded 72 0 1 4220057253 0x47c00000e2e0008ee6c,
  padded 72 0 1 4195378902 0x1000000018000009140000292200104ffa,
  padded 72 0 1 4162698968 0x30000000580000128400006f6c001d8270,
  padded 72 0 1 4130273781 0x60000000e000001fdc0000eb5a002e7c2c,
  padded 72 0 1 4090097558 0xc000000220000037dc0001e6f20048edd3,
  padded 72 0 1 4050312446 0x1600000044000005954000368c0006911a7,
  padded 72 0 1 4003081270 0x280000008700000922400060dc60096ff8f,
  padded 72 0 1 3956401312 0x200000041000000ef00000e1840009c7e000ccc62b,
  padded 72 0 1 3902629515 0x60000006a000001a9800016378000fb7f601152ded]
theorem ok512x0 : Triangle.block 7 512 127 72 0 [[1]] g512x0 7 = true := by decide +kernel
def g512x7 : List ℕ := [
  padded 72 3072 1 3849589150 0xe000000a4000002bc00002180800179e700167b63d,
  padded 72 3072 1 3789854519 0x400000018000000fe0000048a00003359400235cf601d21133,
  padded 72 3072 1 3731047595 0x40000002a0000017a0000071f00004bc280032583a0248d9b1,
  padded 72 3072 1 3665980829 0xc000000480000023900000b46000070fbc00477a5202dcd395,
  padded 72 3072 1 3602049772 0x800000014000000720000033d000011180000a2cf80061938e037f7037,
  padded 72 3072 1 3532323221 0x1000000020000000b4000004c700001a200000ec1c00084e74c04449c10,
  padded 72 3072 1 3463947593 0x100000003000000114000006de0000268c80014bf5800af6a58051a6bb3,
  padded 72 3072 1 3390263544 0x200000004c000001a6000009ff0000393f0001d44ac00e710fa0617f9e4,
  padded 72 3072 1 3318148282 0x28000000740000027000000e3e000052818002828bc01289fca0727de06,
  padded 72 3072 1 3241227096 (h6% "AQAAAAQAAAALAAAAOiAAAUhAAAd3gAA3LxQBfBeeCGRWRQ"),
  padded 72 3072 1 3166090703 (h6% "AQAAAAWAAAAQgAAAVEAAAc+wAAqH8ABJ/AgB3KxKCbRvug"),
  padded 72 3072 1 3086659062 (h6% "AgAAAAgAAAAYgAAAewAAApUwAA7maABjOMgCVMe4CzVxdw"),
  padded 72 3072 1 3009222032 (h6% "AwAAAAuAAAAjgAAAr6AAA52gABSXUACCMlwC3aMYDMrkgA"),
  padded 72 3072 1 2928001573 (h6% "BAAAABAAAAA0AAAA/EAABRmAAByCuACqxpwDhGuEDpTv8Q"),
  padded 72 3072 1 2848975302 (h6% "BgAAABYAAABKwAABY8AABxEAACalmADbt+gEP++oEHOxtA"),
  padded 72 3072 1 2766671880 (h6% "AgAAAAkAAAAfAAAAa8AAAfigAAnYoAA0b/gBGnVgBSB0JhKJ+1I"),
  padded 72 3072 1 2686748292 (h6% "AgAAAA0AAAArAAAAmMAAAr/gAA188ABFy3gBZPJwBhnrChS0qlg"),
  padded 72 3072 1 2604042080 (h6% "BAAAABIAAAA8AAAA2cAAA9tAABKMcABc69gBwpjEBz/78hcY+iA"),
  padded 72 3072 1 2523884170 (h6% "BgAAABkAAABTAAABMUAABVNAABkYQAB5kuACMDYMCINMMBmQwuc"),
  padded 72 3072 1 2441420786 (h6% "BAAAAAoAAAAjAAAAdAAAAa6AAAdjIAAiCXAAnwTgAreifAn7JggcQ2Ay"),
  padded 72 3072 1 2361654249 (h6% "BAAAAA4AAAAxAAAAoAAAAlYAAAoZIAAtc9AAzLtYA1QcHAuUeE4fB+5y"),
  padded 72 3072 1 2280037045 (h6% "CAAAABQAAABDAAAA3oAAA0MAAA3awAA8yVABB2sIBBJluA1qYVYiB5iw"),
  padded 72 3072 1 2201243109 (h6% "DAAAABwAAABcAAABMoAABH3AABK+QABQGtABThTwBOuw4A9lum4lFxVq"),
  padded 72 3072 1 2121026738 (h6% "EAAAACgAAACAAAABqIAABjYAABltIABpopABp1JQBfAr1BGllxwoYQmL"),
  padded 72 3072 1 2043736301 (h6% "CAAAABQAAAA4AAAArwAAAkaAAAh6QAAiB+AAiWKQAhFnwAcWbWQUDmr8K7glag"),
  padded 72 3072 1 1965421620 (h6% "CAAAABwAAABMAAAA8QAAAyOAAAucwAAtogAAsrHwApVbgAhykTQWw05IL0gvRQ"),
  padded 72 3072 1 1890110727 (h6% "EAAAACgAAABoAAABSAAABEkAAA+1gAA8Z+AA5W2wAzBagAn39igZpBEwMuI4hA"),
  padded 72 3072 1 1814141058 (h6% "EAAAADQAAACQAAABwwAABeCAABVPQABQDeABJndAA+50MAu/I+gc1822NrLPJA"),
  padded 72 3072 1 1741227735 (h6% "GAAAAEgAAADGAAACZgAAB/sAAByQAABoy4ABdWKABMtHyA23mVwgOYh8OonRqQ"),
  padded 72 3072 1 1667986489 (h6% "EAAAACgAAABkAAABEAAAA0gAAArgAAAmXIAAiUIAAdkkcAXWnCgP/sE4I/RHxj6UPQU"),
  padded 72 3072 1 1597828900 (h6% "EAAAADgAAACEAAABcAAABHMAAA6rgAAy7wAAsa5AAlDQAAcJ70ASf4wQJ940ZkKhKyQ"),
  padded 72 3072 1 1527638491 (h6% "IAAAAEgAAAC0AAAB+AAABhEAABPZgABDt8AA5gagAuYV8Ah5fJgVXLLQLCYZJEbdsZA"),
  padded 72 3072 1 1460534372 (h6% "IAAAAGAAAAD0AAACrAAACDMAABqWAABZCkABJn7gA5c2wAob7rgYe+kIMJ1MKEsYk6I"),
  padded 72 3072 1 1393656368 (h6% "MAAAAIAAAAFMAAADpgAACyAAACOwAAB1K8ABeOvABHFn4AwKvegcBZDoNXYjyk9+rQc"),
  padded 72 3072 1 1329843623 (h6% "IAAAAEAAAACwAAABwAAABO4AAA72AAAvbYAAmI3AAd1cAAVxpgAOOPBYH9l4SDp9RpJT3tXu"),
  padded 72 3072 1 1266480017 (h6% "IAAAAGAAAADwAAACYAAABrIAABQvAAA/IgAAxrEAAlwzoAaplNAQxgkoJCXyBD/oTcpYZWLG"),
  padded 72 3072 1 1206138396 (h6% "IAAAAIAAAAFAAAADNAAACQYAABr+AABTNoABACXAAvUsQAgUVVAToHxAKMRKQEV/bPZc4adH"),
  padded 72 3072 1 1146433873 (h6% "QAAAALAAAAGwAAAEWAAADDQAACQwAABtzAABSjRAA7QXgAnJA4AW7qW4Lej1KEt7Kcphfyli")]
def p512x7 : Grid := ⟨128, 55, 34, 75, 8, 14, 512, 10500, 10000⟩
theorem ok512x7 : p512x7.block v512 512 72 7 19 g512x7 = true := by
  apply Grid.verify_ok 8
  decide +kernel
def g512x26 : List ℕ := [
  padded 72 1024 1 1089687576 (h6% "YAAAAPAAAAJAAAAF3AAAEGIAADAXAACPfAABpYWABJgNQAvAIBAamWAQM2Y0vFGfmcZmDhhr"),
  padded 72 1024 1 1033732647 (h6% "QAAAAIAAAAFAAAADEAAAB+gAABYOAABABQAAu58AAhnmgAWxXgAOF2ZQHs6oMDl2tfRYJ8ziarjrfA"),
  padded 72 1024 1 980653722 (h6% "QAAAAMAAAAGwAAAEGAAACqAAAB12AABUewAA8wuAAqgEQAb+DYAQw8EQI3CkSD/lQiBe1CXQb1EFcQ"),
  padded 72 1024 1 928488559 (h6% "QAAAAQAAAAJAAAAFgAAADlAAACd0AABvoQABOucAA1snwAiUMeAT6sogKLWs6Ebyu/hl4dN4c/+Vpg"),
  padded 72 1024 1 879100942 (h6% "gAAAAUAAAAMAAAAHYAAAEywAADRoAACSNwABlFEABDPYAApwGAAXfKxQLngM0E5iJUBtDgR0eJeA/Q"),
  padded 72 1024 1 830719785 (h6% "wAAAAcAAAAQQAAAJ6AAAGcAAAEXEAAC/rQACBwuABUIVgAyvGuAbqDGgNPcfOFZ6eBR0l5SefUB9+g"),
  padded 72 1024 1 785003829 (h6% "gAAAAQAAAAJgAAAFcAAADUgAACJUAABcHgAA+SAAApSEgAaF9wAPSvHAIFdkgDwEKWBe9sRsfDkNPoHPN7E"),
  padded 72 1024 1 740359777 (h6% "gAAAAYAAAAMgAAAHUAAAEdAAAC3oAAB50gABQ+oAA0gyAAgVvoASafOAJcObIEPoFjhoI+JUhDKBHoZpwqY"),
  padded 72 1024 1 698257122 (h6% "AQAAAAHAAAAEQAAACcAAABfQAAA88AAAn9AAAaGjAAQjx4AJ8JoAFgIbwCvPKzBMagKocbTt2Iw8b0aK5sld"),
  padded 72 1024 1 657267197 (h6% "AQAAAAKAAAAFoAAADRAAAB/gAABREAAA0doAAhp/AAU34YAMNO+AGkSoQDK/U6BV3NaIe/xJiJSXqeSPap0b"),
  padded 72 1024 1 618685829 (h6% "AYAAAAOAAAAHgAAAEXAAACpwAABrEAABEWQAArCtAAaGV4AO4EyAHyJiIDps8gBf/HZQhqVFtJz7SPaTzhXj"),
  padded 72 1024 1 581236153 (h6% "AQAAAAIAAAAEgAAACiAAABdQAAA4oAAAjZwAAWRaAANwggAIJswAEht7gCTZh6BDKoCAayYPcJIHY+SlqGeImDOoMQ"),
  padded 72 1024 1 546055528 (h6% "AQAAAAMAAAAGAAAADWAAAB8QAABLGAAAufAAAczkAARc3wAKGvCAFeFhQCtT3gBMxXnQdwlcOJ3Ge9CuVV2onHZ8cg"),
  padded 72 1024 1 512006483 (h6% "AgAAAAQAAAAIAAAAEgAAACmQAABj0AAA9GwAAlQyAAWH+QAMg8kAGmfPgDLe40BXntHQhA3v4Ko+rLS3QxvgoLcYMQ"),
  padded 72 1024 1 480082601 (h6% "AgAAAAUAAAAKwAAAF+AAADcwAACDyAABPvAAAv1YAAb1bQAPYl+AH6WUQDtbKABjdplwkdaSsLcM0vTAJ+E6pNMMUA"),
  padded 72 1024 1 449273875 (h6% "AwAAAAcAAAAOgAAAIAAAAEmQAACuQAABoHAAA9ZcAAi/nwAS5AcAJeCNAEUnwmBwvVzQoNUzOMSRF7DJRAWKqOjkOw"),
  padded 72 1024 1 420444174 (h6% "AgAAAAQAAAAJAAAAE0AAACqAAABhcAAA5OAAAhvUAATjggAK6toAFwhHgC0JikBQGXzAfyOvkLCfFADSYgCs0k5RjqzYpwE"),
  padded 72 1024 1 392699585 (h6% "AgAAAAYAAAAMAAAAGcAAADigAACBYAABLQAAArv4AAY5ygANnK8AHAxPgDV51wBco2ggjyqp8MGwSLjg4x4I24YdGLC+4SU"),
  padded 72 1024 1 366787599 (h6% "BAAAAAgAAAAQAAAAIgAAAEsgAACqsAABiTAAA4UgAAfe7gAQ2dUAIezdAD8Z0QBqi5mgoHFSwNOQOBjvpWdc5KNVgLR+FAU"),
  padded 72 1024 1 341919619 (h6% "BAAAAAoAAAAVgAAALYAAAGQAAADhoAACAfgABIgUAAnx1gAU1uAAKPsxgEpZ5oB6W3mAs4oOkObEuPD/DyVs7ePzmLgwzko"),
  padded 72 1024 1 318739308 (h6% "BAAAAAYAAAAOAAAAHIAAADyAAACEYAABKGAAAptQAAXK8AAMeewAGZhdADEvYgBXFu5Ai8ckAMgAX8D6x0TxDqyopPcBmTS7vAcJ"),
  padded 72 1024 1 296553229 (h6% "BAAAAAoAAAATAAAAJgAAAFCAAACvgAABhdAAA2LAAAdnIAAPo+QAH2aqADrzq4Bl3HUAn3CcwN54eoEQJuo5HuY8nQA4ip6/OFVR"),
  padded 72 1024 1 275912926 (h6% "BAAAAAwAAAAZAAAAMoAAAGrAAADngAAB/YAABF44AAllKAATeOgAJkUkAEY45QB2eAnAtPZ9oPZokVEmT22ZL0SJ8QlEoFDCjRmc"),
  padded 72 1024 1 256210619 (h6% "CAAAABAAAAAhAAAAQ4AAAI3AAAExwAACmnAABaLIAAvq9AAYOJIALpXKAFOH24CJlIPAzRV+IRCG6OE92GGxQDEljRJgHrzF0P4s"),
  padded 72 1024 1 237916575 (h6% "DAAAABYAAAAsAAAAWQAAALuAAAGRwAADYkAABzkwAA8EBAAd7ZwAOFkaAGLGtwCe67dA51L7wSwy2dFWIFqZUTIhJRtJh2zI7bnh"),
  padded 72 1024 1 220499815 (h6% "CAAAABAAAAAeAAAAOgAAAHaAAAD4QAACEEAABGaQAAlBkAAS5+wAJPEGAEQRuQB0oxCAt0wJAQSIPAFKNLIRb8aZYWKxoZ0kON5ky/gY4A"),
  padded 72 1024 1 204359294 (h6% "CAAAABQAAAAoAAAATQAAAJ0AAAFHQAACssAABa+wAAvIgAAXpcwALU5+AFG6twCI8+cA0lZugSQdkOFp07vRih1QsXQ0POUs769eztwP3w"),
  padded 72 1024 1 189032636 (h6% "EAAAABwAAAA0AAAAZwAAANCAAAGwQAADh+AAB1lgAA7+cAAdjbwAN4CQAGH/nwCgknIA8QEZgUcKVyGL6f2Rpcp7wYYj8fE1o4hU0aye0g"),
  padded 72 1024 1 174856575 (h6% "EAAAACQAAABGAAAAiAAAAROAAAI3gAAEl+AACXAgABL04AAksuAAQ5KOAHTSaAC7QOuBEs5VQWyWEGGvpeXxwhUC8ZgE+P0+GU4g1FfbOQ"),
  padded 72 1024 1 161429782 (h6% "EAAAABgAAAAwAAAAXAAAALUAAAFtAAAC6kAABfpgAAwekAAX86AALYbcAFIqmgCLEQIA2gtwgTjgOkGV11pB1fKZMd+ojnGqQHwFRoPuCNbvDV4"),
  padded 72 1024 1 149035003 (h6% "EAAAACAAAABAAAAAegAAAPAAAAHggAAD0AAAB7vgAA93MAAeEogAOCDYAGNRXgCknzsA/JiaAWKUD0HB8U8h/eVUMf3CFSG8W28NTqvigNliSxc"),
  padded 72 1024 1 137325032 (h6% "EAAAADAAAABUAAAAogAAAT4AAAJ6gAAE/UAACgHgABO6cAAlukgARR+UAHfkrgDCmCUBJC8JAZE7pwHyGojiKHl2oh0RzFHOvYGhVsFYFtvBO4o"),
  padded 72 1024 1 126536033 (h6% "IAAAADgAAABwAAAA2AAAAaQAAANBAAAGfoAADN9AABkC0AAvClgAVJ2kAI/m5ADkyqgBUFGLAcQIeUIlTniCVKs3UjzMS0ng7XH5XpCJEt390gs"),
  padded 72 1024 1 116368606 (h6% "MAAAAFAAAACYAAABHgAAAisAAARHAAAIdMAAEI5AAB+w4AA6mRgAZ3VYAKx73gEMmtsBgokHAfx/f0Jc4/eig4UL4l2lJ7HzUNuRZkbLkOAmLJk"),
  padded 72 1024 1 107018949 (h6% "IAAAADAAAABoAAAAyAAAAXoAAALbAAAFmAAACvMAABUqoAAn6WAASI64AH3C+ADNmiYBOboNAborB4I5n1TCl6wGgrPq2aJ+ylniBXFD+W20MlTiLfeu"),
  padded 72 1024 1 98229729 (h6% "IAAAAFAAAACQAAABCAAAAfQAAAPEAAAHUgAADi6AABsNoAAyOpAAWb/gAJiuVAD0vEwBbeI5AfkKboJ9Iv1C1x2DYub0yZKg8aSyF7Gm4XUDMObkIeET"),
  padded 72 1024 1 90163053 (h6% "QAAAAGAAAADAAAABXAAAApQAAATyAAAJiAAAEkMAACJfgAA+1mAAbl4AALhSIAEhxUYBqJw4Aj5EzILFzx7DGdzWYxtvrsLDRESaKZ83wXwHusrl9yly"),
  padded 72 1024 1 82598470 (h6% "QAAAAJAAAAD4AAAB0AAAA2oAAAaAAAAMaoAAF4RAACum4ABOixAAh5FYAN45RAFWmUwB7AWQAov+bQMVlwYDYYAmo1J/zWLmePXqO5nWFYLpXbrnuSfK"),
  padded 72 1024 1 75669167 (h6% "QAAAAGAAAACwAAABUAAAAmQAAAR+AAAIfwAAEBYAAB4cQAA3HMAAYZrQAKWUIAEKd1wBkv0kAjdxYwLhERgDav59A6x93kOK3KzTCbYxok0zLxmJf+dC6V6MFQ"),
  padded 72 1024 1 69186914 (h6% "QAAAAIAAAADwAAABuAAAAywAAAXqAAALHwAAFNkAACaLAABFiQAAeSwwAMn8yAE/FCwB2VPUAo1u6AM/+WsDyDKaw/yKMYPFtOgTLbJ/Kl7HmeWP8AQe6vFwEg"),
  padded 72 1024 1 63260511 (h6% "QAAAAMAAAAFAAAACSAAABDAAAAfEAAAOewAAGt8AADEOwABXOsAAlZQwAPUMIAF8E5gCKTX8Au0LzQOnQLcEK2/dhE/tBGQBrP+DUZOUSm/t64WWFUfm7GnO5A"),
  padded 72 1024 1 57729769 (h6% "gAAAAOAAAAGwAAADCAAABYgAAAoyAAAS3gAAIqIAAD5pgABtVkAAuHFwASjnwAHEGEQChZySA1lXSQQZwhaElx3VxKh24cQ/+/4Ddg6fMoD+l3GcEYpa7dCeTg"),
  padded 72 1024 1 52683042 (h6% "wAAAAUAAAAJAAAAEAAAAB0QAAA1WAAAYdQAALGUAAE71AACIRwAA4i2AAWXSGAIXCdgC7eI8A9EHYwSVqSQFCSwJBQRBkmR/NhKDmkqNapGWKKWhxAWo7x8BuQ"),
  padded 72 1024 1 47984457 (h6% "gAAAAQAAAAGgAAAC8AAABUgAAAmUAAARcgAAH7UAADjkgABj0wAAqbIAARUHkAGup9ACeEgsA2WuqARXuWUFHjSnBYQ8UAVlN8/EwJi4s776HoKiCOSxp0vO3PBc46E"),
  padded 72 1024 1 43705331 (h6% "gAAAAUAAAAJAAAAD8AAABvgAAAyQAAAWuAAAKOUAAEiDgAB9ggAA0iUgAVF94AIDpCAC541IA+wIWATrtyEFsSUYhgXskYXJRrDFAqri4+NHYFqx+XoFrIudxPGEbns"),
  padded 72 1024 1 39730800 (h6% "AQAAAAHAAAADAAAABTAAAAkwAAAQfAAAHZoAADS9AABcYgAAna1AAQP2YAGaoqACaIpIA2kcoASFX6YFkTlgBlIg7AaRF9nGMnCPJUaucAQH4aFiwbfG1bGf3ErynJlo"),
  padded 72 1024 1 36118064 (h6% "AQAAAAJAAAAD4AAABtAAAAwYAAAVkAAAJmAAAEOqAAB1EAAAxQMAAT/cYAHxBaAC3YAgA/xrQAUwTDQGRgcjBv5wVgcjBxYGnng7ZYsgdPQr99qy0Ozp0bZuj2DzoHan"),
  padded 72 1024 1 32770347 (h6% "AQAAAAGAAAADAAAABUAAAAkQAAAP8AAAHDQAADHEAABWygAAlD4AAPXvAAGJHEACWMrgA2dm+ASmyqQF8iGUBw8BCQe6JBwHvsyMBw90yYXRRSKUUDT84t/kMM27EZHO9JYg5g"),
  padded 72 1024 1 29733229 (h6% "AQAAAAKAAAAEAAAABuAAAAvwAAAU6AAAJLgAAEA2AABuvQAAurmAATFdQAHgmYAC0ovgBAY6QAVnTIAGyOkAB+lTCQiB/9MIYVpbB4MCKqYXk0GEc86Peu5NWAW/cf909Xl1Jg"),
  padded 72 1024 1 26925445 (h6% "AgAAAAMAAAAFQAAACSAAAA/AAAAbaAAAL9gAAFLaAACNPAAA6wQAAXrEwAJK18ADY8mwBMA4yAZEfeAHuvO6CNqQaQlaf7gJDfcrh/tI/iZfT0kUl2pRIvxvA13Dp0N29k/HZw"),
  padded 72 1024 1 24383068 (h6% "AgAAAAQAAAAHAAAADAAAABSwAAAj2AAAPggAAGpeAACzMQABJjyAAdNcAALI6OAEDRjABZUVsAc85wwIxZhcCd8w0Qo/17YJwT4wCHXCp0am7WC0ukXLEwn/nFXHnVag9xWksQ"),
  padded 72 1024 1 22038090 (h6% "AgAAAAMAAAAFgAAACUAAAA/gAAAbMAAALuAAAFB0AACIhAAA4zYAAXANgAJABsADYPFgBNWxUAaMtOAIWICwCfA/gAr9gxoLNu8WCn6mz4j0peum77BIpN0Az/sXQRHly2lWmvfPrtc")]
def p512x26 : Grid := ⟨129, 55, 50, 75, 8, 36, 512, 11443, 10000⟩
theorem ok512x26 : p512x26.block v512 512 72 26 26 g512x26 = true := by
  apply Grid.verify_ok 8
  decide +kernel
def g512x52 : List ℕ := [
  padded 72 2048 1 19918856 (h6% "AgAAAAQAAAAHgAAADEAAABTgAAAjsAAAPQgAAGfUAACuVAABHp0AAcn/gALCUwAEFC1ABb4KEAemWIAJlRrQCzdkkAwxMRIMO2Dmi0J3Bsl1TsKHOA0ylP7iJ/sj8G9Zzvnc1Ph7Cp8"),
  padded 72 2048 1 17968647 (h6% "AgAAAAYAAAAJgAAAEEAAABugAAAu0AAAT3gAAIYAAADehAABaUUAAjlagANhDwAE6tvgBs97UAjr2DAK/EtEDKOffA2BS8MNUn1ujBBSmYn5/o0ngUNAhSCDGzswSvEx0mHdhvkbutM"),
  padded 72 2048 1 16209566 (h6% "BAAAAAgAAAANAAAAFYAAACRAAAA9IAAAZxAAAKwYAAEamAABxQwAAsAtAAQeKwAF5lWACAo40Apbz9AMivIEDjBkNA7oli4Od0AMDOQt7cp/+ahnycxB5UE0s9s8FCEF1ZJVxPmvZhA"),
  padded 72 2048 1 14594469 (h6% "BAAAAAYAAAAKAAAAEQAAAByAAAAvoAAAT/AAAIWoAADc+AABZrAAAjelAANl+AAFAv4ABxGG4Al6MwAMAl/oDkxz5A/nj5AQbueeD69eW43B1B/LCYhyaBLh8EVhiSy7R4SXVdicNYT6OYHj"),
  padded 72 2048 1 13140457 (h6% "BAAAAAgAAAAOAAAAFoAAACWAAAA+YAAAaBAAAKyAAAEaVAABxPoAAsOjAAQtbIAGEd5ACG3KYAsfJWAN3Tn4EDx/wBHDXuYSDgTeEPUwA46k7X8Lk94GSFsGHSWA3JkLUmYj0dtyoQz6uCMt"),
  padded 72 2048 1 11808479 (h6% "BAAAAAoAAAASAAAAHgAAADGAAABR4AAAh4AAAN6oAAFomAACO6QAA3FJAAUhEAAHV3EACglnoA0IH4AP+yGIEmh6EBPPBlwTzoy5Ek7Kv4+RZvUMIUYdyKNrcqWfub9TXOzULd4kqcL7LkKh"),
  padded 72 2048 1 10611649 (h6% "CAAAAA4AAAAYAAAAJ4AAAEEAAABq4AAAr7AAAR4IAAHKSAACzcwABEQZAAZEUgAI1mwAC+WOoA80GwASWImwFMqW3BYDW/AVqTD0E7Xhp5CCpAmMrulE6Oqe5cW9iEbrZuh00eCnYEb7mlIc"),
  padded 72 2048 1 9517733 (h6% "CAAAAAwAAAAUAAAAIAAAADQAAABVQAAAi8AAAOPQAAFvYAACRhwAA4SMAAVH4AAHpb0ACp+zwA4UrGARtdugFQc18BdyaGAYbPmIF6dWLhUw4+4RfK18zT8S/EkxypEl2ss2C3CIqynjCB0K+/7cdg"),
  padded 72 2048 1 8536696 (h6% "CAAAABAAAAAaAAAAKgAAAESAAABvwAAAteAAASYQAAHVkAAC38wABGRIAAaBSAAJSZaADLZEgBCXgSAUizewGAH1mBpYVhQbAx0EGcCJ5Ra44roSeqsEDc7oH8l3iVsl9vYZG3mi6WHlPaSy/FqhWg"),
  padded 72 2048 1 7642021 (h6% "CAAAABQAAAAiAAAAOAAAAFqAAACSgAAA7MAAAXuAAAJX8AADoVwABXo6AAgA9gALQ7OADzBkwBOFhuAXy0hQG13qOB2OSfgd08/0G/7x5hhUnrsTgLr0TmCwfam8+3nmEoQEM4JilunnU7vK/K/Lbg"),
  padded 72 2048 1 6841204 (h6% "EAAAABwAAAAuAAAASgAAAHcAAAC/QAABMuAAAeeQAAL66AAEkCwABsxqAAnM+gANmTeAEhEkwBbeqsAbckOAHxPIMCEKhtgg1IjkHljqvBn8jV6UidOTzvGUGuoAzDF2LPSC+4qiasHpQqXS/P1a/Q"),
  padded 72 2048 1 6112507 (h6% "EAAAABgAAAAoAAAAPgAAAGIAAACcgAAA+gAAAY3AAAJyQAADyYgABbscAAht3gAL/HwAEGTVABV1g4AawHbAH5xCACM8a2Ak4XLoJBTGACDZU9Ebt7e2lZoiXc+D08KqRBCrxka6nguSib8R6xS3dv1FJs4"),
  padded 72 2048 1 5461505 (h6% "EAAAACAAAAA0AAAAUgAAAIEAAADMgAABRQAAAgFgAAMgsAAEykgABym0AApmsgAOly4AE6x/gBlgT0AfKXrgJEM+MCfN5MApBs/EJ4gK0iN1UXwdfgFLlqx3s9AUoUqqhYaM5l9hyIOZ+Cf57MOBkP2GZHI"),
  padded 72 2048 1 4870440 (h6% "EAAAACgAAABEAAAAbAAAAKkAAAEMAAABpwAAApaAAAP/MAAGDeAACPG0AAzR2gARvNkAF5OvgB32zQAkPm9AKYkA0CzlIngtkZ1cKz9JviY4cmYfVrGBl8UJuhCmM11Kxjb5NndU/SuhESgV7lgLrv3Coeo"),
  padded 72 2048 1 4343406 (h6% "IAAAADgAAABYAAAAjgAAAN4AAAFeAAACJEAAA1MAAAUVgAAHnagACx2UAA+6CgAVdv0AHCD3gCM7A4Ap+87AL2SLkDJ0+ZAycr28LyvtGikWoZQhOSdLmN6PTtE1y+qLBPOHlo4rUlOnuMVR780Gev35QFk"),
  padded 72 2048 1 3865948 (h6% "IAAAADAAAABIAAAAeAAAALoAAAEkAAAByIAAAsZAAARFAAAGdpAACZJ4AA3MqAATRPIAGfCpACGC3QApXEJAMI60IDX+CYA4nrsIN8Pf8DNgVZgsHBADIyzdlxn9QM7RxZSbq0K4jHakR8djrg7kOfEqTXb+K47f"),
  padded 72 2048 1 3441028 (h6% "IAAAAEAAAABoAAAAnAAAAPYAAAF+AAACUgAAA5SAAAV1gAAILaAAC/mAABENMAAXgGAAHzU/ACfALQAwWwfAN/CYYD1IpOA/UVnYPXKpeDfLtaAvO3TsJSi/R5sbyHYSUuVBS35ss1a5TKujs/uQJfJrh77+WRH3"),
  padded 72 2048 1 3056921 (h6% "IAAAAFAAAACIAAAA0AAAAUQAAAH0AAADBIAABJ6AAAb6AAAKV1AADvdAABULyAAcoFoAJX5UAC8VKQA4cqcAQFg+oEVzmfBGstCQQ5uEtDyB0NYygZRjJzRvgZw+Wo9S39fnS7j+5QbNlShjuZtLifOXhBL+guKz"),
  padded 72 2048 1 2715733 (h6% "QAAAAHAAAACwAAABFAAAAagAAAKNAAAD6IAABe8AAAjgQAANBAAAEp4oABnbdAAitkAALNkJADeIKYBBoQmASbr2YE5tOlBOrX+YSiiCXEFvjDA13/5HKUZ4cR1fobiTad9iq/FrlSbgzjxDvtm8TfSqus7+qKH9"),
  padded 72 2048 1 2407987 (h6% "QAAAAGAAAACgAAAA8AAAAWwAAAIsAAADVAAABRAAAAeegAALSQAAEF4gABci8AAfuswAKgjwADWRZwBBZkKATC+xAFRae0BYbHrQV2xFEFE4yqRGqf2eOWP4kytmmdMeg8gdk/MDzwwok9I280twI8PQQCn1qws6/ss6ng"),
  padded 72 2048 1 2135149 (h6% "QAAAAIAAAADQAAABOAAAAdwAAALYAAAEUwAABoeAAAm9wAAOSKAAFH1QABye8AAmwrQAMq26AD+15ABMtE4AWBiMQGAmi8BjWbNQYNQ5CFiyibhMG7IEPP3/JS2LEsMfpYWMVHjXbyxdiiJHBMPP08htr/H2lZ3k/upkLw"),
  padded 72 2048 1 1889588 (h6% "gAAAAKAAAAEQAAABoAAAAnQAAAO4AAAFnwAACGwAAAxygAASEMAAGZ/QACNdaAAvSfwAPQPmAEuppQBZ07EAZbWgAG1tLwBvdCpwaxVIGGC3nehR2vwCQLvHFy+7s9ogyPRX1P1OaWyRIXZHFYOHk8zIgmn3b33U/wbiBg"),
  padded 72 2048 1 1672297 (h6% "gAAAAOAAAAFgAAACIAAAAzgAAATaAAAHRwAACtCAAA/WAAAWvuAAH+bAACuAgAA5cGgASSTMAFl7nABoxkIAdPsTwHwW6CB8nQGQdg6MUGkqC4xX0BHkRIzSSDHuiIOh6OW+FX4eC6zCglBXJUr8M9DSYKn4Nmau/yB9rQ"),
  padded 72 2048 1 1477150 (h6% "gAAAAMAAAAFAAAAB4AAAAtAAAAQ4AAAGVAAACWwAAA3iAAAUIoAAHJ0gACesoAA1clgARazIAFeO9gBpq3gAegWdAIZV4cCMf1aAixxX8IH1GshyLlUAXhJo7kh/MO40K2aPIwle4VX9JNHs8nFpZzRfTPvUnxe9+O6oWv832P4"),
  padded 72 2048 1 1304799 (h6% "gAAAAQAAAAGgAAACcAAAA7AAAAWEAAAIOAAADCYAABG/AAAZfIAAI9XgADEe8ABBX/AAVCbIAGhfaAB8RzwAjY54AJmyKsCehdSAmsrF0I6hYIh7oiNwZIfvSEyBiww2aD4opCVV2FZ4Pd7NICzSx0KJd+vYIsRp+ZZ4NP9My48"),
  padded 72 2048 1 1150345 (h6% "AQAAAAGAAAACIAAAA0AAAATYAAAHOAAACq4AAA+pAAAWrAAAIDyAACzWAAA8v1AAT90AAGV+9AB8PBwAkfFaAKP25QCvkmNAspTWgKv5seCcTaLwhayBYGtJHtpQojcdOKze9CVAtayW8TCfbUxrGMdQB+hb227GAfoxggL/X9r1"),
  padded 72 2048 1 1014193 (h6% "AQAAAAEAAAACAAAAAuAAAARQAAAGWAAACWgAAA3QAAAUGwAAHNaAACiYgAA32YAASsugAGEjyAB55XAAk0TMAKq0tQC9M7CAx9fnwMiAYkC+d8wAqssAwJAmnNByObmOVM8oyDrvNq+mVqOZV2X//s12fyQHXKtvg955V0X6vl78/3Dppw"),
  padded 72 2048 1 892440 (h6% "AQAAAAGAAAACgAAAA+AAAAWgAAAIWAAADEAAABHgAAAZzQAAJKkAADMTwABFfqAAW/swAHX/MACSMJAArlB4AMddgwDZ++qA4x0uwODC4sDSoBSwuljkSJs54wx5cxysWRbnfj03A9mnauwi19hbRq2fEYJnaKwlS+FRo+n7QCus/4Blcg"),
  padded 72 2048 1 785318 (h6% "AQAAAAIAAAADgAAABQAAAAdwAAAK4AAAD+gAABcKAAAg9wAALmcAAD/8AABWGGAAcKAgAI646ACumPAAzX+yAOfwXgD6ONuBATWQgPsipeDoNfGQysCRyKa6/UCA1wb4XWbcZT96SkuoeOyjWEZuTe3FiP23c+HnS+Pvtm37tdJw/445Jw"),
  padded 72 2048 1 689730 (h6% "AgAAAAMAAAAEgAAABqAAAAnAAAAOOAAAFKQAAB2uAAAqGgAAOrAAAFATQABqikAAibpwAKxkWADQORAA8eWiAQ1q/gEex1IBItX9wRgrCmD/ni9w3EZ6ALLVjWyIf5VUYc2qgkHArPEphE8x2LHPdS3qgHJnfn7fc+Zgvon8IfN8/5q+qg"),
  padded 72 2048 1 605788 (h6% "AgAAAAMAAAAEAAAABgAAAAjAAAAMwAAAEogAABq0AAAmFAAANYoAAEnoAABjx0AAg0VgAKe1cADPXFAA91EkARugjgE3x1sBR4CXgUfACUE3khfBGI+RoO6rlwC/WcaUkEy5EmY4XYhEAF1QqoiwyhkY093ODXFkF4hhNEvonk/l/IO6hv+l5x4"),
  padded 72 2048 1 531042 (h6% "AgAAAAQAAAAFgAAACAAAAAuAAAAQwAAAGCAAACKIAAAw2AAARAsAAFz9AAB8MkAAoYwgAMvyAAD5EgABJVEEAUwMcgFoPRABdWwRAXDFcsFZ9O9BM3jBIQI5LmjMdUnkmFko/Gq1nudGQNkBK4mVtZl8+ISOLulmB5G1ipvqs9MF/N1cUv+v+84"),
  padded 72 2048 1 465528 (h6% "AgAAAAUAAAAHAAAACoAAAA8gAAAV4AAAH1AAACx4AAA+YgAAVhsAAHR/AACZ7cAAxfYgAPb5MAEp8mgBWn4UAYNAjgGetbcBqE2VAZ2RywF+9qehUAKecRano8DZ8/xkoINKIm8yS+RIeJU+LILggtncu3+OTnNp55pflVPsnCXV/S44uP+48pY"),
  padded 72 2048 1 407316 (h6% "BAAAAAYAAAAJgAAADcAAABPgAAAckAAAKKAAADlAAABPogAAbOEAAJHNgAC+j8AA8kagASqroAFj5jgBmLGMAcLvzAHcq64B4Vv1Ac8Vv8GnRr0BbqWakSxEzjDoBUKMqOZGanO8/7hKruFJLXfs21o5gDUubJA496KG3ivuYRs5/XgoIv/BBv0"),
  padded 72 2048 1 356390 (h6% "BAAAAAYAAAAJAAAADIAAABJAAAAaIAAAJSAAADSAAABJbAAAZTwAAIkYAAC1tQAA6unAASdE4AFntIABp2wwAeAxmAILI6oCIfDcAiA/JAIE4jcB0nKkAY77l/FCwFeA9nD1kLFfQZB4QpjbTNqKCa5k5zjakey6zojazqeqE/HT7/6j9f26s4T/yDJa"),
  padded 72 2048 1 311234 (h6% "BAAAAAgAAAAMAAAAEQAAABgAAAAiIAAAMFAAAEPQAABeHAAAgJoAAKx3AADiNYABITxAAWdgwAGwmiAB9wNwAjNX0AJd9XwCcEuaAmZiDIJACKJCATyOwbGGlyFabFTBBWf8FLoJsUZ80ZB1TwKoP69NAF0a50rvzqPHvVexKaj78X0rkf33ZFT/zqTQ"),
  padded 72 2048 1 271805 (h6% "CAAAAAoAAAAPAAAAFgAAAB+AAAAsgAAAPqAAAFdIAAB4IAAAorAAANgMAAEYbYABYqJAAbObIAIGLUACUzm4ApJkIAK7V8wCx2z7ArNJTQJ/+j+CMxmuAdXQlZFy78CJFK5+7MLBysqBVvUlUR5x/LAssXHbOGdqbr0AmGe3tMM78tmFSf4t45j/1Fo9"),
  padded 72 2048 1 236918 (h6% "CAAAAAgAAAAOAAAAFQAAAB2AAAApQAAAOiAAAFEwAABwUAAAmUQAAM2iAAEOYAABWz6AAbJEAAIPR+ACa8iAAr9I4AMASlgDJdrwAylwrAMImEuCxeq8QmjfAsH8ZMbhjKCL0SR2ohjLoyhkheELKFM0wjYxBv6VW4Zy0K7U7l2HvdPQg/Qa4A3+X3eW/9l5aA"),
  padded 72 2048 1 206513 (h6% "CAAAAAwAAAASAAAAGwAAACaAAAA2AAAAS6AAAGjgAACP8AAAwrwAAQLaAAFQ9QABrDCAAhGXgAJ7qwAC4mMgAzvHqAN9ObADnU56A5Xb5QNlp/QDESZ7wqHnA4IkvJ4xpx09yTSBUNDUiWkYil0+RlU9Rtkx2K7h29BeSu7rR8NHw3cp8/U+x93+i+IQ/93/9Q"),
  padded 72 2048 1 179666 (h6% "CAAAABAAAAAaAAAAJAAAADKAAABGwAAAYkAAAIdgAAC4WAAA90AAAUWKAAGjeQACD10AAoT8wAL9QaADbmRAA8zUoAQM3MgEJMs0BA8o4gPMWBUDYwR2wt8ZU4JPbARhwr806UUBpSTdkCVGjtmMLlc+lraypJieHBdByk8AauC3yLl8I/ZLVkX+tDBe/+INAg"),
  padded 72 2048 1 156312 (h6% "EAAAABgAAAAiAAAALwAAAEKAAABcQAAAf0AAAK4gAADrMAABOKQAAZe4AAIIDAAChteAAw5ZAAOVm0AEEOcwBHMFIASvQ2QEu+5oBJSkAQQ7zLqDuqbzwx+zfqJ724qB3xzzCVW11FzmksEAk0Pnslkw40qzZ9CvHFowwu8UGh/3zY4uc/c+rIn+2Dce/+Wfbg"),
  padded 72 2048 1 135735 (h6% "EAAAABgAAAAgAAAALAAAAD8AAABXAAAAeEAAAKTgAADf0AABK9gAAYr8AAH+IAACg/wAAxhggAOzqYAESrNABM+hwAUzjAAFaO4EBWZrTgUpLuEEtiV0BBmIzcNkr1kiqqcxofySzDlm0aYE76ytZpep961bGnnctCT+05yaKycPJqlnV9IMa8v4HfJt/vjTsv/o0BY"),
  padded 72 2048 1 117869 (h6% "EAAAACAAAAAoAAAAPAAAAFIAAABxgAAAnEAAANTAAAEeoAABfMAAAfEEAAJ7pAADGjMAA8a7AAR3VoAFHmnABavLkAYO7PAGObkwBiOaAgXLzh4FOkedhH6dC8OtK7YC2yaoghqv3Jl4ETJk+LlvTpv6W9Bc9BgZNNmEURzWZDEvN+Vxt9YqLPP458B9/xXo1P/rnq4"),
  padded 72 2048 1 102159 (h6% "EAAAACgAAAA4AAAATgAAAGwAAACUgAAAysAAARJgAAFu4AAB4yAAAnDIAAMXLAAD0kIABJnigAVhegAGGJ7ABqy2YAcLpCgHJxw0BvfaKAZ/0t8FypUkhOuCgoP6M+XjDf1Q4jnS7nGJqKXVAdQs0qBCVVBew71PNYfaKp0PxLUPSBivR9n7eAP5oGz5/zArsP/uHvw"),
  padded 72 2048 1 88546 (h6% "IAAAADgAAABMAAAAaAAAAI4AAADBgAABBoAAAWCgAAHTsAACYogAAw48AAPUxAAEsB0ABZVwgAZ1EkAHO4KgB9OmsAgqC+AIMKakB+IoDgdD6UcGZaqFBV74KwRKxrFjQnJVElmEhzGbUqGVCtjlKqRxUbFggrjuNi2rhB1FnQVvVxjal914aMP6Ru6h/0eJbv/wUTs"),
  padded 72 2048 1 76600 (h6% "IAAAADAAAABIAAAAZAAAAIgAAAC6AAAA/AAAAVPAAAHE4AACU9AAAwLoAAPSWAAEvl4ABb5lAAbEV4AHvPHACJFUYAkp4nAJciPwCVzo8AjnoT4IG9k3Bw4t04XawGWEn//xY3kvqJJ6JWMBrUNvDRPiUZKolB9CYja42LbNQuUdeL/b72Unqkfgsjgb+t7nEf9clar/8kUX"),
  padded 72 2048 1 66267 (h6% "IAAAAEAAAABgAAAAhAAAALIAAADyAAABRwAAAbXAAAJDgAAC9AAAA8mIAATCsAAF2ZIABwJgAAgrMoAJPLyAChyLAAqwobAK4/xQCqsFVAoGy8IJBeQcB8JoZ4ZdYdgE+L2oQ7FssYKbOGoRvzTmzRzNQL6smxTeY9mg4rdkkeTdqJfi73IingfjosQj+2eWlf9vRRj/8/sb"),
  padded 72 2048 1 57219 (h6% "QAAAAGAAAACAAAAArAAAAOoAAAE8AAABqIAAAjRAAALlAAADvpAABMIYAAXsaAAHNIoACIrVAAnY1QALAroAC+pTgAxzgVAMiVawDCLIQAtFk5QKBk6DCIVFWYbowX1FVisJY+vZFCK9H8Ox0VspZSWz33awkoJUZXDK/7f1tTtd1eLaz35DbefmWMpj++QD6f+AD3L/9X+m"),
  padded 72 2048 1 49407 (h6% "QAAAAGAAAABwAAAAqAAAAOQAAAEyAAABnAAAAiUAAALUgAADr+AABLqgAAX0WAAHV1AACNbiAApeqgAL0wYADRM5QA39VWAOc4bgDmHNWA3CvwAMoeo0CxrbwglUsN4HeyohBbcFPaQnnZOS31nYaeNv+G0udBpktGu9gWb2r1E4fuDMXgAjA2+Jbj2X6M+X2/xTp/n/ju7A//bTaQ"),
  padded 72 2048 1 42581 (h6% "QAAAAGAAAACgAAAA4AAAASwAAAGSAAACGAAAAsWAAAOhgAAEsWAABfeAAAdxiAAJFlQACtSKAAySKAAOLZyAD4DbgBBmUAAQvxNQEHklWA+UFHQOIpkODEhRjQoz2vkIFqHphhyFcuRlbpaDAkmzkfWnCEk3J3S2uDKNy2hwUka5AgSNHigCW6+T1X436xO6a/y5BW3/nEO4//gAIA"),
  padded 72 2048 1 36699 (h6% "QAAAAKAAAADQAAABIAAAAYgAAAIMAAACtwAAA5IAAASkQAAF80AAB3/QAAlEqAALNEwADTesAA8uMAAQ762AElCQABMn8+ATVsLAEs5LiBGUkfgPxNt0DYvhFAsgSWiIuTU2xoVInESkZ7vjJWp4Sge6s8U/rT8Yu9lXz2nYvcC5fZH/3k0YBk+dYvEH7SGmk/0TwCX/qAwK//kGjA"),
  padded 72 2048 1 31569 (h6% "gAAAAIAAAADAAAABIAAAAYAAAAIAAAACqgAAA4QAAASYgAAF7gAAB4nAAAlqgAALhvAADcwkABAcAAASTkQAFDN3ABWaW8AWV0wAFkwwoBVvS3gTzuHcEZBlKg7q1AYMHXAECWUJckbylFgE5UE1Y0kfkBIZ3gL5SB44or9rUlhrNJ/4ufNNuN5v+4dPpkJyN+8EAEv9ZerJ/7KVdv/57ks"),
  padded 72 2048 1 27157 (h6% "gAAAAMAAAAEgAAABgAAAAfgAAAKgAAADeAAABIsAAAXkgAAHi8AACYNAAAvGsAAOR8gAEOygABOO4gAV/ZcAGAFwABljsQAZ9tPAGZ9FkBhaH1AWP9LsE4GW2hBhtVkNKGXXihfrI0di5sYlJwtRs2ziJpIrzJORUFtSLMLb+pVsf4/dOmHhzF6QVk4PrmJ15/C4Jyv9r0lB/7vgFv/6uB0"),
  padded 72 2048 1 23317 (h6% "gAAAAQAAAAGAAAAB8AAAApgAAANsAAAEggAABd4AAAeOAAAJmIAAC/5AAA62QAARq5AAFLukABe2ZgAaYQUAHHvmAB3LLAAeIK+AHWVUQBufXGgY862UFaEY7BH2U7YOROB7itQcpUfXkEolaoERs5EVgNI9uIUJWHxvFMY18D9tveWXusrpGt6urrSPtejtt/JHFKP98Y+p/8QqLP/7afM")]
def p512x52 : Grid := ⟨129, 55, 59, 75, 8, 62, 512, 12666, 10000⟩
theorem ok512x52 : p512x52.block v512 512 72 52 27 g512x52 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x79 : List ℕ := [
  padded 72 3072 1 20021 (h6% "AQAAAAGAAAAB4AAAApAAAANoAAAEeAAABdYAAAeMAAAJpYAADCgAAA8P4AASTuAAFceIABlM/AAco84AH4ZjACGsrwAi1oPAItbKACGdMXAfO7ZgG+YIOBfqSugTpIB3D2+BkIuXKoHITvJSRa6pkZO1MiriT19WxWBkUa7Jbc1Ibuu+pbstQQ2eyr4GD7zIMYfzruEr/iyZZf/LdVL//ASA"),
  padded 72 3072 1 17158 (h6% "AQAAAAGAAAABwAAAAoAAAANgAAAEcAAABdQAAAeOAAAJtAAADE+AAA9iwAAS5aAAFsHgABrPkAAe1VgAIorKACWehAAnwB0AKKxJwCg5QOAmYGhwI0KN4B8k5GgaZtEcFXKOWxCsPWwMY3FZCMpmRGX0QaTD2ZrHImDyB3loKezizI2VlnANHhM7ily8HuT6xu/DIOon9PcU+/5hyzX/0fMm//yMYw"),
  padded 72 3072 1 14705 (h6% "AQAAAAIAAAACgAAAA2AAAARwAAAF0AAAB5AAAAnAAAAMbwAAD6aAABNmAAAXngAAHC2wACDgoAAlbtQAKYE0ACy6EwAuwToAL1ITQC5I72ArrEAgJ67tOCKqXAwdEOJ0F1uDNBH3O3WNNj74yUgztUY6SY3j/ciaanIwiGFvsfpWz4r+2HEen/+74UeaHv0r24/I6J5H9h5X0/6REUn/16Yc//0CPg"),
  padded 72 3072 1 12579 (h6% "AgAAAAKAAAADQAAABIAAAAXQAAAHmAAACdAAAAySAAAP6wAAE+GAABhvgAAde8AAItlQAChDqAAtYcwAMcxoADUY/gA26KKANvftQDUs26Axnv9gLJc+ACaGQGgf8yMaGWYzCBNUqt0OEgdNScm7O0aBfvlEIh0ryoNKg813EmrO0m9uCHIj9AM8M08THxO5Re/OO0YH9yr0I/67jhX/3LWU//1pog"),
  padded 72 3072 1 10760 (h6% "AgAAAAIAAAADgAAABIAAAAXgAAAHoAAACeAAAAy0AAAQKAAAFE4AABkpAAAeqUAAJKqAACru4AAxH5AANtAUADuHggA+ztUAQEI2AD+isQA85CjAODPJIDH0b+gqsOWgIwZ6MBuMyIAUwDZEDvPcIApNLhMmyN3TVEYTx8KUAtrxfjIJkNUxrtxzGivjvH+ncR8odXJv0xD69/gb/xP+4TmB/+EkaP/9wyA"),
  padded 72 3072 1 9187 (h6% "AgAAAAMAAAAEgAAABgAAAAfAAAAKAAAADOAAABBsAAAUwAAAGeIAAB/QAAAmb0AALYuAADTTcAA72cgAQhv4AEcOeABKLlQASxVxAEmNkMBFnb6AP44g4DfgLSAvO/20JlaMDh3WlEEWPkMUD95FdUrT8innESOs9GoMaCKkh7UNhSW2ltfahex0BKYVPMd6tV87uy5P14GRx/j2sxv/Av7p/+URuP/+EXc"),
  padded 72 3072 1 7844 (h6% "AgAAAAQAAAAGAAAAB8AAAAogAAANEAAAELAAABUoAAAajAAAIN8AACgSgAAv/sAAOFvgAEDAcABIpagAT3B4AFSCNgBXTb8AV25hAFS7z0BPVi9gR6ZS0D5Qy8A0HcqAKdrKniA82UgXyf8nEM4dPstcJniHWUq3lI2FnbK0n00hi9ZdvtphyzF04OBSPQog+d9NZpHv24cyp/m6d4v/IN4J/+iAcP/+VSI"),
  padded 72 3072 1 6685 (h6% "BAAAAAYAAAAIAAAACkAAAA1AAAARAAAAFaAAABtAAAAh9AAAKbYAADJtAAA73gAARaegAE9EEABYDogAX1GEAGRbPgBmlu8AZaZGgGF1jUBaRUNAUKWZwEVjZlA5aemsLZ/XECLHXm0ZaADYEcX8PYvnNGlnog989LDdahrEdh21klfCrNzPovt1serJvUijM99dxnlP3zYRJ/prn1v/O5S9/+uJDv/+kD0"),
  padded 72 3072 1 5697 (h6% "BAAAAAYAAAAIAAAACoAAAA2AAAARYAAAFiAAABvwAAAi/AAAK0IAADS6AAA/NwAASmSAAFXDQABgq3AAalcgAHH0sAB2wIYAeCJIAHXIVwBvu03AZmPu4FqAmvBNCy7QPxQ9FDGbi/4lbnZhGxL7/JLCih7Mcy08p+ptE0TTlsTy09YPnZiU9hrfHORkdnWlFb2CeIvfbL8B7+KJ9Hf7Cc5T/1Mnsf/uLmr//sMx"),
  padded 72 3072 1 4846 (h6% "BAAAAAgAAAALAAAADgAAABHAAAAWoAAAHMAAACQYAAAs4AAANxQAAEKYAABPKoAAXFWAAGl2AAB1vBAAgDyoAIgJGACMTjgAjHWuAIhCxwB/5AGAc/PWgGVmuWBVaNXwRTJSIDXbgGQoOlYvHM+yFJPGbOxNAXwGiDMeGwT2DVTK4unMWZ6glujhURT9dy7Ufz24i1bfepRNL+WT5mf7mJN7/2gvXf/wg67//u+Z"),
  padded 72 3072 1 4123 (h6% "CAAAAAoAAAAOAAAAEgAAABdAAAAdgAAAJUAAAC54AAA5XAAARd4AAFPMAABixAAAcixAAIEy4ACO3AAAmhQoAKHQCAClMR4Ao6qPAJ0ec4CR6+oAgukLoHFIBzBea9ZYS7VeoDpT2mwrIlwmHphijhTOIOwNkCkvyHshIQUXyXk68X8n/aRn1RbjZfs/d9uwTz3qbV+fhzEK7+hQ8Hf8F74T/3qzTf/yi3r//xXO"),
  padded 72 3072 1 3500 (h6% "CAAAAAwAAAAOAAAAEwAAABgAAAAegAAAJoAAADAwAAA7yAAASUAAAFiMAABpVQAAexUAAI0AQACeEeAArRpwALjbqADALzQAwjFAAL5oZQC04fUApjq0AJOQAmB+WnJgaDiRQFK03LA/ExxYLi8iKCBx896V3FXyziCfrmjDLgZFOSQjav++3BWp/CVY5WKA43h+tq0+GOzMH5LPyQ/qz18H/Io4O/+LLVn/9FTC//83CA"),
  padded 72 3072 1 2972 (h6% "CAAAAAwAAAASAAAAGQAAAB+AAAAnwAAAMgAAAD4wAABMoAAAXTgAAG/OAACD6gAAmM+AAK18QADArcAA0PwgANz9gADjdGQA44BgANzH4wDPkcMAvMZ4wKXWaYCMiHRgcroyAFofDnREC6E8MVcTKSJWOYeW7WTcjrDkJwkKST91Wav2Aw16zyWvTMi450FKCnkWbIg+Q7H8H51giQ/tDTIX/O/vg/+Zpn3/9eHg//9Tjw"),
  padded 72 3072 1 2519 (h6% "EAAAABQAAAAaAAAAIQAAACmAAAA0AAAAQOAAAFBAAABiKAAAdogAAI0KAAClBQAAvX4AANUtgADqiyAA+/FQAQfK2AEMyXQBChvYAP+YNADt0HeA1gmQALoUZ4CcDteAfhjX+GINUKBJTMjmNKMjXiRKOIMYBAPPT0JfuSlRJyTVebbbMxrZsWG0agdG6QiotHmlDPq+a3FTX6cVWq/vFlmX/UtEC/+mf6X/9z5s//9sUg"),
  padded 72 3072 1 2135 (h6% "EAAAABAAAAAYAAAAIgAAACsAAAA2AAAAQ8AAAFPgAABnIAAAfUgAAJYsAACxRAAAzasAAOocAAEE/MABHHaAAS6jYAE5xdgBPIiAATY4kgEm7q4BD5tsgPHxlcDQL4/ArNFioIo6xwBqarGwTscUtDgI0N8mR2OamRxxIU/TGGVJltRT9ZjaaeMnsY1BuUUdeOq0C7J6KWDtPo/mHl+v4n7v8OmOt/2cN7P/scI9//hsdv//gYg"),
  padded 72 3072 1 1806 (h6% "EAAAABgAAAAkAAAALAAAADgAAABGgAAAWAAAAGyAAACEgAAAn8gAAL4UAADekgABAAoAASDfAAE/F0ABWIWgAWsAwAF0qOgBdC9sAWkT3gFTyMwBNbT+gRENbcDojIUgvxP4AJdL3LBzUl/MVIqxXDuRXtIoUte6mjll3xBkc86p3ADg1bdpPQM0JvXtve0nHuxJMoN6pWS8vrGtX1+38olP8pC75/3kt7P/u7sF//l0+P//k+c"),
  padded 72 3072 1 1528 (h6% "EAAAACAAAAAsAAAAOgAAAEoAAABcgAAAcgAAAIvgAACpkAAAyxgAAO+4AAEWagABPZIAAWMiAAGEtcABn8JgAbHdoAG5D8gBtCNkAaLitAGGNNYBYA/xgTM/cQEDBtJg0rKEsKUs4qB8rACgWoZBPD8xapQqZbSmm1cPZZD0flkqH8OUtdUAZUNAFBdRwlVAbO3EQwx7GBwhvtCSDp+/PRNv9Asil/4k0tP/xHMl//pZrv//o50"),
  padded 72 3072 1 1290 (h6% "IAAAACAAAAAwAAAAPAAAAE4AAABhAAAAeIAAAJQAAAC0IAAA2PAAAQHgAAEuCAABW+QAAYloAAG0BgAB2N3AAfUBIAIFyhACCThgAf5IgAHlLioBv2WaAY+SJwFZLNJBIBBAQOf4JqC0DWbghpR8LGDKqtxC8no4LIUopJx4JlTRhJibSmLHkqXx7u+bS5tZbcaLXAjvKnBte4NJMb7tHBlfxeYiz/Vg9If+Xhcz/8wnIf/7IYT//7Ew"),
  padded 72 3072 1 1090 (h6% "IAAAADAAAABAAAAAUAAAAGYAAAB/AAAAnIAAAL8AAADnIAABFIAAAUZAAAF7JAABsRwAAeWTAAIVZIACPSvAAlmV4AJnysACZdhQAlML6AIwJpQB/11lAcQfhgGCqXCBP3g2gP63xEDDyDFIkO/oCGdEtoRGyFwRLqoQTx2Y0P7SEtonSqQviYYN2cADVpr1LcqEVZ7weIPxe+Yh878HI0jfy+fpT/aR1Lf+kJsL/9Lfgf/7zfL//7zG"),
  padded 72 3072 1 919 (h6% "IAAAAEAAAABYAAAAbAAAAIYAAACmAAAAywAAAPbAAAEogAABYDAAAZxoAAHbbAACGpQAAlaTAAKLoQACtcVAAtFMIALbPEAC0c+wArTMgAKFrZACR4ubAf7FJoGwcmUBYb4mARdDwTDUkGTYm9zIfG4F76BKvMzDMNmkvJ67xGISoJ0NquShDkYpDCDbYTMexc5M/ELxsytGfEIyuz8fHKlf0WC3z/ekgDf+vZ4b/9jLwf/8ZET//8bE"),
  padded 72 3072 1 775 (h6% "QAAAAFAAAABwAAAAjAAAALAAAADYAAABBwAAAT2AAAF7IAABvvAAAgdwAAJSAAACm0oAAt80AAMZNgADRMNAA13OgANhV8ADTewIAyP5+ALl6CYCl+AvAj9S6IHiSXFBhqMXoTFk1VDmOlIQpzuMeHT5VCROwuKUMwyQ9R/dKcrTLAh+CyNMHnZDMvf7a0X4CdHbx4zy17/NfJbcEz806luf1ky6z/iY3Yf+5To7/93zkf/85bL//89G"),
  padded 72 3072 1 652 (h6% "QAAAAGAAAABwAAAAmAAAALwAAADmAAABGQAAAVSAAAGYQAAB5CAAAjawAAKNiAAC5VAAAzm8AAOF0gADxDaAA+/EAAQEJeAD/nmwA93S8AOjhNADUx4aAvIOegKHAJsCGQTxAa60eWFNdJjw+PyIELMsMfB8MP30UuSEMDVIEnqg/6+FE7Zuootg0DRGXJWii3TxfkXVPGrW8+pxUHzleRS/SPCf39rFU4/5dHAH/whvE//ifAH//VZG///WmQ"),
  padded 72 3072 1 549 (h6% "QAAAAIAAAACgAAAAyAAAAPQAAAEsAAABbQAAAbcAAAILQAACaEAAAswAAAMzUAADmdAAA/ogAAROPAAEj+uABLl2gATGXyAEtBDgBIJkkAQz1tADzWAYA1XsIwLVhA4CVFCDgdmipuFrMH2RDKSCKL+LfaCDljueVxQrljeEtZOiH4uq1D4KPyuca6+2dOkO034bixXYZtQs9OkWwn0tjcq/WxnTH97IKU/6N0sn/ydXY//ma9X//bcA///c0g"),
  padded 72 3072 1 461 (h6% "gAAAAKAAAADQAAABCAAAAUAAAAGIAAAB2QAAAjYAAAKeQAADD8AAA4fQAAQCCAAEeOAABOW6AAVBWgAFhKYABaljQAWrFIAFh7VgBUA0CATYiuAEV2osA8V3tgMsQvgClRzbwggJLmGK+SRhIWwHGMx6wGSLO54mW1vdAznHtfqjP2LsFMQkUMvWt3R2jHCMY4bf5vHbZaUW9ddqCX1wSIi/a7tbn+JqXu/65evH/0K+k//p3+H//gry///iKw"),
  padded 72 3072 1 387 (h6% "gAAAAMAAAADgAAABEAAAAVgAAAGkAAAB/gAAAmQAAALXgAADV4AAA+FAAARwwAAFAEgABYjUAAYCUgAGZEYABqarAAbC6EAGtL4ABnsI0AYYKmgFkfikBPEs3ARAYuUDitIxAtr7JkI5hXCBrH+88TcZfNjZ0yXQkwjqaF+tlgs8CZS0JFuBjVVHDpoMDwECtqLo8/OPJ+fp3jIbwvazrjV9rUqeP3rGC1/lqq/v+4CBV/9avpv/7N3x//5S7P//5rM"),
  padded 72 3072 1 325 (h6% "gAAAAQAAAAEgAAABcAAAAcgAAAIoAAAClgAAAxYAAAOmAAAEQwAABOmAAAWUMAAGO7AABtcwAAddAgAHw1AACAE+AAgQAcAH6+tgB5Uj0AcP9JgGZH/gBZ3m4gTI/l0D8sgdgyb3KcJuwQrh0CurMU3porjntyfMmxEQxGQTbDM+T4W9JXZ/4dXIB77MRdo9lriRcWOXDSil4NXTjveBL5p95Znuv4iCPh/omp9P/AquR/9v+Hv/73xV//6RQP//6pY"),
  padded 72 3072 1 273 (h6% "AQAAAAFAAAABgAAAAeAAAAJQAAACzAAAA1oAAAP6AAAEqwAABWqAAAYygAAG/AAAB72wAAhswAAI/aYACWU0AAmZ1AAJlNYACVOD4AjX0ZAIKHU4B1BVUAZdWcIFXsx4BGOQ8AN4gx9Cp0QpwfWhClFlm6wQ9fx/hKM6fEhofwO3QJISdaaMyP5WRXtMjHqgLobNLonTnnw41eNLNML4Po1EfhjvnD+U5cAf6zmsr/yEsbf/goRj//G/+f/+xpT//+3g"),
  padded 72 3072 1 229 (h6% "AQAAAAEAAAABgAAAAgAAAAKAAAADCAAAA6QAAARYAAAFHgAABfiAAAbggAAHz4AACLvwAAmaEAAKXMQACvaEAAtazAALf4MAC156QAr2geAKS/kwCWijOAhauSgHM1UaBgR2XQTe9fKD0MY/guPGNIIdTaLhfm8I+QTGo9yrmGTabPp3cULWYWsnoOZGFsCcgGyt3WB24Ps5u6WMkPnlmuGu+O6uZ35ILUQ/oC2MX+2WRm/88Xl3/5LhM//zugX//vSm///wsA"),
  padded 72 3072 1 192 (h6% "AQAAAAGAAAACQAAAAsAAAANQAAAD+AAABLwAAAWaAAAGkQAAB5uAAAizgAAJzyAACuIwAAveKAAMs1QADVImAA2s1QANuSUADXHwAAzYN0AL834QCtFEIAmDpywIH1k+BrlB7gVkMmAELw8/gyO4F0JGx92xmBvD8RPoGAy0EBSycXc3i0UVF4Sor2lXlzfy1+ze/n9288NZU6wtspnnwEe++ZB/XX5zHyS/qlMyX++wci/9UUtH/6Ekq//1bp3//xv+///zEQ"),
  padded 72 3072 1 160 (h6% "AgAAAAKAAAADAAAAA6AAAARQAAAFMAAABiQAAAc8AAAIawAACbAAAAr/wAAMTkAADYuwAA6mWAAPi5gAECnCABByGAAQWrKAD+ArgA8GkIAN2WwQDGrMgArRXCgJJdRaB4A2YAX1RAEElKDEA2feieJyg3RhsuOvOSOFIsC8tPOudf9YrkdTSHapuspAV6ylOY0OhnknBb2z+7J1A+Xpwx54+iaKt36ahos/s4nPn/GUBO/9poCH/62yQ//26uX//z3o///1GA"),
  padded 72 3072 1 134 (h6% "AgAAAAIAAAADAAAAA8AAAATAAAAFsAAABsAAAAf0AAAJTAAACsEAAAxKgAAN2wAAD2IgABDMwAASBTgAEvX0ABOLPgATtcEAE2yeABKvEwARhToAD/+iUA41xVAMQ37wCkXv9AhYTmQGkSxOhQChhEOvkXFCoAi/Yc533+kzbWKwxWtrunqEPVNJicbfKr/HyxgdWI7NO/Fsdxa9BlO4VK4F65+1Svqv/Ot+vj7Pv7vNvJ/zQVrP/fFf5/+4nRv/+DI9//9azv//9s4"),
  padded 72 3072 1 112 (h6% "AgAAAAMAAAAEAAAABUAAAAZAAAAHYAAACMAAAApIAAAL8gAADbsAAA+UgAARb0AAEzVgABTPQAAWIyAAFxg0ABeZBgAXlkgAFwkMABX0YMAUZaqgEnOv8BA8VsgN4WTAC4TFWglE88cHOh5wBXRvJEP7oiyCz9Dj0escNwlDxcCszkb9rn8P6ORLvY59q8DGeliLJpdNZ7p4Bybz8mu94Bhp7VzoEvsvDEt+3uymv8NJl1/0whpv/jPJB//CMtP/+U61//9zqv//+EI"),
  padded 72 3072 1 94 (h6% "BAAAAAQAAAAFgAAABsAAAAggAAAJoAAAC2AAAA1AAAAPTgAAEXgAABOvAAAV3MAAF+bAABmvsAAbGZAAHAhEABxlIgAcIbEAGzovgBm22UAXq8kgFTdFIBJ+o7APqj0ADOEOOgpExfYH7tkbhe8EKgRLTi8jAVYUMgh7MrFUW1vM1yt5fIOT1o1N57BirLq3shj00n8tkWy9dzY7mlPDC8lF7vfHbPujGcl+/HcmP8n7uV/2FtPP/m3/t//Kg+P/+kMN//+IzP//+Xw"),
  padded 72 3072 1 79 (h6% "BAAAAAQAAAAGAAAAB4AAAAkAAAAKoAAADJAAAA64AAAREAAAE5YAABY0AAAY1wAAG2IAAB20QAAfqkAAISEwACH6OAAiHggAIYBFACAh4QAeEgZAG21AgBha2UAVCL7QEaaQPA5gmiYLW5SqCLHE9gZx2GWEn3KrIzUWTVIm2mxxZVORxOAsYrKIGe3sUA0LjK2v6mfZW2gvLbl7bWdEwofLx+lAFfB2Y0D8Dg+efxdp37/QB3nf90dbT/6hgJf/0cyL//sW5f//mvD///qH"),
  padded 72 3072 1 66 (h6% "BAAAAAYAAAAIAAAACgAAAAvAAAAN4AAAEFAAABMAAAAV6AAAGPoAABwhAAAfPYAAIi4AACTJgAAm5kAAKFyAACkK5AAo2roAJ8NLACXMKIAjDW5AH638QBvfsgAX2i+4E9TtOBABlp4Mh5LqCYFVBIb7tm1E9zGtI2p91nJF3lQZdnl3uOktOViMk+gnUib+Xa6dhrzZvclPLd+ABYdSZ7g7zG8XBfHWbzj8b3kXfy+03L/VbJdf+FRbb/7Oihf/2BrD//vMdf//qlT///tn"),
  padded 72 3072 1 55 (h6% "CAAAAAgAAAALAAAADQAAAA+AAAASIAAAFTAAABiIAAAcHAAAH9YAACOYAAAnPwAAKpzAAC2AgAAvuRAAMRpIADGBPAAw2UAALx9sACxkXAAoy5cAJIiUgB/ZmJAbASpwFj8otBHKkqoNzPhWCmAmvgeOLwnFU3NAA6IO5cJlzeR5h/K0APJBblSRC4cNVDpGlq+FxE3aHPNj7gPlvNdfVbab0Kz/BfMdPz78yPwuf0XNuz/aSDhf+UQmD/72SPf/3Z0j//xphf//t4T///wl"),
  padded 72 3072 1 47 (h6% "CAAAAAgAAAAMAAAADgAAABEAAAAUQAAAF6AAABtwAAAfkAAAI/AAAChuAAAs5AAAMSKAADTxQAA4FgAAOligADuIgAA7gpgAOjZyADephgAz+FEAL1SLwCoAqKAkSRkQHnxZWBjjALATuRB6Dyl51QtMWPAIJ9nJRbM9nCPbKGVyhkgwEZmI1TT7TH1glXLk5lZAnJ6wZgTSWnfmOW4mU5nHa3DLc9SbYDX0SQ7S/RpF3H9ZqzW/3psIn/oXbk//GPUH/+JfQ//879X//8Ku///8xA"),
  padded 72 3072 1 39 (h6% "CAAAAAwAAAAQAAAAEwAAABaAAAAagAAAHsAAACOAAAAomAAALegAADNMAAA4jwAAPXGAAEGxwABFCqAARzxgAEgTcABHbogARUQ0AEGlsQA8vukANtMcwDA2g8ApRbogIlxGiBvLrDgV1GVkEKG3awxIvG+Iyl7hxheCjYQWUCAip5U72athn2kEYbBGmdOUN1g+mNIxQGb6ms+Qhw5HLODHdt+kE9hIOH31XoXk/WS/U39rr90/4nzx3/rTR0//N3qX/+aFC//9Y8H//8w4///9Sw"),
  padded 72 3072 1 33 (h6% "CAAAABAAAAAUAAAAGQAAAB2AAAAigAAAJ+AAAC3QAAA0CAAAOnQAAEDeAABHAgAATJIAAFE8wABUsqAAVq1AAFb3cABVdKwAUiYKAE0sjABGx4+AP09zwDctB4AuzuhwJp5wGB714egYGUbcEjLWHw1TFBMJdCCTBn8sosRS2IYiyU+Sab1FqAkNZMlwniAwhFouV+eyEoemmyMPZY5mJSyHgYtCM9utfAH2XE+Y/agv239710m/5e8zX/t4YO//Ugpn/+oYA//9xq3//9RI///9uw"),
  padded 72 3072 1 28 (h6% "EAAAABAAAAAYAAAAHAAAACEAAAAmgAAALQAAADPAAAA7AAAAQqAAAEpcAABR9AAAWQ4AAF9OgABkVAAAZ8OAAGlQsABox7AAZhRIAGFG1gBalS4AUlcEgEj+FwA/CwDgNQBTcCtV5zgibk18Go/UwBPh3UcObmHaiibcrAbrNjskkUpOguu/7XnPWqeZFmjYFKJiFB1cFEkNst5rQptzQnkOg5fnZ4uWnUve15K190Z3pP3lyuV/inOiP+kFUB/8CskP/2ldd//tM6P//hvd///bKP///hs"),
  padded 72 3072 1 24 (h6% "EAAAABgAAAAgAAAAJAAAACsAAAAygAAAOoAAAELgAABLwAAAVQgAAF5IAABnLAAAb04AAHY5AAB7e4AAfrBgAH+HoAB90jAAeYkIAHLRdgBp++4AX33WgFPms0BH0fugO9fJsDB+oNAmMGGoHTPU+hWrUOQPmAYKCuC+1cdabwiE0Oykkw59Q7nhaM2hH1IthKaMeA5d6vUMs6HqNVu/YuQun0Q0l5Tu4Hvhwb/t+BwDoP4da+p/l4Ppv+vA19/8iySP/32dd//v37P//mRl///g9P///mo"),
  padded 72 3072 1 20 (h6% "EAAAACAAAAAoAAAAMAAAADkAAABCAAAAS8AAAFZAAABhQAAAbGgAAHdoAACBwAAAivMAAJJ2AACXx0AAmnbAAJo1EACW3MAAkHqUAIdP6gB7zvIAbpE2AGBJCkBRsBngQ3WK0DYuYOAqSky4IA4zPBeUnQkQ0zDsC6OYZAfN2MElEkqEczHQsOHzlZ+NKDOL3Kqodhdftp55tF7tjlwIQRVuuX3N952zevvkdvOZ+OByZv5QFx5/o0w6P+4xoN/8/KxP/49aV//yMRv//qK1///l4v///q0"),
  padded 72 3072 1 18 (h6% "IAAAACAAAAAwAAAAOAAAAEAAAABLAAAAVgAAAGJAAABvAAAAfGAAAInIAACWuAAAoqAAAKzfAAC01AAAueyAALuxgAC519AAtEqQAKsyUACe9MQAkC3iAH+iDwBuK3AAXKTMYEvVLnA8XylILrX8QCMZorYZmZTTEhzbF4xtXkLIRCmuJVShVSNVTqOyBal7vTDyFsyuqfysYXI/ZjUTiH+cTTCeLtIORgel1TaT5vOJDfmTEbL+fbckf63N4z/wWVuf/V/2D/+et2f/9C4r//7Xpf//6gr///7l"),
  padded 72 3072 1 15 (h6% "IAAAADAAAABAAAAASAAAAFQAAABiAAAAcAAAAH8AAACOwAAAnwAAAK7wAAC+DAAAy5gAANbPAADe+AAA43CAAOO/IADfo5AA1yKoAMqKsAC6cD4Ap6KSAJMY0QB92ngAaOZdIFUb5OBDKZVAM4Mp1CZf2T4bwAT/E3hfqY0/8wiIvmmaBZh9swN5QEpCF8mO4TmgMdKymd08YyHqxzXBh+TcjvK5julB3yetcCx76UEWifo24j7+pyb6f7dBCb/yRNGf/beOD/+sJAf/9ebD//8FCf//7ZD///8U"),
  padded 72 3072 1 13 (h6% "IAAAAEAAAABQAAAAYAAAAG4AAAB/AAAAkQAAAKPAAAC3IAAAyoAAAN1gAADu2AAA/gQAAQoDAAER/4ABFUoAARNswAEMO+AA/+EAAO7cKADZ/JAAwk8YAKkFmACPWfZAdnEsoF9CWoBKhT3IOKn5gCnaVPIeAwH6FOJMTo4ZFfZJOzd9xd0VBCOdOKeiKb74GUIkD/S2bM69ZMEOsDZnOAXczPOJTv7rfSe0eEIz61zd/frLal7+zFxaf7+ocb/z9bNf/gP4z/+3vaf/91/b//8rhf//8Ib///87"),
  padded 72 3072 1 12 (h6% "QAAAAEAAAABgAAAAaAAAAHwAAACSAAAApgAAALwAAADTAAAA6oAAAQHAAAEX4AABK9AAATyMAAFJAAABUEEAAVGXAAFMmYABQT1wAS/fUAEZQEAA/nhOAODeEQDB5w8AowTuAIWEd6BqcwZgUo2xGD47szgtk5ESIGizuRZeIvwO+riGSbuf9IYi9OUzwYCwEjuuZ21Kj6WGuitTJWZTi+C3Bkj3HQflOa8TUDF3uwZwu+1POk37Uzqu/u4Oin/HMiK/9XZGH/5HN4//wdon//ile///THH///MI////Ww"),
  padded 72 3072 1 11 (h6% "QAAAAGAAAABwAAAAkAAAAKQAAAC+AAAA2AAAAPMAAAEPAAABK2AAAUbwAAFgoAABdxgAAYkkAAGViQABm0UAAZmigAGQUYABf3ewAWe10AFKH0QBKCSIAQNyegDdytQAuNs0QJYYZEB2otuAWzefoEQua9gxg7aGIutk7RfoBVmP4maoSj4tXCZpTLVD5asfKk1iR8lSymn6vcr4BWfVRMs3nT2OnT9KcM8mSxbHwRE/8+8WKJ37zgUK/ww7Hn/N4bO/9sglH/6BvO//ypGn//m7i///aEn///Ui////dg"),
  padded 72 3072 1 10 (h6% "gAAAAIAAAACgAAAAwAAAANgAAAD4AAABGAAAATmAAAFbwAABfeAAAZ5QAAG7yAAB1LwAAeeoAAHzNQAB9lKAAfBXAAHhHGAByQ3AAakmEAGC4BwBWBdeASrdRAD9SPAA0UfZgKh134CEAd9wZKGcSEqU9tw1tf5WJZGSJxmDl+GQ0h5KSsPv4iawqnd0CgBmgl7+qnFa5dLswVPpZGlJ5di4LajK3XPGkW84GmBHxq7Ay/C45i38Pfca/yd6nX/T3K2/9/OFH/61Gs//0iYX//qrE///gA3///bo////jQ"),
  padded 72 3072 1 9 (h6% "gAAAAIAAAADAAAAA0AAAAPgAAAEcAAABQgAAAWoAAAGTgAABvQAAAeWAAAILUAACLKgAAkfEAAJa3AACZHcAAmN+gAJXagACQFMAAh8CkAH05zABw/qwAY6W9gFXQAUBIGo+AOxE08C8j3ZAkoBlgG686HBRYxVwOiEfvChUtMkbLJF4kcc7rktLYIrG+DmllC4UHapwT8ZlYsrIYMS8lHtqrcQXuLZA3R2k8J5PSKBOF8vXruPyNgW5/KLjfP8/z+1/2ScFv/j535/+4bMP/9iq9//7dzP//5Qd///4ZP///6A"),
  padded 72 3072 1 8 (h6% "gAAAAMAAAADgAAABIAAAAUgAAAF0AAABpAAAAdUAAAIHAAACOQAAAmjAAAKUQAACuXgAAtYkAALoUAAC7mMAAudWAALS1MACsVdAAoQjkAJNO2ACDzOYAcz7HgGJl+gBR+NUAQpOzsDSuG2golQ4wHmrIjBYrR3YPtEHKCs7ll8c5rSGksPGxEvVkeAHQIgWRFIt7mKBeO3BaooyssgMyalsBFXwOTh7o13TXZTvWBSRl9CfbMvzk8Ox/P6hGv9VuUl/3d8sP/nhud//CL5P/95Sl//8Jpv//6Ux///5pv///7A"),
  padded 72 3072 1 8 (h6% "AQAAAAEAAAABQAAAAXAAAAGwAAAB5AAAAiAAAAJcAAACmYAAAtUAAAMMwAADPlAAA2b4AAOEOAADk+QAA5RSAAOEoIADZNGAAzXdgAL5rdACsvo4AmUQ0AITjBABwgHJAXO1WoErV5qA6twmQLNoEmCFWZIwYGQ81EO64souPtt7Hq1Q75PE8QDMYO9FJ4i/mAR142ZykkiWBXIOjPzLO9oIbUpfbTmzPved/rakT2ZfjifVAIa79NEoPf1RGpj/aTz8f+IJI7/6rGWf/yqOz//jLNf//LvD//+zlf//+rL///+8"),
  padded 72 3072 1 8 (h6% "AQAAAAEAAAABgAAAAaAAAAHwAAACMAAAAngAAALAAAADCwAAA1SAAAOawAAD22AABBLwAAQ+UAAEWpwABGWAAARdYAAEQZ4ABBK7QAPSXwADg0QgAykDSALHxuQCY+5GAgGtOwGktJ2BT+7xAQVYykDF96XQkezcyGiePNhI60XGMWWSSSCEQlMUzMnsDO6MeAfRbUjEmXslsqLhM215aCT2zlE1Wm6DH8u6J+PPHieC4+9zstdX2Qvqy/XziqH9m9ta/3rC53/lvXk/+18KH/9IFw//51/H//07o///v9H///uS////xw"),
  padded 72 3072 1 7 (h6% "AQAAAAGAAAACAAAAAkAAAAKQAAAC4AAAAzQAAAOOAAAD6AAABECAAASTAAAE3MAABRnAAAVGYAAFX3gABWKCAAVOEQAFIfiABN9sgASI+oAEImMgA7BOMAM35lgCvmdmAkit4wHa1uMBd/vKwSIQyeDZ5wlAn03JgHFJfCROVcRoNKeLliJmd+SV2F4xDXzLTwgZu4y0vI25grMT2/mAgyFq0UUQRm+rxNs6lXuh3k17hC9//AOX3L2eY/b6TXn93t8Q/4pTRn/pAAY/+/rOn/9hmu//6vgX//2oI///yhX///xO////0A"),
  padded 72 3072 1 7 (h6% "AgAAAAIAAAACgAAAAuAAAANQAAADwAAABCgAAASYAAAFBAAABWyAAAXMgAAGH2AABmDQAAaMkAAGnyAABpYOAAZwPAAGLi0ABdIJgAVfiiAE27VQBEx4qAO4J+wDJPRKAphr/AIXEzkBpCI4gUFtn6Dvd+XAraPyOHp9JXhUB4nUOAwRTSRX4bwW6cKaDgy/oAhiNkPE32B44sMCCRmHbylE1B5113DHVgq6/UL0XnEaTk+LZvLX4CRUk/fp/On+G2/O/5hDH3/r5H2//IPA3/931U//7hKH//4E8///0s3///zs////1w"),
  padded 72 3072 1 7 (h6% "AgAAAAIAAAADAAAAA0AAAAPgAAAEYAAABOAAAAVkAAAF6AAABmsAAAblgAAHU4AAB68AAAfzAAAIGqAACCI0AAgHcgAHyeMAB2r8gAbuLEAGWKTgBbD50AT+lvAESSB8A5fRbALw7CUCWU+HgdQ7Q4FjRt8hBoaeYLzTG6CEJJf0WfKHXDuKJmcmUxcpl/3mB46cxgeoqgqfJQGP4frSf8EVjhodwNbWedlx02Rzu15ynl6SJlvvleWTp+M9QBP4wj+h/lGU3v+km5J/7m5uP/z63d//iv4P//C5J//+U4P//9od///9bv///90"),
  padded 72 3072 1 7 (h6% "AgAAAAMAAAAEAAAABIAAAAUgAAAFsAAABlgAAAb4AAAHmgAACDQAAAjDAAAJPwAACaHgAAnlMAAKA+AACfooAAnGOAAJaH8ACOPPAAg9P4AHe90gBqgcwAXLKaAE7iLoBBlgLANT1XkCoqhxAgkAZQGIEZchH1rIQM0FuPiOWEX8YCRv6D8pR2MoXBgQmRbgR48t8WXI8cLBlSNfxxLhrWddlJL0Itlzv25y0r+TO7oraV6xDNRvn55/Z+YVENv5hu8h/oJgOP+vodB/8K2QP/1jUZ//m6RP//MBl//+lpP//+BN///93P///+I"),
  padded 72 3072 1 7 (h6% "BAAAAAQAAAAFAAAABgAAAAagAAAHcAAACDgAAAj8AAAJvgAACnQAAAsYgAALocAADAkAAAxHAAAMVhAADDLUAAvcMAALU/IACp63gAnDugAIzEzAB8MegAazWlgFp78MBKnK3gPBFj8C8u6wgkI5PYGvmHQhOcgEMN4aFmiZAGtUZo2RjELftGEqbS7+mjGKPY++nY0pOJDGhURxaqLwYi79mslNftvwMYhzw1RlvA/JPp7NoL7vqIc4d+ip5hP6N+P1/q3ghP+5XyR/8qUWP/298Z//qfVP//Tzp//+zzP//+V5///+OP///+Y"),
  padded 72 3072 1 7 (h6% "BAAAAAQAAAAGAAAABwAAAAfAAAAIwAAACbAAAAqgAAALlAAADHoAAA1PAAAOCQAADp4AAA8FAAAPNoAADyzAAA7kxAAOXsgADZ56AAyq34ALjeVAClOlAAkJbyAHvLT4Bnn5AAVL474EOppmA0tm/YKAtX5B2lwygVYbsuDwPVngpDalfG08Fa5GtRM8LIpnGptP/JbQT9tnSX78miVlBuEy/r1MWaDLZBDeUgkjdKe61TxgUhfe6ENdT7DBgNfrBqKj+thbgf7U9+b/wguNf/Rhej/+DTZf/7Zej//2n5f//v9z///p1f///oT////p"),
  padded 72 3072 1 7 (h6% "BAAAAAYAAAAIAAAACQAAAApAAAALYAAADJAAAA24AAAO3AAAD+4AABDkAAARsgAAEk7AABKuwAASygAAEpsQABIgBAARWwIAEFJGAA8P6QANoTBADBWH4Ap9SQAI6GvYB2VOVAX/t2gEwDD9A6vGyILEJ5QCCBh8wXQfr6EDR/Mor9/3aHQesGZKnvEvLq3LX5xvAplQ4ApnqcQ/NqWExuLTDJlIHaaKlWbgk/1odX4zszyrQK/fANHNr7hFwPftKhtz+2hRof73uT7/ya//f/Xli7/+UdGf/8EED//4C3f//ygT///tff///sL////s"),
  padded 72 3072 1 7 (h6% "CAAAAAgAAAAIAAAACwAAAAwAAAANgAAADuAAABBQAAARuAAAExQAABRSAAAVaQAAFkmAABbnAAAXNYAAFyzAABbH2AAWBrAAFO4YABOHxQAR4cSAEA12AA4eOwAMJ+nACj1BoAhujFwGyJUYBVQQQwQVfO+DDXXpQjlZqYGUJu+BF2mK6LwXChh7Q+/ETqUUXTDbbeAdkLPLEXA4jioI3d21o/GQSxoUELmsFFj44rvb6XZJIDQ88YFMXxeiNK+/MVH37x2Zs/vqfFH/Ft4e/9B5jX/3OyM//o2tH//KOQ//+UNX//9Ko///8I3///72////7g"),
  padded 72 3072 1 8 (h6% "CAAAAAgAAAAMAAAADgAAABAAAAARgAAAE2AAABUgAAAW0AAAGGgAABnWAAAbDgAAG/qAAByOwAAcvSAAHH3QABvNWAAarkAAGSkMABdL7wAVKd+AEtkywBBx5UAOC7aAC7xeYAmWDFgHpl0aBfXdjQSIHL0DXDmvgm3KR2G18JtxLHRoSMi9o2SCmQESUrxrxDMNKO2esdaGEf7NNIpMGic1wjOjgycLmjmxW72y5MUavXcHDJ09MqlgnyyaGg/FfuwX8OB6u/xe71H/MntY/9ZwhX/4ZK4//sFbH//SGi//+kv3//9nq///8x3///8i////8A"),
  padded 72 3072 1 8 (h6% "CAAAAAwAAAAQAAAAEwAAABUAAAAXAAAAGSAAABtQAAAdUAAAHzAAACDSAAAiJgAAIxWAACOQgAAjiiAAIvrgACHh4AAgRYQAHjNGABu/IQAZAigAFhijwBMf5qAQNAswDW3pgArhfSAInOdWBqgeQgUFQMIDsXA4AqYCBaHZ1PDhQpp+sNXvVgyKLMUaVuzVAzVHEWWf1H89kozSh2qOdjtF38sWuzOceLW2bXI45rUbxHe6JLy9b4zC30AFVe/LR+wX8nqeS/zH6+X/SyhY/9u4+3/5aee//u5Un//Y5k//+y43//+AS///9UX///9G////8Q"),
  padded 72 3072 1 8 (h6% "EAAAABAAAAAUAAAAFgAAABkAAAAbgAAAHgAAACCgAAAjMAAAJZAAACe8AAApkAAAKvcAACvZgAAsJcAAK86gACrOsAApKOAAJujcACQisgAg8ZkAHXYQABnTW8AWLNqAEqNdoA9S5aAMUPxECavWCAdqQdkFjFKhhAyVTYLhmFKh/4eboVmnvPDjirkQker/aFsqucs3guEioPV4IxMYu8kKzz3PBfxrC0s/qA85uz4lEuiIBRB4YTfWPafXwB9R0FiP0IjY9/PrxWP9JZTt/2D6PP/gWm1/+kzfP/8VER//3rQP//vtx///lPP///cN////ZP////I"),
  padded 72 3072 1 8 (h6% "EAAAABgAAAAYAAAAHgAAACAAAAAkAAAAJwAAACpAAAAtUAAAMCAAADKUAAA0kgAANf8AADa9gAA2u0AANezgADRQIAAx7YAALtfoACsr5AAnDcEAIqbzAB4i6cAZq8+gFWd+8BF1DlgN6zIACteUdgg/IN8GHxmTBG68/MMhL8hiJ2XC4XHQI3DxrCY0meLR1F9+Bss5xKvlIhbQwtOjjnNLDu+GthhPJetLSYXtv9m34OpCzYJ4/j4OvdxHJR9iPYKP1Vd8N/U6kyv9ecfV/3Rr5P/kcZR/+xOeP/82sV//47Kv//yRJ///pmv///iN////fP////M"),
  padded 72 3072 1 9 (h6% "EAAAACAAAAAgAAAAJgAAACsAAAAugAAAMsAAADaAAAA6MAAAPWgAAEAsAABCSgAAQ6QAAEQdAABDokAAQiqgAD+5gAA8XvgAODeUADNqqAAuJ5YAKKJsgCMP7YAdobWgGILOMBPVHEAPr+L0DB9x3gkl51IGvM2WhNdBf0NkStqiURb3cYrZOhEALydkof68zGPavPA8BhwVIzVfuRQrzVMrTOJtVjMxLptWZaH9xDZhiOviOw95kEFTvgyag19xPtlP2bG/Z/ZnDqv9xK/x/4WRoP/oBQh/+7/eP/9Tld//5/Pv//0bJ///tQv///nN////kP////Q"),
  padded 72 3072 1 9 (h6% "IAAAACAAAAAoAAAALAAAADIAAAA4AAAAPQAAAEHAAABGYAAASqAAAE5QAABRVAAAU3wAAFShAABUpYAAU3dAAFES4ABNg6AASOQQAENdYAA9JGYANnYWAC+S8oAoulbAIiXrwBwF7PAWfo74EabHaA2IdioKIcPRB2di1QVHTRdDq5Z3Ynz83KGk+Mw5DzC6XKpOEhpoSNABPktApaRTLeyUsnhYq4mRPnZNSkmLYRYRGchfNFDtattHehkIP745eR1ffw4aj92qPRf3dsfT/gfV2f+Uzpj/6yuJf/xWT7//bJpf/+ua7//9kKf//8Fj///61f///6D////0")]
def p512x79 : Grid := ⟨130, 55, 71, 75, 8, 92, 512, 14241, 10000⟩
theorem ok512x79 : p512x79.block v512 512 72 79 33 g512x79 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x112 : List ℕ := [
  padded 72 2048 1 9 (h6% "IAAAADAAAAA4AAAAPAAAAEIAAABJAAAATwAAAFUAAABagAAAX2AAAGOQAABmxAAAaNAAAGmMAABo2oAAZqyAAGMFwABd/OAAV7rYAFB4nABIe8oAQBFnADeIWAAvK64AJz1/QB/y6+AZcaXQE88niA8RhXoLMZAACB3XawW+FGnD9n5+gqqygbG/7hC5HomReLK6PlRsu/eDQI3F3iVtJoaVNiUI68RfSJZmWv+Ta0LfIcxL1Bju2gNnepfPbD5isoXfi6G6b+E/54f4afSL/kNojf+iNaT/7erKf/zYXz//ggwf/+61r//986f//8uz///7tf///67////0"),
  padded 72 2048 1 10 (h6% "IAAAAEAAAABIAAAAUAAAAFgAAABfAAAAZwAAAG3AAAB0QAAAeeAAAH5wAACBsAAAg24AAIN5AACBtwAAfiEAAHjF4ABxy+AAaW54AF/7AABVy3wAS0AQAEC4FoA2i2+ALQTNYCRdmtAcu9MIFjHgVBDAS/wMWNJPCOJMDYY81xFERbl3YtqdjKHb8FnhLlcr/LtSsuZxPCbQQtGyZSaFShxVt8z7S/3C/yZ+mc4rdQQ0HdAGg2rwM9o3ew4uVT6I2gUflyumL+SCiSf5RTcD/nipCf+uFlL/8FS1f/1JrT//lJIf//FeT//+R7f//9Rj///8af///7j////0"),
  padded 72 2048 1 10 (h6% "QAAAAEAAAABQAAAAYAAAAGgAAAByAAAAfAAAAIUAAACNgAAAlQAAAJtAAACgEAAAoygAAKRIAACjPgAAn/WAAJpywACS1YAAiViQAH5PSAByIEgAZT32AFgeqwBLNB4APuPGQDOAroApR3FgIFyhsBjNk5ASkyeUDZYCMwmzfLEGwqBrBJiba0MMTGVB+LjJwT5vrUjD//9adbztR0UQxX0nmJ/dljYbEyw1LJWGlc32o35FOvXTiDS68XYzm3t7jL0+q8xFX6GlxQ/ncdQX+gjiQ/6nxoH/uIGg//JuI3/9q2O//6RpH//zn2///o5X///bo////QH////A////9A"),
  padded 72 2048 1 10 (h6% "QAAAAGAAAABwAAAAgAAAAIwAAACWAAAAogAAAKyAAAC2AAAAvqAAAMWAAADKaAAAzQgAAM0WAADKbAAAxP0AALzcgACyQqAApYWwAJcXqACHffgAd0heAGcGtgBXPxAASGT/QDrTM2Aux8uAJGOiuBusVNwUkG4yDuz+VwqTtYEHUMQ9RO/joiNAKDKyFn/1IU7w9ODM0aVUekY2xEdO+i2oqR5xFrIByMxrDd62rCsu+4ccjnXW2lxW8qTS7nvhVbE+zAouH6s6/6/qGxr3+rjMq/7Rxen/wbcG//RFHH/+AEu//7IO3//1jI///spH///hu////YH////I////9A"),
  padded 72 2048 1 11 (h6% "gAAAAIAAAACQAAAAqAAAALQAAADEAAAA0gAAAN6AAADpwAAA80AAAPqAAAD/KAABANQAAP84AAD6NgAA8dEAAOY2AADXu0AAxttwALQuKACgXkgAjB3KAHgZTQBk7KoAUxl1AEMAjKA03ydgKM9lOB7L71gWtdnuEFvLpguBaFIH5iFpBUrNeON1stbiNPlMsV+u8UzVr5QefsuMo0mGMxops++ulypDcsye5EjmwX9Js494RxXZ9xsk8736fXw/FS4+6XrwH7Pn3Y/sfpVH+1VY+/721Hn/ycWE//XdsX/+SVa//72zX//3La///vx3///mw////en////O////9A"),
  padded 72 2048 1 11 (h6% "gAAAAIAAAACgAAAAwAAAANgAAADwAAABAAAAARAAAAEegAABK4AAATYAAAE9YAABQVAAAUFQAAE9MgABNN4AAShvAAEYNgABBLHgAO6LcADWiYgAvYPQAKRT+gCLxssAdI8RAF87n8BMMTfAO6jIcC2xwOAiN7uMGQpthBHmoBkMfwsCiIQea4WqIAfjrVh0glReZIFwx8Kw3qlPIoNUzJZLulx3qrr+vhefyqzs0Ry2dtX7GouXbW5h3OcajvTFDlF8lgyzPwSOrZ+70QXv7qdvd/vhsBP/F8UZ/9DfdP/3QtB//oilv//HtV//+JFP//8m9///6wP///49////0v////Q"),
  padded 72 2048 2 12 (h6% "QAAAAGAAAABwAAAAgAAAAJAAAACcAAAApgAAAK+AAAC4QAAAv4AAAMTwAADIcAAAyaQAAMhcAADEfQAAvgiAALUewACp/+AAnQYgAI6ioAB/VVQAb6SGAGATkwBRGkUAQx2bwDZqriArNBIAIZHdyBmD+jwS9jv0DcWP5wnFftSGxV72BJS1j+MGftQR80dqiTouwqzBBsYic9MzL0Pqzf8m8sXFld3O4WwIuV+GgKDvw3S5YZ3Pdmja79LEhXrcV8y+cvMXn46acw/henkX+Esca/4vHV3/mmDK/+uI53/8O+u//199H//oHM///N63//+lO///90H///9C////6w"),
  padded 72 2048 1 12 (h6% "AQAAAAEAAAABAAAAAUAAAAFgAAABeAAAAZQAAAGuAAABxgAAAdkAAAHpAAAB9AAAAfnAAAH5mAAB8yAAAeY4AAHTCAABugcAAZvxAAF5wMABVKBwAS3U8AEGqIwA4FS0ALvuHgCaVVMAfCy2AGHU88BLb4EQOOZAYCn2zAAeP6DWFU1vUw6nHkGJ138KxnQ0Q4QhxJDilTEB2ZOekRzwtlF8jFXEC1ALmp+st6riGIAdtc0vu27W/BQg66YJ6SniOko49pvnwH0vvJi/M86MX8lywS/yVEIX/M2PA/9Oc2n/3IRQ//mFP3/+7fK//9eG3//6vK///2h3///xc////r3////Y////8w"),
  padded 72 2048 1 12 (h6% "AQAAAAEAAAABgAAAAaAAAAHQAAAB8AAAAhAAAAIuAAACSAAAAl2AAAJuQAACeMAAAnwgAAJ34AACa7wAAlewAAI8GAACGbMAAfGNgAHE+sABlXvQAWSniAE0DqQBBSH8ANkcagCw8pIAjUodgG54j+BUiSOAP0gyYC5SLpAhJAO6FyrkTw/R9H8KjNlLht7NY4ReZBPitoKnsaVLnzD5wIR0kMknC1Im30itrKUVGOrAso1cITUHDblMq6y3+UnkoXl8922oWH1zUja/SFGMX89KUM/z4k9X/TAU8/9lADX/4UIC//ptyX//Fii//926X//7k4///4F3///z4////u3////a////8w"),
  padded 72 2048 2 13 (h6% "gAAAAMAAAAEAAAABEAAAATAAAAFEAAABWAAAAWkAAAF3gAABg0AAAYugAAGP4AABj4gAAYpcAAGAPgABcVAAAV3nAAFGkEABLAgAAQ8uIADw+KgA0mLoALRdPgCXvgEAfTV9gGVF90BQQE/APkU40C9KVmgjIkcwGYZNwBIgUcwMlBx+iIcBIEWlgEpDps5esk5u9GFsRqVk25mAVoFqLzlKm7nKqh2Pc9dOLgRMqRpGdsNqtDuPRo/h2YR2IPNxHax8GFK0PtjPR1+tiJnv6kryJ/qkDGv+w/Op/7x3tP/ytQt//Zv+P/+cax//8YPv//4k5///y0P///r1////iv///+4"),
  padded 72 2048 1 13 (h6% "AgAAAAIAAAACgAAAAsAAAALgAAADIAAAA1AAAAN4AAADogAAA8MAAAPcAAAD60AAA+/AAAPooAAD1WAAA7XwAAOK5AADVVgAAxbegALRdcACh2VgAjsXYAHu8PgBpSsYAV+wnAEgBOwA5zVmgLXWAICMCIZAaYx60E3UxMg4IANEJ5CPThtBu0MSWLMRDBBCioe/k9WE3JIkcvr3ChHJJK15C9l67pmU58FWQvsrL4R+7Vm1iJdNr3yH5y5vQYO48j2F6Pl4fvjkE5B96ndaP2wIRt/ZVk3P9oZ9d/3VaPP/imIZ/+kFzv/75hR//1ZzP//nhh///OMP//+oF///95v///81////3P////I"),
  padded 72 2048 2 14 (h6% "AQAAAAGAAAABgAAAAcAAAAHgAAACCAAAAiQAAAJAAAACVwAAAmiAAAJ1QAACeyAAAnowAAJxyAACYcQAAkpSAAIr+QACB4mAAd4fQAGxDcABgcqwAVHWAAEioWgA9XleAMtynQClXXOAg7/CwGbV3OBOmWHgOsyw2CsJF7AezdsSFY5kEw6+SgkJ2nTORm8Zi2QaxZMSjvljGY79gJztn256im+KP070iNMsIRDOWDNmye0Kxe9W6zmSW57DwKnfQig09XbPNXzFK4a/D1nj372+9O/u0MpH+9Hso/8NJtn/zOH2//YWwX/+Poi//7f2n//1ra///rJX///ba////H3///+m////7w"),
  padded 72 2048 2 15 (h6% "AQAAAAIAAAACAAAAAmAAAAKAAAACqAAAAsgAAALoAAADAQAAAxOAAAMfAAADIeAAAxvAAAMMOAAC81wAAtGGAAKnjwACdqcAAkBSAAIGSoABymiQAY6CwAFUULwBHVFuAOq3QgC9XBIAlb2QwHQBpoBYAXpQQVkn0C951bQhu+7iF2+cug/qMaoKj9iGBtl3XQRXLskSsCts4aCeQyz2qJqyjuaX8FEUU5CtGcTcWKCUzc04s9xG/bToq6XdT7nh20sy9l4ilX0Rbck/Jxxl38S4Nk/wvJOH/FCJi/8reDH/05i8//d0b3/+f1+//8LQ3//3TE///ui3///hg////RH///+w////7w"),
  padded 72 2048 2 15 (h6% "AgAAAAIAAAACgAAAAsAAAAMAAAADQAAAA3AAAAOcAAADwAAAA9sAAAPtAAAD9YAAA/MgAAPlMAADy5AAA6Z4AAN2rgADPW0AAvxpAAK1pQACa1sgAh/YoAHVV1ABjdvEAUsYlAEOWgUA2HvpgKnplECCpvyAYmEO4EiCijg0Sph4JOKMyBlwwZQRJ0xWi04EtgdICkiElXOsYtIYrgmye2PU/7zhjJNZa8ZTLYgFrg1jKhkKoNQtZPBxlw9bqyuslrFV5Ev7Nvc1ljp9V92zPzzgJ5/LDhjP8nexh/zBsBP/RlfR/9l/5P/4pWR//rd3P//MIN//+K1P//8Wl///5qP///2J////uP///+8"),
  padded 72 2048 2 16 (h6% "AgAAAAMAAAADgAAAA8AAAAQAAAAEQAAABIAAAASsAAAE0gAABO4AAAT+gAAFAcAABPcAAATd0AAEthAABIB4AAQ+PgAD8TcAA5uwAANATgAC4eSgAoNIQAInIigBz8icAX8f7AE2hysA9tEhAMBJWUCSw4PgbbJHAFBCKtA5dUa4KDzF+BuOKCAScw4ADBNN/ke5yLwk1PdbIvRo7lHEZaXVCMQwPpe8W9BVOsk4rvmWE1lwlW3tjx0I9yALzGuy5JO95pDMGPf8P/F9mEdZP1Cdd9/QwQPP9AMIR/0l0Rv/Xe5l/96jmP/5rMV//ueFP//UCt//+dbv//889///6uP///3t////vv///+8"),
  padded 72 2048 2 16 (h6% "BAAAAAQAAAAEgAAABQAAAAVAAAAFkAAABdAAAAYIAAAGMgAABk0AAAZYAAAGUwAABjvAAAYSYAAF1zAABYtcAAUw2AAEyjAABFp9AAPlKkADbcFgAve0EAKGJrACG8PkAbqc+AFkGLABGPFYgNlA6kCkmF4Aeh5pEFixf3A/CSq0K9OMZh3M6rwT0E52DOFBI8gvht4lFilc0xdV87HWepC9Ec1r8pwWz6BXP7Uir+AYSBnTQLutt5ai9y/twWu419o56LB55Pi0rdB905XkP2KkJl/V6m+v9WY0B/1/C1v/csgh/+MlQv/6kd1//xD8v//a0V//+tOv//9dR///7nP///49////xP///+4"),
  padded 72 2048 2 17 (h6% "BAAAAAQAAAAFAAAABgAAAAaAAAAG4AAAB0AAAAeIAAAHxAAAB+4AAAgGAAAICYAAB/bAAAfNYAAHjXAABzfYAAbOqAAGVJoABc06AAU8mgAEpxIABBECAAN+jJAC81lgAnJmPAH9504BlzqHAT7tL4D00U9AuB7moIecGgBhx0B4RP5jGC+gzrwgKLJBFTwiPY22AiHIqCSixVhjwKM6hKih6IqCdRrA3XagXY1hWTdBELC+xVCaMccRTd4Kwhc+5LcrvmdBKeqoVP75XjK/fgmnAT9y8Nnf2ouZj/aiLNf9zcjb/4UIsf/nDxT/+1c4f/80bL//4I/f//uoL///eEf///Fj///+gf///8j////u"),
  padded 72 2048 2 18 (h6% "BAAAAAYAAAAHAAAACAAAAAiAAAAJAAAACXAAAAnAAAAKAAAACigAAAo3AAAKK4AACgSAAAnBAAAJYcAACOigAAhYlAAHtZAABwRVAAZKJwAFjH2ABNCxYAQbqSADcZagAtXESAJKeOYB0PJDAWl1FYETbnXAzaFLwJZZkVBrn3f4S2WCLDOuGVoipt2GFrl9eo6TKH/JJHnNxZwXAwNeLudZ+rLb+SOtPgikl9l6WyTyQzGXR9DajOzSLgLQ3SdNFi+bw6Izfex+ahb5+xCIfjtG4b+Bx6zf3rncD/e9N5f+E8Db/5Uflf/qeyj//AJvf/9S7T//5Xef//xcT///juf///PT///+uf///8r////t"),
  padded 72 2048 2 18 (h6% "CAAAAAgAAAAKAAAACoAAAAtAAAALwAAADEAAAAyYAAAM1AAADPQAAAz2AAAM1IAADI/AAAwn4AALnkAACvYIAAozeAAJXAgACHX8AAeIDoAGmQmABa9c4ATQxAAEAfnAA0aHBAKgrIgCEWhIAZiTbgE1EtzA5RNBoKZJFqB2LceoUjSevDf0G/glQl7dGEUTxg92qQdJo1HHJeCVqDOB97HSDMQaTSx7cF6ouwM5XQQYQ7Jnreia4++ariWh7udaahnbyIE75e4wqWT6isvVfmhg1r+PKGaf4nb3z/i4Tuf+UVQT/6Mrif/tcfb//JWQf/9s7j//6Z3f//zzb///ocf///XT///+5f///8z////t"),
  padded 72 2048 2 19 (h6% "CAAAAAgAAAAMAAAADQAAAA4AAAAOwAAAD2AAAA/QAAAQOAAAEHAAABCEAAAQbQAAECqAAA+7gAAPISAADl5QAA13sAAMc1wAC1iqAAovxwAJATGAB9U5wAazi0AFosDQBKgXAAPHPVwDAkr2AlnTPgHNFikBWkOFgP7Ic0C3ne4QgZDJuFl9h5g8fPNKKADS2Bnh8b6QYiQKiiWHAkYmULazphjHQh7bYhE1OfccrM4mbl7YHOWzMZD0WzeJmM5Gz8ZXZwMIC80SV+nvxHl0+w9f136RpRE/m0zHn+XUuA/5mJTH/ofj6/+vhL3/8AfE//0U33//g0E//+0mn//9cy///7GX///3g////wn////O////7A"),
  padded 72 2048 3 20 (h6% "BAAAAAYAAAAIAAAACIAAAAkAAAAJoAAACfAAAAo4AAAKaAAACoAAAAp+AAAKYQAACieAAAnSYAAJYvAACNuIAAg/iAAHkyoABttGAAYdGgAFXe3ABKLIoAPwK0ADSdPYArKXUAIsTiIBt9aeAVUpywEDfwJAwXj/AI1WryBlIoroRtxE1DCaB04gn/vOFW43UY3GNVfIqbDhxVTpauM2SnCB5RohLRhk6OKe6UQgWGOYUzBOV89Z+Zj/zcOIZRczDwMDuWaW7ein0Vr4nCfyfcQ8gr9bhJkf0xtfb/Rqkaf9L30z/1vjRf/dIp7/+SG+f/7A/7//yx8f//gRD//+7wf//99b///8cf///5L////n"),
  padded 72 2048 3 21 (h6% "BAAAAAgAAAAKAAAACwAAAAwAAAAMgAAADPAAAA0wAAANXAAADWgAAA1SAAANGYAADL1AAAw/YAALoaAACufQAAoWwAAJNBoACEY+AAdTyIAGYzmABXqTwASfDTAD1NBoAx7XcAJ+4FIB9XrWAYIrQwEjnHzA19qvwJyPvhBvO3MQTWMRpDS1l2AjI+T2Fu2Cno6jz+SJJgSy5ZiIwuNZ6arR90HNwSFWHnyjKbKwWlaH3zEqjhuaVwv/LemaYodB7GJDvvQcDeqi3SD5SHuaffvo5b9skicf2At8L/XDexf9h9ab/3ELTf/h2TL/+hpnf/7wFz//00Bf//lVb///HBf//+Tb///9Af///5z////n"),
  padded 72 2048 3 22 (h6% "CAAAAAwAAAAOAAAADwAAAA/AAAAQQAAAELAAABD4AAARHAAAERIAABDcAAAQe4AAD+9AAA85wAAOXnAADWLIAAxNdAALJfwACfSNAAjBagAHlHUABnTDoAVoRPAEc4FYA5l7yALbsgwCOjpKAbP3awFG3PlA8Dm94K0BLaB6DQ2oVFLGxDkKHpIlxSvxGHsF6Q+Hw3eJpN00Jdz2qSN9qmuSCVSGJSoqcBynU6VTXDswJLH+urvasFsf7g2xU8dP5rI7xCIQKex4B7T55qlDfi6a5T97+cof3HhjL/b2J5f91cab/4OPqf/l8QL/+vCrf/8YWr//2iYf//pmb///Qcf//+lj///9ef///6b////n"),
  padded 72 2048 3 23 (h6% "CAAAAAwAAAAQAAAAEgAAABOAAAAUgAAAFSAAABWQAAAV0AAAFdwAABWyAAAVUQAAFLeAABPoQAAS5yAAEboAABBoSAAO+vQADXv0AAv1owAKci+ACPsPQAeYfiAGUR5gBSm8qAQlOxADRKMsAodYWQHrYsOBbciagQrrKYC+3rewhbYKgFu9JnQ9oaYMKIlcnBoZwhaQc6kCSicQiEYiocGTocUxAhtuzqEy8BTyq24XIV4U7nSyzHNQWwZAJy4wH5KnXSEg48j+35HuLPiC+njNiX5dEj+/ifvgn+B2dk/4CKgn/hr94/+T4MH/6YUm//uqj3//OwQ//+AKn//7Te///2Fn///tK////dn///+s////5w"),
  padded 72 2048 3 24 (h6% "CAAAABAAAAAUAAAAGAAAABmAAAAagAAAG2AAABvAAAAb+AAAG+AAABuCAAAa3gAAGfUAABjLAAAXZYAAFc1QABQMqAASL3wAEEKgAA5TBQAMbRKACpv2wAjpG8AHW8LgBfjSEATCz+ADug1sAtz0IwIobE8BmE9zwSfaaMDSFL8QkiYoEGOV5cRCc4IiK2qyHhvGEnCRZU9hSqtce+Zo2VMDxd1iei1iVO07kPPgr27+61/fbsAzkfODm1gNGa5QpnpHaYbFC82EK73vv/eE+v6GH36HQLK/lpmr3+QHxc/4/AgX/lfhm/+iHt3/7J6o//xKU3//WJQ//+UHX//8EE///3vH///wS////in///+y////5g"),
  padded 72 2048 3 25 (h6% "CAAAABQAAAAcAAAAHwAAACEAAAAigAAAI2AAACPAAAAjyAAAI3wAACLUAAAh0gAAIHwAAB7WQAAc62AAGsbgABh2+AAWC0AAE5QMABEhXwAOwiQADINnAApvuaAIjtaQBuV8cAV1hHQEPiy0AzyIlAJsCOEBxwvAwUdmNcDm2/0gn36I2Gvv6hBHijtsLm7sZx2DC2WSXlYDCzKY48awDCWD6is7wj9LUdFEGweWs10s6GGd8iS0UL+I26Zxmw5vkttHdTf1I9G/AonxNg3S+3msln6ty2W/ogmtH+c9SO/51T4X/o3N2/+uouX/71KY//zUk3//cfc//+lHH//8tK///5Hn///y4////mn///+0////5Q"),
  padded 72 2048 2 26 (h6% "IAAAADgAAABIAAAAUgAAAFYAAABZgAAAW0AAAFvAAABbYAAAWhgAAFfwAABU5gAAUQ4AAEx6gABHRkAAQZMAADuGIAA1SAgALwGMACjZ1gAi9EcAHW7KgBhgnYAT2aNgD+JSsAx8K7AJoqBMB0xLigVsUYoD88KuAtLhrsH6NO/BW1WdoOl41sCZt3r0Yx8QwD6ZV88muMbol3bpHI3vCwUIHKRbZKH5AFKY8mYJbl6EMMaZDDNqDonUt+Gt0p0ZX/2vAEdgR6tU3RPlG/QR99QDDP2hWeR/WJ3ZP9QyfZ/1Ko5v/Xo4B/9zEEP/41Ct//qWMP//Dx9//9m7P//6fN///0iP///qB////TP///9t////yP///+U"),
  padded 72 2048 3 28 (h6% "GAAAACgAAAAwAAAANQAAADiAAAA6AAAAOsAAADrQAAA6QAAAOSAAADdwAAA1NgAAMn+AAC9agAAr2sAAKBbQACQnOAAgJdAAHCviABhRDQAUqgMAEUeiQA42WwALffHgCSGeUAcgdqAFdhp4BBuDQQMH40UCMX1GgY5i4sEVDdZgvM50OH4PXLxScwKmNNJyeSEmGCUUYRvfTEbIPYc/tACkMooK0mKRujFUuSpuuuveq2TuTQy1tvViXDfiMG6oRSHHimeBs9lSLY3zzDD2/FEhHn7wcrK/tZdHX+ypsG/7QCzH/ubic//DFHX/87Au//2xYn//mg8//+/qX//9so///7OX///2w////sH///+4////4w"),
  padded 72 2048 3 30 (h6% "IAAAADQAAABAAAAARgAAAEkAAABKwAAAS2AAAEsgAABKEAAASDwAAEWwAABCgAAAPrsAADp2gAA1zaAAMN6AACvI+AAmrWQAIarMABzdPgAYXI4AFDtXgBCGd+ANRPaQCnha8AgdWngGLMY2BJyapgNhFN+CbbPxQbYTk2EulMYgzNCIQIfXSuRYRIHGODBrCiMK9/8VagJeDNM3HIeH4OI0VndOinPfOzVcxvjmvopaz2Z/t6u2Xm8NXHsSdy7CJoyHk/XUs9yye1H079GW/K7m7n8NHZ2/vebb3+7w46/71tb3/wtuy//LXqn/9XAW//4I2n//qcI///J73//+E4///8BX///4M////uH///+2////4Q"),
  padded 72 2048 3 32 (h6% "KAAAAEQAAABUAAAAWwAAAF6AAABggAAAYMAAAF/wAABeEAAAWzQAAFeAAABTAQAATdKAAEgUQABB6mAAO3xQADTy6AAudmgAKCxCACI1aQAcrMwAF6ZvwBMvAWAPS/5wC/xXeAk5cWwG+GdKBStkwQPC+RQCr0WwgeD1UuFJ8bSw3da4iJIpHZReW5hkO6+DaCT+e8MWeL44DWGaKEfQej30elE9aoUAbCVksAJWwhEhm2gDx1k2/xBDHLsCNM7alevHnOl9E9/V1lX1/McM/QS3cX8nJeo/xWQEX/D6Ys/8XIkn/yueO//SnWX/9vSW//5UJn//tyu///SpH//+ZQ///8rn///5W////vX///+0////3w"),
  padded 72 2048 3 34 (h6% "QAAAAGAAAABuAAAAdwAAAHsAAAB8QAAAfAAAAHowAAB3GAAActgAAG2KAABnSgAAYEEAAFiZQABQguAASDDwAD/XAAA3plQAL8uaAChs1AAhp9UAG5FqgBY1LaARlgAADa8TQAp1VYgH2RcABce7uwQtUrqC9fPxQg7SYeFm+wCw78MXMJzwktxkq0RGP0fFhCb7+9MXirTrDfCMlYgYyVEUnb5UipXLcClsYZ3CxXhK6Gl3T5y3l6WeXPdEjs7xb5AnpTfZS+K5eBn28n0W/VKCgH8+kOc/zBNv3/LIXq/80hNH/0ezK//Y43H/+EJ6//6UYH//woY///Z9n//+qS///9On///6U////wn///+0////3Q"),
  padded 72 2048 3 35 (h6% "IAAAAGAAAACEAAAAlAAAAJwAAACfgAAAoEAAAJ7AAACbgAAAlrAAAJB0AACI9gAAgF8AAHbkgABswIAAYjJgAFd7MABM2tgAQo0UADjGegAvshwAJ3AtACAVTMAZqrrAFC9HwA+Y4ugL1olwCNJkQgZz3Z8EoYLPg0KSgQJAJs8hhfej0QK9WPCoQ2ukaz83IEL/YCspBrE2GKGPYw6A5vpoYTtp1MD1JnqmWyv9c+jUuMjGB8Fq3S6luCl5Vp0waSUvBu+nt6z5HrPlZrJ599RgJP2ZenB/U8QtP9IU/h/0ZEWP/ToUl/9gXGv/3ltJ//ljUv/+y4Z//8w0P//4Cd///uJv///a9///+xv///8Z////sv///9w"),
  padded 72 2048 2 36 (h6% "oAAAASAAAAFoAAABiAAAAZYAAAGcAAABm4AAAZUAAAGKgAABfCAAAWpIAAFVdAABPh4AASTTAAEKLYAA7tGAANNjQAC4f9AAnrWoAIZ+aABwObwAXCrUAEp3vQA7Ks7ALjXPYCN2VoAauvBAE8hu3A5e9TYKPlf+BymYNITpW9iDTWmL4i1EcwFoFQJo5BHzeI2bY15WM10PM3U4Vh4igPARUjd7qcc+MFVtEAdK9mjKeZfmZ4jYZTE8cWcHmrrMKtYeNfMnb2hKWufPtxyD8UQvifuzO7r+zY+ef67bGL/roEKf+yqGz/7ro6f/xih7//S12f/99Ob//6jAf//yrD///iPf///CD///94f///5L////Zf///7b////b"),
  padded 72 2048 4 38 (h6% "SAAAAGgAAAB4AAAAgQAAAISAAACFAAAAg+AAAIEQAAB8+AAAd7QAAHFsAABqRQAAYmgAAFoGAABRUYAASH6wAD/A0AA3R4AALzzAACfDHQAg9HsAGuGUwBWSHMARBXLQDTPVYAoP45gHiEWGBYlRmQP+jJOC0+q+gfbD7MFWdopg5L7QKJXNoPRgLig8PIpBgCVcf6GWnBk1jWvCQCfROFTUeGtGuoL481FjNiJIwSh6R2eC4Js2vSNMXJt9RG7MZxEHluIQ891o3SX1ECJa/K9OZX8J+Sy/u/iO3+4btm/7ic1n/vLcA//ETmX/85eQ//2YR3//kVG//+2pn//9N0///5zn///zA////iX///+W////2A"),
  padded 72 2048 4 39 (h6% "cAAAAJAAAACgAAAAqAAAAKuAAACrQAAAqIAAAKQAAACd4AAAllgAAI2eAACD5gAAeWYAAG5fgABjE2AAV8OAAEyu2ABCDoAAOBMUAC7jBAAmmWoAH0XOgBjsrSATiKrwDwxKyAtj7twId/GkBi6mKgRuGb6DHX1XwiYq9KF0R2Lw9wqq+KC/ylxmj2OiQCj56idcBXUXroquTfrDougZh0wEm915GpPNVsVq8W48xJdc5Wj7p7u3WOTKnNl/QG7kJJKnn5xpc+B8XvH2GcJ0/QTiGX8kQGO/w6TdH/A7s6/8GEWH/xYH0//MdeH/9Vwu//3zm3//ol8///CW3//9rG///61n///1C////ln///+a////1w"),
  padded 72 2048 4 41 (h6% "oAAAAMQAAADUAAAA3AAAAN4AAADbwAAA1yAAANAQAADHKAAAvJQAALCYAACjfAAAlY6AAIchQAB4iKAAahbQAFwYOABO0BwAQnXiADczPgAtI0UAJFKnABzAwgAWYXywER+iKAzffKgJgXHmBuRoTwTnzVYDbSSTglkYH0GUEJSRCmWCAKw9K9xtNIBgQ+a85ilolNoYxcxnTosmbEhh+C00vxnteqRnGDVygrcUx+z2D2pmxs437dn13RRYFu76gDYnp8Sfk+NWx1n3DkJE/VMPGn88E4m/yoxqn/Ihi0/8lpB3/zT6E//TlQ3/9uSQ//5CNH//sPE///MSX//+Dy///7sn///2w////oX///+c////1g"),
  padded 72 2048 4 42 (h6% "4AAAAQgAAAEYAAABHgAAAR4AAAEZgAABEcAAAQdAAAD6iAAA69QAANuMAADKCAAAt7EAAKTyAACSNCAAf9zwAG5HqABdwoQATotEAEDNogA0otqAKhKAQCEUWWAZkwmwE286QA6C6rgKpKF0B6o9xQVrQtmDwobAgo9ESuG1nhGhHquPCLgudlR0DwS+R7ryGCt9SnCZ3zQxDxuGFQip2GpE4csHYrSe+jl52NRKyyIijGvBbYO4evco3Uuqyk8PXCdnr1IQE+X17xH37TqY/ZnQon9Rem4/0LRb3/PPfq/9BX/n/0/1i//ZvvX/+DWu//6FPH//vUa///UoX//+YW///8aX///4I////qn///+c////1Q"),
  padded 72 2048 5 44 (h6% "nAAAALAAAAC3AAAAuYAAALgAAACz4AAArfAAAKZQAACdXAAAk0YAAIhJAAB8qIAAcKZAAGSF4ABYieAATO+YAEHtHAA3rvYALla5ACX6R4Aeo/8AGFOMABL/XwAOloWICwK5kAgqdMIF8ttgBEFe6AL9BFKCD0bLIWSavWDsnYKwmgMPdGJU9u49lV9cJdXiYpbOqtnNfjF1Z9Za6GR4yQYCghK57WJHZ77AgBwdZx5hFLaHJ+lcgLjIDr/+ffeReApb2y2DtfQxMoT8XOeefu0f7j+yaU3f6x0aj/qnLsf+s8dz/7PRLf/vjqr//KyVf/9fYz//4+Sf//t2D///Uzf//+gL///8of///2D////O"),
  padded 72 2048 4 45 (h6% "AbAAAAHQAAAB3gAAAd8AAAHXgAAByoAAAbigAAGjAAABijAAAW7EAAFRZgABMsIAAROCAAD0UoAA1dagALihMACdMAAAg+aIAG0LNABYxugARyYkgDgb+sArhj/AITKFgBjjYZASVYR0DUREFgltVTsGk5FrBIDEJIMGk3jB/qlOwUpL1XDRlV6kgnfSCk+wA1kvw5qQnBqfORA9UREpOHZYhSXXO2LUEdi9h+kt1tE2c3VuSvnouYBmTZ2xAlePNSR2p7zZE6PqmrOh+XPK+P4UY9p/diXfv9sjGt/2oDkv/b1z1/98OGv/47+t//pS8P/+77h//9Cpv//4Zp///t/v///X5///+jP///7Z////nP///9I"),
  padded 72 2048 5 47 (h6% "ASAAAAEyAAABNwAAATUAAAEuAAABI8AAARbQAAEHmAAA9ogAAOQKAADQiQAAvHKAAKg1gACUPOAAgOugAG6ZAABdjKAATfyaAEAMOQAzzEwAKTxpACBNPUAY43eAEtsOgA4Kj9wKRjSEB2KFyAU2crkDnMilgnUTQUGj9mQxExvokLDTwtxvg9BARQEfdCnm86WY+aVlDp3EgShnFMekv3cLSqOKD0FxoKN4x0/fZWoKav+3vP053Px7Ds7vmvWnoxXpK+FwEGX2UzDK/Q7ys38klf8/wuFJn+/DsA/75hsn/wSUq//HHd3/8+MW//2VK3//jNA//+waX//80w///4gH///vM////Xn///90////zQ"),
  padded 72 2048 4 48 (h6% "AwAAAAMgAAADJgAAAxkAAAMDAAAC5IAAAr+AAAKVQAACZugAAjV0AAICBAABzbIAAZmUgAFms8ABNf1gAQg8AADeD9gAt+pwAJYNsgB4jdUAX1YIgEovDUA4xyTgKrp5sB+bR0gW+S3EEGdALguAlMgH60qhBVogrcOM1mdCT522oXnqGzDs46eQkbjdsFf7uZg0Jx7dnlxfZxFd3p/pxFAmxWeOfQrx+xEplRWzstbSRttwmTU/umpjeF4KWiUvVfQFd8hrjBvuhIWZ+rgObv54p0V/k7N4v+Nr8J/41C6P/ktLh/+d2pP/6z1d//vicP//PS5//96Pv//6sV///zfv///jt///+4v///7x////mP///88"),
  padded 72 2048 5 50 (h6% "AgAAAAIKAAACCAAAAf0AAAHrgAAB1SAAAbswAAGeMAABfuwAAV4OAAE8TgABGmGAAPj1wADYq0AAug7QAJ2UOACDknQAbEJuAFe/JABGB9IANwOKQCqF40AgVCywGCq9uBHB6PgM0kYmCRgaQgZVx7kEVUtOQujgH6Hq81hRPZaYgMmf2oR9oGFETNPpxi4f3hqbMSQ8T79gKMj2oAQlBIHnGsO8g+GAK9nUzatSCGy6EKQ41YknHWrdNi8Zb9F3slVNq+bGgk34HdmA/aJOEH9R0Bk/0BzjX/NyXA/83vHH/0K2E//Vvfn/9x72//5AZH//rcY///H5n//9yS///6yn///0E////gX///98////yw"),
  padded 72 2048 5 52 (h6% "AqAAAAKmAAACnQAAAoqAAAJwgAACUMAAAiywAAIFUAAB24AAAbAgAAGEIQABWGYAAS3EQAEE/KAA3rMAALtoaACbeFQAfxe6AGZWngBRI8iAP1IXwDCey6AkuEOAG0SNQBPnUNAORr7aCg9RiAb2U2SEuz/LwygnPeIRTyxBVEkh8Na5waCE/5YCUN5mvzBH5RscT7GP0E/1mYk9emKFJjOQstNFhGGHHAFQ0KrsCG36vSu5VuOM3Z0vjs8sStmXuSD+s+kgr1345bZQ/eHMfn9lFUw/1bA3n/T7Iq/9RXpH/1wHc//bot3/+Gjw//6D43//uqA///Q9X//+Ju///7p3///12////jX///+A////yg"),
  padded 72 2048 5 54 (h6% "A3AAAANuAAADXAAAAz6AAAMYQAAC6+AAArpwAAKFSAACTagAAhSyAAHblgABo2wAAW06QAE55EABCiTgAN6ImAC3atAAlPaWAHcp9gBd29SASMNXgDeASGApo5gAHrdgGBZF2FgP3unYCxw4zwejqJoFKIE+w2t0rGI5zWchbBD/eORZW3SMm0cEVQIEyzJ5FICdcM8okOC9hWmD5RgVR2/RWuJ6/nmN2dlC0482CW8tsrC50cn4ncykcq898V+Hv3F7g+tMGVH5nLPK/huB6392eFg/2q6xn/ZYZ2/9n/8H/3I4O//gw+n/+YYI//69yn//xZI///YnX//+da///8Xn///3W////l3///+A////yQ"),
  padded 72 2048 4 55 (h6% "CPAAAAjcAAAInAAACEIAAAfVAAAHWYAABtMgAAZFAAAFshgABR14AASKDgAD+pQAA3F9gALw2sACek1AAg77oAGvjyABXDlsARTAPADYjnMApshjAH5heIBeMWPARQdLIDG54LAjM7tsGHvGnhC5+/oLOOoaB2S0DwTIR05DCX0GIeTC46EoxJpMsmoxsGlcYFQ9I4fTouC3XFOScnIqz9P81eJ2iYMoron5rKUiHuChpiN0ivlGO/H50F6coSUvioO1p9qPfnP0hXe1/J75SP8MCM9/vjs+v+8Ycd/73mYv/wr+t//KYPP/9PRh//3eDP//naB//++Ev//9bl///57P///xF////Pv///8B////jv///8g"),
  padded 72 2048 4 57 (h6% "C6AAAAtoAAALAAAACn4AAAnlAAAJO8AACIaAAAfJYAAHCEgABkcsAAWJoAAE0v0ABCYkgAOFc8AC8q9gAm79AAH65IABlluwAUDY/gD5a1EAvtUQAI+nn0BqXUzATW/1MDdrSEgm+ia4Gu8bbBJIZd0MMFUqh/rbj8UhR4WDPPrTMgHSE7E4wTyMuvuR9m3UtJs/aEsWo/83WZQbuAHLD6er5f880mM1P2LdsfSTIuLNBRh1Zg8WPEVUsR67LW4vlUiGJ94064v1tIjl/P0q0P8oAR1/xiZWP/E6S9/8adiP/yyxt//SDrv/9pkp//4yTv//rVR///I5v//93B///66P///zF////Sv///8B////jP///8Y"),
  padded 72 2048 5 59 (h6% "B4QAAAdQAAAHAwAABqWAAAY7gAAFyIAABU8gAATSMAAEVCAAA9dgAANeLAAC6oGAAn4OwAIaJAABv65gAW80mAEo3CQA7HKMALl7WwCPQHGAbOOKgFFvW0A75y0wK1QBSB7OufgVhyGSDsfykAn4RGgGmuPmxEwtGYK++DbRuRhYiQ/QQJCkg+/aYdIATzkoO5Gg1TvVUo0pBopRLa5lpuWKWw2FkwGgpn2W24F3UXJs9JC7GczJ3kl63w9rtakXz5VTC/DDr3H7Y1TE/qjgMn+geFu/5pRL3/mM/+/+ccLX/6Tx+//sVOX//ABM//8843//3Uc///o+3///G4///923///6U////qX///9+////xA"),
  padded 72 2048 5 61 (h6% "CbQAAAlcAAAI7AAACGkAAAfXQAAHPAAABpqAAAX2KAAFUjgABLGkAAQXKAADhRyAAv1rgAKBggACEksQAbAw4AFbJqwBErfAANYa5gCkSD8AfA+PwFwtRyBDXPoAMGhdeCIyVagXvhMaEDKXRwrbNHGHJcAQRJ81KaLvdYdh1LwIaR8ubRCs2E0YZjfnMztq87mh9pmaUxnM/mqTkc2FxU+zaxsIFOWmdqAU3e0hWnNmZs07esQa3m3V0u941vFH1CUWO/JJXh374Ah2/s8Tw3+rpss/6bMb3/phDE/+pyp3/7GrW//vMLH//JrA//9bYX//4uG///syn///QY///+MH///68////rH///98////wg"),
  padded 72 2048 6 64 (h6% "BjwAAAX6AAAFqQAABU3AAATq4AAEgvAABBgwAAOs1AADQtQAAtwJAAJ6EYACHkvAAcnJAAF9RxABOTDIAP2hWADKbDoAnyiDAHs+EoBd89MARn2owDQJI8AlyEF4GvnL2BLvMW4ND/F1CNrnUIXl33dD2+1MAnr2zqGQ3XH4+JbL3JdwmWpapTiLNVKM0x7Wj67RisebadIfKrVqOJL68WfocZQFAD7WAncucByGmDooq9id6rbez0fKSYfCeCbr7Cix1fnVpZr+KD1vf3ijlb/ay5kf9joQD/2Nb8f/atFz/95U6f/40kr//o8sf/+6lz//88tf//3+7///sHf///Oz///9vf///1z///+9"),
  padded 72 2048 6 66 (h6% "B/4AAAeeAAAHLAAABq6AAAYpAAAFnpAABRIYAASGXAAD/cYAA3qXAAL+uAACi7gAAiK9AAHEglABcVoYASk1AADrrsgAuB4aAI2mQgBrSVoAT/lsYDqnjlAqUC5gHgQ5qBTvEgoOWZaDCaqyPIZmAzqEKTBmQqh8vjGrD4XBB01BwJ+AETBe8zkXN4/fGR/47QjSGdXiKhahw5WKFqmi/8qYEZpQ607YrfAqcTT8qbqX7s1eFVajD1eKV3fIE2Sr7hQpQfp3TT7+Wzuff4gJwj/fPRnf93ME7/3fV9f/fyhD/+McJf/54Ub//seTf//Fkj//9cif//5UT///vYf///V7///98f///2D///+8"),
  padded 72 2048 6 68 (h6% "CjgAAAmtAAAJDwAACGSAAAexoAAG+oAABkLgAAWOAAAE3u4ABDhXAAOccgADDPmAAosegAIXiRABsl7AAVtPzAERqW4A1GujAKJgVAB6MgmAWoCy4EHzSKAvRZmgIVIDdBcXOsIPupmJCoeaWAbtP3SEeiKAYtfVGiHGGvp5FmFWSKezVQpjTCCcOc6fUCEZ4eWSpyfIylnQ14WpHGLzDbF12aBbTEzbONsJcj4m5LsAXW5ePQ6wT2YciBfNOaZz79RWbfsJqlz+iRLsf5XIhL/jLUFf+IZvj/4m60f/kM6L/+c6Nf/6ySr//veAf//O1j//93Of//6bT///yFf///bz///+Gf///2D///+6"),
  padded 72 2048 5 70 (h6% "GhgAABiOAAAW2wAAFQ4AABMxQAART0AAD3DgAA2eSAAL3vAACjkeAAix2AAHTNYABgxswATxlKAD/AgwAypqyAJ6fZwB6VlsAXOp4wEV5aqAzH/rwJQQy2Bpc7RASdtGkDLbuggibR9KFudOHQ75aNUJnsElhhKnxWPEWClCS9QgwWAsffDPa/bQeCO8B0R18lSmZwUvFTgcCsuO8uTmNmbho0xd41m7UGEo5nR+FHbF3jG8xI3JnudV3i+j9ql34t69e/cd4+39ZQr0/0Q/J3/NX/g/8vR53/zLrE//QG1H/9WX6//3IZX//kD0//+taX//8ba///2tX///oo////BH///8c////sH///9w////uQ"),
  padded 72 2048 6 73 (h6% "EJgAAA+HAAAOX4AADSqAAAvvIAAKs9AACX3oAAhSmAAHNjgABixrAAU3/IAEWtVAA5X7oALpn1ACVS9IAdd4SAFuyFYBGRTAANQfTQCdmESAcztuYFLm3GA6qxAgKNS56BvwwrISy63nDG2DmwgTdQLFKE4xQzyWleH/B2BpNcT36LiVlbJsJnetPlRGGaNZjBoTvaHZytzEYGXk7FNDKDT5WavAzxDf971idCfD6Lu/IziehNf8b4Aq+pfWVig78uUDSfwHPmz+16sQf60a8j/pyjKf+lAvD/6cqjf/rYvL/+3dPf/8Oyz//0M1f//dU7//+ggf//8H7///2Kf///kb///+Uf///2D///+2"),
  padded 72 2048 6 75 (h6% "FRYAABOdAAASDYAAEHHAAA7SYAANNzAAC6cwAAooXAAIv+AAB3HcAAZBSYAFMADABD67AANtK4ACuiAwAiOtYAGnXUQBQmCIAPG8b4Cyc3GAgaaeIFyusDBBLLRgLRLeEB6mq9oUfc3JDXdWnYiyrv1FhY3I43HzPjIc2dGhRglE1ME9O2Zwo58EQJjjyaR3IfGURkgoCxxTqhYBo3tLNMw0SbEbOHTiLDPXdQjI6TwV3WIepSAqb4vCQ1faWJFz9DqXhfx0cdD++SbBf7bvTz/sjB2f+w0F7/7MuXf/uSbz//CEHf/8zXb//2DTf//i77//+wUf//8xD///3rf///nj///+Yf///17///+0"),
  padded 72 2048 6 78 (h6% "GrQAABizAAAWm4AAFHpAABJagAAQRYAADkPIAAxchAAKlagACPO/AAd50oAGKXqABQLo4AQFFDADLedgAnp9xAHnYQoBcMZ9ARLHCgDJjvNAkYOBQGdd2DBIO1WgMaSPwCGMoHgWSqm1Do+B8QlZS7qF5mzE46j8RZI7YtWZVpJdnMn5NyB1IvJXQtpnR6WRJH/UzD+CK1owlVYdYvSrQOB6dbY0iN7kQgIJddwQorxmt4/ewwHXb5Zpd0feAUZD9XAf7fzWtM7/FxHdf7+oGj/u+iIf+7JEb/72fSf/wysz//LKBf/9Sf7//3ndf//npT//+9ff//9TD///46f///p7///+bf///1r///+x"),
  padded 72 2048 6 80 (h6% "IcYAAB8QAAAcRgAAGXeAABayAAAUAXAAEW+4AA8FWAAMyQIACr+HAAjry4AHTt1ABegXIAS1WtADs1jQAt3e3AIwKDIBpSlSATfS9QDjSTjAow0loHMYekBP7JvoNpaCDCSp6zIYNlucD7hIqooIhM7GS5IlQ+IJUpJaz93ZZ3eWmNLVawB5qnU9RRvW/6apFpaVUEdfq5a4xEY4V9NLTIcUgbsWkhrmPZFedqOHtTyygc4e3tHiL6BB9TfhXOYr9ooyKf0vn/z/MfR8f8dwnb/xIWBf/EOzb/8a/nf/y907//S/tf/9tKD//48pf//rnz///Iif//9vT///57f///r7///+df///1j///+v"),
  padded 72 2048 7 83 (h6% "FUsAABN5gAARoIAAD8oAAA390AAMQ0AACqA8AAkZngAHsxgABm8WgAVOzoAEUlAgA3ilUAK//IgCJdlEAadHqgFBDxAA7+AeALB8O4B/1LmAWyEjAD/s8kgsHY8QHfHtShP9Wg4NHwqMiHfewgVfjCtDWhqJog5REok9bdYYvElFlG3eqlQ/F8y5I6v7vNPePKQq6J1rpei1sJMpJe0hq9Uc+t/cgql0DfJZu68WmV58doQvfD1i99SjgqvyNXOt+8SA8v6/siZ/pPP2P+cps1/5gtqP/mFNZ/+dUKv/6ayZ//s2TP//B5Z//9CPP//3eh///o3P///DR///9YP///2x////PP///6o"),
  padded 72 2048 7 86 (h6% "GtEAABhjAAAV80AAE40AABE6EAAPAugADO6MAAsCcgAJQnUAB7DcgAZOYIAFGlRABBLTwAM0/yACfTysAed62AFvbu0BEMxZAMdyT0CPjj4gZbL2UEblQYAwn1wYIM0xxBXDZQMOMxXUiRwedgW/JP7DkIAgsiyPy+FN2gHExP1NFHJeZ5FBXCzPpMjj9VRmZRgrJ+rjVgVR1JM1tUtpsS8jFOISlbl08I1IPAbjdJ6dWxlPiCQ8F9jLCdvzmx/t/Dg9XP7jrON/r66DP+o55x/6WNav/pj81/+rGkv/7Onx//vusv//LkB//9gtP//44V///stP///M9///9uP///3V////PP///6g"),
  padded 72 2048 5 88 (h6% "hqgAAHnKAABtBAAAYI4AAFSYQABJSuAAPsWgADUgcAAsaqAAJKt8AB3iqQAYCP2AExGqgA7rfEALgjDgCL/GwAaNrlgE1c74A4NVewKDSJ+BxOS8QTnEd4DV3zUgj2dZUF6Sr6g9VnawJx8L6hiJV3CPIioGiS3+4YV6HxyjNw/umdt+EVUOdG1al4he+1OvT0otlg0BmIPXoo0HBx3G2SBwu5Cn7AHXFXl28WMSGnrvQ28+TFggn3JY5C/Tfea38oHeg/wPajX+5NgU/7O2qn/sUT+/+yXE3/7cEw//vsd3//Ivq//9O/3//3pU///oNX//+/k///9Tn///3+////fH///86////pX///9O////pw"),
  padded 72 2048 6 91 (h6% "VGwAAEvtAABDlYAAO4XAADPaIAAsqkAAJgfIAB//HAAal0QAFdIkABGs8oAOIODACyPjgAipjBAGo+UgBQRBwAO79SACvOmkAfoTXAFnvSgA+7L3wK1N01B1Z9AYTj6NODNKp+QhEc9oFPgLCw0TiYlIBSDmhNabYILfHDoRrVH8vPbPzyaLux+fTfIkwireiTGXQ4TI7HecadaawKTzdlNvAcxOH5rtHJ3NeUsS+z2wWhMfOmkVj8Aj5KfsDnYL+f2z8f5Blg7/g3Htf96mqT/3cvsf/eewr/+CwIf/5DEL//olef/+1cb//8gCf//2Er///lGf//+27///8bf///wT///+df///0b///+k"),
  padded 72 2048 6 94 (h6% "aYgAAF5lAABTjgAASSyAAD9h4AA2SGAALfM4ACZujAAfv7YAGeWrABTZu4AQkI5ADPsqoAoIGDAHpHRIBbzvnAQ+pqgDF80yAjgppgGRYZyBFxwlwL8A9bCAnK5QVTLDjDeEzIojleOVFm80mo3pSVLIfDBfpRdoKMMBjUuJvy/j9P/aPXSQMMI9UBa+s6vfL5HXuFPPbKtLAlaw9w2Lf5eOwdANwOzulL/5ednG1r3ks/gfTPXtL8Z7SrfuJS8j+qctof51Mbb/koUyf+LeLr/4k5Yf/jFHT/+Umyf/6E1z//sKyf//BOb//9Eaf//3tr///pef///Bj///8xf///wr///+bf///0D///+h"),
  padded 72 2048 6 97 (h6% "g74AAHUwAABnJwAAWdPAAE1c4ABB33AAN284AC4XFAAl2R4AHq+uABiOdAATY8UADxoL4AuZNgAIyA3oBo1r0ATRMGwDfQNkAnzTpwG/Hg7BNQHPgNIswLCMqmBgXKAlWDwAgSYmPDJ+F/eHkY7HPbTI9vMQRVm/+8MkkLnh0Tj1rQjqDwSUoP9EUjTpuSzbC1XYKia0TN1NNZbGTt4riG7redObAkbv9qmpel8eU74VSDGfXg4478xJDefwCzgr+0Arqf6jdz7/n/Hvf+aZA7/5kSMf/nF+r/+kFPf/69ej//vO7f//LO7//9jHf//5Fr///tIf///KT///9Df///xD///+Zf///zr///+e"),
  padded 72 2048 7 101 (h6% "Uf8AAEiIgAA/fYAANvpAAC8UIAAn2tgAIVf8ABuPRAAWfyQAEiFZgA5rxgALUU5gCMLMoAav91AFCDRUA7tM/gK5/JYB9lbzgWQIPQD4cZMgqqh+UHNf4ihMwXT4Mj4zKiBbU6gUgAe7DMcKQAfV0NEEujEIUs6H5gGj65cw8aHyuIj1Q8BMgOa5qiP8J5boAeNMTAtPNoah/oNtUWXByGXR/Ot4g/x4oGNzvW1RUd8g/GXPttZDR+jGmVP44J0F/eSNuP9mTON/1eZBv/TvOB/9NwJv/1SIJ//YsTP/926t//46ov//p1V//++Zv//9HZ///4EP///ot///+ov///4l////Lv///5o"),
  padded 72 2048 7 104 (h6% "ZewAAFmpgABOC4AAQzKAADk2kAAwJ1AAKAzsACDoPgAas5MAFWO6gBDpFIANMMkgCiX7wAey67gFwfG4BD5QvgMU1EcCNDs7gY1ytAETpv1gvDMZsH53ssBToj80Nmwj4CLYL6kV8y7TjZq3rchL5lwE+pcxIvDZAuG1x0cc+rPvzo1zpXlOrH5JqylliddfwL6sgWi+Np3A2yN3DH9FzF97Iu0Lsst5Oyk/vabUep81puXPvgKRl+stiyP5pwyt/iIr9P94r2V/2yloP/ZgfR/9l8Iv/2y1l//ecRP/+Lrh//6Blv//tZ9///JNv//9l5///5Tv///rp///+uP///4l////Kv///5c"),
  padded 72 2048 7 107 (h6% "flQAAG6EgABfqQAAUeYgAEVU4AA6BAgAL/ioACcu0AAfmsoAGSpuABPGqkAPVRbAC7l44AjXI8gGkiSQBNAvOgN5SbECeDWzgbqgaoExIS8AzxKzIIpSFuBa7q0kOtOfGCVyoyUXdOGMjnUoz0jE6JjlPB/lcxOGnPnHsuIhA73EtpHmACtQznMNLCh8+lfTyrcstMN/ZrPZTLOASLOx0B6kpO6FFy95ywn/vdvtjp9ImfqvxIrkx+1ZxeP6WVMh/lkn+P+I+vt/38tzP/ejbN/9685P/4GS1//jXtv/+dXJ//69nP//waJ///SPP//9/N///6VP///t9///+xv///4l////JP///5Q"),
  padded 72 2048 8 111 (h6% "Ti2AAEQDgAA6imAAMdWgACnx8AAi5TQAHK9EABdKfAASrKIADsfQwAuLfqAI5YCgBsL7eAURNyQDvk1GArms6AH0c00BYZytQPYSJ6Com5sAcbzqmEuF6LwxW2YMH764AxQXtRKMg9Ejx6vWuuSgwosyv5ID+Zte9Jjs4qMqhmV6TEspC9ypdNF+VpFV/0wiZ8vGczfUq2SJYIHEjAmu6dWvL3f0GBa9KL79Hwaazu+tCON35UMCU/epzGX9fS0c/0U+aX/LwFG/8fKxH/xfs4//Gpy3/8nW6//zz0n//WQI//94V3//5eQ///s6H///KI///9lX///36////aX///8O////jw")]
def p512x112 : Grid := ⟨131, 55, 80, 84, 8, 125, 512, 16200, 10000⟩
theorem ok512x112 : p512x112.block v512 512 72 112 33 g512x112 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x145 : List ℕ := [
  padded 72 4096 7 114 (h6% "wPcAAKbygACO48AAePNgAGU4IABTuFAARGrQADc5pgAsBBUAIqFHgBri+8AUmAlgD46xYAuWk1AIgjjsBigybgRjxjwDFT9ygiHqhwFz0vXA+VUJ4KSVrfhq7588RGIawCsJqekaqGzIkEB4RUnAsj0lwxAUo1ovzUnr1X6FFccGgpquDNdU+XeLLhXlRNix7bdNFhBjRt1Iw9uRbQjJ1wDkgPEzcFp6zg/fvjqO9R9qCOFPz/P6V/EbseP7ipNx/rZgJP+kVgd/538TP/m3C1/+dNOP/6NCt//rQIv/+5XZ//8bxP//1Ep///gHP//+lp///72v///xV///+2v///4Z////GP///40"),
  padded 72 4096 8 118 (h6% "ducAAGZMgABXEIAASUcQADz4gAAyIwAAKLt8ACCvJQAZ5SeAFEBWgA+g5eAL5f5ACO8fyAadRSwE079CA3jInwJ11igBt61RgS5LXUDMqgDQiG2DwFmHMdg51QmKJMVkPxcDIcIOLOhoiJhuqoUhj1lzBB6HEb8Esfj+/SU6j16zDE9/yV0rgGGXV4HFSAyN5+lmoftNq3hQcSnMrEpS7RNajXk1Bi+9oQnynzJA/i+8WgyX6nQ98/lckzX+BjiU/27Q0H/X3pS/9VZM3/1IF4//Vh03/9hfS//3MAX//iLO//+gKn//7bq///ysn///aC///+NX///5Q////cH///8I////iQ"),
  padded 72 4096 8 122 (h6% "kh2AAH0DQABpzIAAWIogAEk/QAA74ggAMF3EACaU0wAeYuYAF59DQBIe66ANtojACjwReAeIE7QFdqEMA+fgjALATqMB6LipAU4DfiDgzT7QlPj+2GExaOA+bG7kJ3daqBiP15sPDDopCRNz3AVj2CqjJwjBEdD9B7UIBWCsk80EM1GemDCsfZrTF/TcHOzA1VF2t+hL64F96T3QZ7D67ox8R3nFaMe91pqfX0V94E/DCJ2n7LIzM/oWZsn+QDNe/4A5un/c5Ka/9rpaH/2mgI//bgt3/94ok//4hOH//m1A//+vjX//8Lo///04n///f+///+b3///5s////cX///8C////hQ"),
  padded 72 4096 8 126 (h6% "s0uAAJiLgACAXwAAatFAAFfb6ABHaWAAOVcIAC14QQAjmVcAG4JhABT566APx03AC7SPgAiP2BQGLGL+BGMErwMSTRcCHlt0gXB37GD2hy+gompQGGlZv6RDRtm+KkutixotdhoP83iWSZH3MQWniyhDSnMuGeMXXdERDr4AmDQehlO2QsgtdcoTWGTjnSzyEaK2zPXs44o+kknT8KyC7+9NCXpMVbY+CFK5X1c6f0/JJyu37rxVE/q+U0n+dD9Y/4/AK3/hV/Q/9/Ozn/35DA//gtTX/+Mm6//5qSH//qyq//+8kn//8z8///2tn///k4///+nn///6C////cX///78////gQ"),
  padded 72 4096 9 130 (h6% "bbEAAFzOgABNqRAAQED4ADSL6AAqdmIAIeV0ABq4rIAUzAjAD/nBQAwb6/AJDdxwBq04LATauwwDeq/ZAnUkCQG14eVBLD5SYMrHgFCG4Q9AWFh2nDj6PRQkLjTjFp6ogY3scXgIcGbDhQl2G1L2CiYRtwd35PqVjDSNAoT2TkUnOyrhJWDXM3cU7Gh/32aQoTbTcIBY9clCmIDroUu9eJ0kWr1krRtfGwqWz7O4zHfnWuZL+EmsQf2qZyr/UUpCf869fz/yoHNf/IKZz/8gUAf/yl6r//O2jf/9UNT//3Egf//jwD//+qxf//8HD///0cf///Yj///9Kf///uL///97"),
  padded 72 4096 9 134 (h6% "hgUAAHDBoABd0kAATS6IAD7BbAAyavYAKALpAB9bPAAYQozAEoZkIA31KiAKX74gB5qoWAV+5R4D6lFkAr/E1gHm6aABS+NOIN7VsgCTWwloX/YHYD2JVwgm2yf1GCiRuY7KVLcI6sS+JUt/m7MY5ZnByQQtHQOnRrKRebyfUGqVs6viul4XqTEN7JzsBianW5VDehbCkc0xQbbtMmt+eThN4r2e5DlfMDUfD7ssH2fp5DnL+R88Gf3uLsL/ZgWuf9TX87/0WoBf/PqZ7/8/g9f/0iA7//WNYf/9uxj//4fif//oXL//+42f//8vT///2Gf///cT///9Pf///t7///94"),
  padded 72 4096 9 138 (h6% "o0fAAIicAABxB0AAXHQYAEq9yAA7syoALxoEACSyVwAcOXXAFWzDABAMANAL2x9gCKOENAY00MQEZTTzAxFg8gIcLEUBbghyAPRUfgCgo1MgaAOMSEJTInoppbBmGcC2Vg+urXrJZ9gDJY6KCBM8CzNZ2weldQyspRiV4ykmUoW2BazdxM8YGyc5DM9TW0a9EDP7gy7/mdDlwvzuqdcmeciN1j3UpuyfQ5/Fr8H2M3fsMAaT+d9Jpf4qvFb/eGw0f9o5pD/13b7f/WMLD/9afwf/2Moj//cfUf/+FTj//5sQf//sOT///Ekf//9Qb///3cf///fT///9Tf///tr///90"),
  padded 72 4096 8 142 (h6% "AY1EgAFKg8ABD+pgAN0mAACxwHgAjSgIAG637gBVwPoAQZEYgDF59UAk1lHgGw4DgBOYlEAN/qP0Cdoy7AbWDfAErJT9AyYWkgIW8p7BXa+18OEi+fCOwQ3cWSUWrDbTJbEhNYttE9CT40ul11dmv01ZE9pP4iIrYXztNIiuFKkylK9bp0ELMRQFlVoADccto8pDJxe1F6uoz+Od4BXyPPSerNt8DRpMPqsNyN+QXGYP3I3DR/UZysv8wjsl/xGt4v+9/ax/7mWPv/t829/+4+fv/70XZ//w8JP//MQp//9Wov//3vJ///nLP//+19///8RP///w1///+rP///2p///+4P///3E"),
  padded 72 4096 9 147 (h6% "8PaAAMda4ACjFcAAg+HQAGllBABTNmoAQOPQADH3CoAl+pJAHH1uoBUWOrAPZUWQCxXYjAfeuRgFggfIA8yg6gKVJUPBus4xYSQr9uC95qJYeZNPoEypOQwvnHjtHR/1yBGMvhQKawshxhgP+7ODaWZZ/zzRaR6fqD6ek8CCVqDtsC7CWTBY9O2/LS6uz8blt/CTlAyTadezTRrxVFkTesw4aj40es2fZeV9L83USNfwKYhL+yiJPf6RjLb/l13gf+Mwdz/4XKwf/g29z/+GLif/43pL//md+f/+oxj//7j6f//yL7///Wdf//+Cj///5bf///jb///9Xf///s7///9s"),
  padded 72 4096 8 151 (h6% "Ake+AAHgPMABhqQgAToY4AD5kdAAw+cQAJfggAB0Qq4AV9n3gEGDlEAwNDmgIvxzwBkK39gRrJAIDEv2ighuuyUFstufA8tt2gJ9S5Dhm969YQY0gCCkbN+oZZCoND3My3QlC8bOleGK/8y8mmanTv3j5CK4akpPCMPBRa3DtrE+rkpfVoZgsrkY4tq3MjpN8VnEVzerGgu1njvJ5RIy/PaBBdZ8ve79PunhT9+l+RYP476fx/dpk6v9edMV/0iTyP/NyqB/8sSBv/yl4Z//L26P/89zx//1Mrv//bTJ//+JCv//6O5///umv///Kh///9Ev///yZ///+rP///2R///+0P///2g"),
  padded 72 4096 9 156 (h6% "AWCMgAEgamAA6UigALqBoACTV4QAcv20AFih1gBDc8IAMqwLQCWRE4AbepQgE9OzkA4bzjAJ5itwBtjd3ASrDzMDIvRGwhOcqwFax4pg3tvaWI0XXVRX/pKGNhAx4yC5Xq2ThDGEC3ha4malCdyzy5ewGiNeJdUwS4bepwSj01qQaiGwjJP+mcAe8a2GeNfHCqaLq6Mq0nHdt8eS86gaE3ur5mk+hfG0X4KmmK/Xp/q382kgW/wyI1n+42rI/6+wan/qJRM/+kYW3/6O1C//psu3/+tbQ//7btH//wkM///OMX//9lw///4sn///pE///+rX///5c////VX///7A////Yw"),
  padded 72 4096 9 161 (h6% "AakwQAFZ48ABFjAgAN0jYACtsrQAhsb6AGdHnwBOJC6AOlvbwCsDDyAfRv5AFm9zcA/fBuALEhpGB5zp2QUpBVKDcnpTgkTtG6F4zjow8M1miJecjeBeCxn+OXkEYCKbbk0UiPbkDAJ1S0bsm/fz79754jVYabE4//sQqyJv61x20PgxZ5eEGiBEMq2vmLD3G8dEi6obzDngdAVS9LQ2W3wPkCu+qeGgX481sq/b5+O39M0y8/yivl3/Bcjq/7nMqn/tAf8/+w2TH/7C7q//s9UX/+55o//8JQX//zCe///WWX//9/K///523///sK///+yn///5m////U3///64////Xg"),
  padded 72 4096 9 166 (h6% "Af9gAAGdrQABStRwAQV9gADMOBAAnYxUAHgIHABaSg4AQwoSQDEfOuAjgyPAGVMh+BHPnzwMWg0yCHHf2wWw9EEDx7vOgnlybeGYkrQhA6k28KKYWDxkURmSPPw4eySIww4Vkg67zI3qqQc0ZtYkFAUY4kcjxMFBjxL2ryexmV5Ovi2yOq6KWnxSO03WtiLXK/ZL87Cfy5XjAQKe9ayYrXxrSpw+yr4EX5qehC/fvdTn9gyEQ/0HE6X/JDX4/8Kxb3/vgp2/+7rUn/7v5i//vwMn//EiA//8v1H//1Hq///dKn//+UO///6z3///us///+4X///5u////UH///6w////WQ"),
  padded 72 4096 10 171 (h6% "ATMKQAD2/EAAxGewAJpbDAB326oAW+8OAEWi/gA0E9jAJnE+YBwBAeAUIJDoDkUKRAn6RnoG4RrsBK0dWIMiJiMCEcUyQVjQ6WDdKqgQi8kD7FcOmVI1bR85IE9omxNB94ULUGQQpo2yWeO+YA1yHBqQaSxq5vylAckxWYzeRzANZrZZg422zWpxBAb+DCmTnan8AdtikmrysnaIe0nrsL5gEVzfdHhWT9KEplfxnEyD+5Ypqf6wdyb/n6SEf+VHRL/42rqf/ikLr/+LdHf/5FNL//m0cf/+oVb//7cLf//xcj///S6f//9zL///4Yf///eT///84f///pr///9T"),
  padded 72 4096 9 176 (h6% "At9igAJMPcAB0SOAAWt7MAEYopQA1gT6AKEt7gB313oAV/PhAD+zG0AthIswIBWb6BZN/tQPSkWeClWF9AbinQkEhYoKwu02sIHd5jNRLGgngLoXBdhxmkkcRFmaoSiI2kGXsuLLjamwo6fFCaaEXCAskmpIb7VSS7P2tvCPZmHXhPszy2rOmylfDG4fhpSXScvMy7yE6HHnnZxs92la9H0N968/BHaln654Qc/mWhMn+C2hC/2wv9H/Vy7c/9F0L3/zoAA//NUXn/84e+//0OTn//VYS//9saH//4W6///nq3//+0Y///8Pn///ya////AH///5y////SX///6c////Tw"),
  padded 72 4096 10 182 (h6% "AbejYAFdsqABEvQQANWj0ACkANwAfFrkAF0c7YBE1RfAMjls4CQqFAAZsUHQEgFg4Axx7KwIe3ZvBbM+vgPGu3+Cd03b4ZZWlQEBxFogoSfEgGNMXlY8TYcVJBjRfxVNDHyMZNbMBxy7znQGzFKSP/h/FT3IhRqtOQsyXViyUDHDt+baRGov7b0t4vcgoiSLq74GdeD2Kc702FlNfBe7fD6q2/9fjtY1D9uHCPf0l2nb/Ipo7f78AYr/tjEwf+vEXT/6pt2f/qORT/+qw8f/6/2T//t/xf//B+j//8zWf//11b///gPf//+Yz///53f///hL///84f///or///9J"),
  padded 72 4096 9 187 (h6% "BBh0QAM9TWACiGDAAfTwyAF+XaABIEWCANaciwCdvMAAcm7cgFHsrAA53huQKFJJYBu10UQSx3+oDIxq/ghEPhiFXkfiA2+wLSIrA4/BWSNcINOLmwx/zwSCTB8hAiyzVcqZ4tKsTsmBkShVz1cUo1piCoyLEJliZgDAvlTaZGUnaog1PhA0m8dYLQ5hIecHZFQU28b1/ZnrnJkk+OXGoH2XUwe/NJOj377OCI/ruOXX+eLfW/43H+n/fwrg/9zZ+H/2wzC//amgH/9udS//3gaX//hmS//+Xyn//6pc///u/3///Kc///9NH///0w////EH///5s////QX///6I////RA"),
  padded 72 4096 10 193 (h6% "AnAbIAHq4sABfaCQASUs0ADegQwApso5AHt1iIBaOEjAQRM4gC5SCzAgh99wFomGAA9mYaoKYJeGBuUlXgSEUOfC6r7mgdthEaEqTlrguIRKUHCBcvZDoA4dKBOUohdrkqUNf9ADh607a+RPAS0SY0Nd9U6l0dq1GPNQYPAHGjNc9p5a9iUc7ghv4Oc/r267uDgDzeXXBnb2szTPfMcu4b7pzWVfpL5M7+Lq6bf3AXF7/U24Uf83pnz/x8Xcf/DDO7/8BLPf/v+Pr//B+1f/8Zqj//zL/f//USz//9w0f//44z///pXf//+x7///6zf///ir///8zf///nj///8+"),
  padded 72 4096 11 199 (h6% "AXKAcAEhydgA4AYQAKsg7gCBJB0AYEECgEbXcgAzeRrAJOpFMBogTNASPmasDJE/fgiJ8EEFuLZNg8fFsgJ2dMphlOm9AQBe/+igBDvoYnVJQju5UTsjt+UVFRBbLYxAP95HB2wxY/rHbBI5ZYZJOkrW4qtsBW9ccY6PsVMRhRoPCuTNpJkvdxWhcyum9P7J3vCqgPQEGiZ7w0GpvopAA1+CorwP1xsMF/MKWHP8A7dV/s/cCP+oOcp/54G3P/lmc5/+SQZP/5IwR//ll7P/+ed1//6mmP//trJ///EIP//9BR///2Xv///dd///9jv///xd///+Xv///zc"),
  padded 72 4096 11 205 (h6% "Abcy4AFVmPgBBpa8AMd0IgCVqWwAbunmAFEqR4A6oyIAKdAWkB1scFAUbedMDf43cAl0KUIGTIvthCOCgYKuZ7phtm/rIRQZbDirahb8aOuy+j9Rj5Alrdt1FhzAiszM3fFnT5Ri5B8HXfpLN6NtQtyOAK9zT31eS09RMiefmlpsIiCtzF+15yYzmAutryX54Zl+YPUKCQB8JUGMvq3hRt+PNsUP22nmt/R4exP8eW2Z/vR4jv+zOuB/6rMFv/pLDF/+hpRv/6Ifd//pjSP/+tit//7dfv//wpx///N9P//9f9///3xP///hJ///9rv///xd///+Vv///zE"),
  padded 72 4096 11 211 (h6% "Agc8kAGRmSABMvtwAOfccACs/xUAf3sZAFzCeEBCohsALz62wCEOyiAW0qYkD4tg9gpxa78G62AQBIVwKALpvwRh2cPP8SjBO5i3RV00b5mPSkMCfZwnrfJ6lyzKCs1ad/ZHl8VYtEMPldJc0QDxS0T4XrNgpXRgFijssvQqVNrFI2Pt8ijIxzXXqRuz/kB55BPs1vX8kGN8f2tcvs50Bh+ao/XP30115/XA63P84lwV/xTnVP+86ud/7X4VP/sRz5/+u8Wv/6/Ot//s7jP/+6VR//8Lxv//zJd///WIv//95R///46P///kF///9xP///xd///+Tv///ys"),
  padded 72 4096 10 217 (h6% "BMnBIAOuwIACzJiQAhowTAGPSJIBJJBxANOsHQCXMLIAapckIEoo+HAy6RaIInrRRBcI3IIPLX0sCdzYloZR6TdD/k7SwnzzLaGHUQ247RDnZI2iDzpTdVjFMIN6QZvTZHIPwKOaqM4TRSTcjNyCpxzorW5yT4TDqTrPZ3PO4bY1QzDcLHFzDolZcIdz4DC7zMvYGe28ZAb5pYpRfdjAJj9KJFHfxakSL+3R9/f6gLeD/mONof+K+hz/3+Wef/d/AD/90/Af/3c9b//fqKf/+Keb//5l/f//qf7//+59f//8cj///zsf///M7///7qf///ir///8if///kr///8m"),
  padded 72 4096 11 224 (h6% "AtF7YAIn0gABoRn0ATeAUgDlzdQAp28fAHh05MBVjYWgO/nIICl+USAcU1DQExOnpgysf3EITg/NhV4C6ANrthGiJmNLEVUe4YjQfZVwfatFLkq1oGwrz9KGmVlSfQ55WuRIKJ5I1Iqo6hJ/c1wFW6gfDLr1TMZjg23StHd+mRtsE+buOFuil1KgIOu/fmk16I2OMveuaSd9HzPXPwekKV+uhBUP5gEtp/fxvev9k+Ut/0tG+P/NAvh/8hdHv/xWFx//EccP/8W8p//yTBP//Odt//9T+P//3AV///iqP//+fh///6mv///oR///93v///xJ///+OP///x8"),
  padded 72 4096 12 231 (h6% "Aaf7SAFCeQQA8mHIALQAHACEC2cAX6osQERvh8AwVOIAIbEGMBctm6QPu+oUComklAb2SnoEiX7vwuqPxyHZQbhRJ937OLZqnehu66vKQoXZpydanQ0W9/OmjTpnWOeFCsDEOH6CUlcLVJVINjHcsc4ZIl9NDgsykoXd2pcNh63dA27HLGkU66/neD3iWvcy9Ugg/Xw3u1k+ss/iH5BNh+/bjgt39G/9a/xv06H+7z+k/7D0e3/p0uW/+fwO3/5spu//miBX/+c4+//6NEX//rJ6//+363//8PU///zsn///W6///9nH///00///+8n///4c////Fg"),
  padded 72 4096 10 237 (h6% "B8P74AXfo9AEY+XAAz37IAJdcxgBtC8MATZIv4DZ5/kAlw0pgGdWT3BFwldwLnZh/B6HXRATyX2sDKZfbwf58TDE9eBlIwrnulHXOm+hGTbWIKWPf6hgLP7RNyOzoR81WvsRcaguiaIQ7cVCHVwy1rXL8YRBXG7NbRvCa7kduLgICsyc7uJCTthUTaeTI6fj2NlFRfJCCwD7S/oIfm6Po799u8rf1uZAr/NngDf8QTCT/uut2f+y6Rr/6zS5f/qVfT/+o8Ef/6vD7//sZrf/+53D//8Oaf//zab///Wmf//9y7///3bf///Vb///7yf///hL///8Qf///iT///8S"),
  padded 72 4096 10 244 (h6% "CRaPwAbV9EAFFLbwA7sweAK04oAB8GCpAV8gGgD1NUkAqQcmgHL94sBNMl44MyIQqCFp/gIVijKyDbJXPoiXNdFFUI00wz4/TyHzxITxKMhXNK3kSuhkjDgBOWNuLSBXivLSAOpQiedOZQVi3Swy5dySkYsb3BjQdKZVbQfzWziVKm9dKOqqDu+ZgjecO43z3E81WfOKMRj7wjBZfpfygT+Lzdhf24p+z/Tjfpf8tuI7/w7y5f+9IDb/7g/rf/tam7/+1uuf/7iIz//vdaf//FFr//81zf//1eD///dGf//+GL///4Nf///XD///7yf///gj///8Kf///hb///8L"),
  padded 72 4096 12 252 (h6% "AqbsuAH71vQBd2BmARIg5ADFvkkAjN9+wGMYdSBE0ZhALyztkB/qt0wVTxFCDgmRkwkflIiF2YURw7MvhAJO+aYBa7nkONzVUKiERbDMTitBKS2V8HKaPRR4jukCYEheFNsko6TLKorVs7FgtaTmvSPkcWRtziy01uPjG5GrMG5Gqdi3V92/28FVek3pKxcO9+AbNX0twDM/C3hbH69ar0/mHbm39+xE2/2NTfX/R7Yo/8t6e3/xgoy//CKHH/8BIs//wLD3//DaO//8gyH//zok///Vr3//9y0///4nX///la///+NX///2A///+73///38////Aw"),
  padded 72 4096 12 259 (h6% "Axcw2AJMijwBsJzeATorcwDhXZCAn6hBQG+vLyBNIW7ANJSkyCNgrdwXfWw6D2PS5AnyzNMGWDkKw/3mtGJ6RdPBhGAC2OqdHbyL1eR4Uj4aji+88k6bWpKNj3oCMyimPeckxtEyopuexL1ojG2YwLihI2YHQY81iZrdW93cAY5mX6JHZL44q8Zu1GnrItXm+J1wYn1zAsS/JBy9X7fgD8/o+j9n+Nr0e/3YtCX/XsfW/9JOzH/zds0//Ky3H/8l8S//yiFn//MuC//9ECH//1oY///cmn//+Jo///5uH///om///+VH///2M///+7H///3w///+/A"),
  padded 72 4096 12 267 (h6% "A5ejqAKoUlgB8VE8AWcphQEANvUAtIIEAH2SfgBWPmawOnhfeCcgDhgZ1kfuENYcRgrTRBgG3gb3BExPAkKnbIAxnerLSPjNssyTkwSWVmJpCjHpo4cceTBAEAqovkjtxi406XbskqwM4gVwLF3+xC60UWeQhsQ2NC5Z3CYgDK6EQyOncM35a8st7R3s9Nc0+UuAtH2ySso/On0T37+Qs+/ri0jH+a+9A/4bgu3/cxjc/9hJM3/1Kg+//SQ6X/9FlU//0jJX//UoI//9hy3//3Tq///iX3//+ce///6oH///rK///+bH///2S///+6H///3i///+9A"),
  padded 72 4096 11 274 (h6% "CFZjsAYiQQAEdYUUAzPYRgJFnVwBl34BgRnpTMDAjWaAgdPjMFZmXpg4vxJYJMd1vheFl5UO19YNiT3d+MWtaOpDcP4Jsg7z8Ok3DWpctToewmg89vA7NFcEITcrutJp+9ZqF3w75XhoDlrvPqjdjxXgANIX4FNtr2+mONX0GZ1BH4vO+E7BN588W8PdS9Qt89iJbPvYwkl+nc3+P40TZJ/btsrv9Nyo9/yt+mv/CiaF/7sWnv/tTTh/+xgvv/7B1d//sj8v/+2wV//72Fv//xcR///Oav//9YZ///2vv///ad///8/P///sp///9xv///up///92v///u0"),
  padded 72 4096 13 283 (h6% "AmmhJAHD5NoBRrTmAOlaJwCkonbAcraP4E7tA6A1nRs4I/O/XBfL62YPi5jNCgWPaoZgIZLEAJBOQnqjdFGD5v3Q6fZX7ItC/HxR0JbSL3K0ZxsrcPFPXZKk6JXMuWS9qKOSlrCLFWX6MPC/a6FqZWOq9zU7g+ebuZ+U7lYGYHddki8bw1+1seneIcT4GpkTfT/KID8Qo7xfsLCQL+ZnwGf39mqr/Yvbnf9Fw9b/ym44f/ERFz/7+GHf/vLVT/+8LOf/74Nj//wjEf//IJ7//886f//1nL///cjf//9/b///3bf///Rb///7Jf///br///7j"),
  padded 72 4096 13 291 (h6% "Asm5OAIHVioBdWcIAQk9CoC6GjvAgPWoIFg973A7nW4wJ8JkGBosqXwRAc6pCufmSwbmyggET1cRwqfwqpGdgKWQ+CyC4JMCXDxV9goiMaAql5xKpbgP7qzmCN2pKITgh+z6p0PHkW2w0lzC7urcZvRLlDXqBZqcA+iijnTp1odqHDJbyFc0+evJSHT404B8fYOXKT8o1qlfuRcwT+k9bPf45Dmz/dd7gf9dFOL/0WTdf/MUQT/8iEnf/xmlD//GRMf/8gpr//y+1f//RJr//9cvf//3Sj///h6f//+PT///4Ef///Sj///7Gf///az///7b"),
  padded 72 4096 12 299 (h6% "Bm1dSASmtMwDU3CEAll/OwGjuy+BIURegMTbqgCERjvAV75HWDl0R/QlIhQKF6/CTA7pWvAJQ6l9ha4qaeNv9GUiDY8OeTXYAfi0VrL2Z6Ta1jrVCbYg/moDkkmV90oFqzX1bu+nWupeTmGMpkdQ0OlepG0g1om4lJvBXSQCBU7rsX5XmewFC9sev3Hy+tFO+4MGXH59nA8/gVcdH9eQZG/zcGeX/DT5k/7jO9H/rvr8/+mpJ3/6CY8//nYK3/+dy2//6GCX//qE2//+xaH//7um///xW3///Mm///84X///xI///+mn///2E///+z3///2m///+1A"),
  padded 72 4096 13 308 (h6% "A7K3iAKpX4oB5JFpAVRzkwDsRjVAofJmIG2c+VBJQQfIMFTVMB96ekgUPLFVDNdbgIgKy5vE+JDYwwhX7+HTeET5Fdok5KMJce5edVYRNgvqax6MRxBRD8geSWuBCtUkuR0ax2BN7Xx+3czJnQUsaeccBrcvyB+cjU8ADq2F4CeA4Y6D0UdABe81GPj6Gj59ffpSyD9S1gDfx4pNb+4SgFf6dgjb/lYiLf+Dyaz/3No7f/Zclj/9cP2f/1fcr//WTzf/9gXb//2yJf//fFD//+Nkf//51j///p7f//+mj///49f///Tj///69f///ZD///7L"),
  padded 72 4096 13 317 (h6% "BD66DAMJ5UwCJjT9AYB4ZAEJYJBAtOlAoHnKFxBQ9HiQNSCtKCJrUiQWAv1lDeUU14ioTnrFUwKgYztktPHvyNIxJUeI7KtKlCRiy0M9OEgG+p+tkP5Rnzo8CbE6hVVF7qJK1t5vsYOScoLMxtRPa0k6jTfHMXHczJRIzsdZcIeLLGzT1UfjefC5sDr6qeGGfi4J4b9k9drfzbgQD/AepKf7HrmL/orSHf+Tvkz/4Yh4f/ewvj/9zlXf/3CYL//coNf/95PT//4QQf//kaj//+gFf//6yj///s4f//+uz///5Pf///Tr///63f///YD///7C"),
  padded 72 4096 14 326 (h6% "Am6x6AG7UH0BN9q4gNi7vgCUycFgZOIRgEOMmkAsqRv4HSc6GhLJnswL88Rjh4F/nYSnH37i2NqIkbhBxyEGiGhQmpFB0lncdoQzmPcGnUSWzpBnzMhJFxO8hPsi0LKzTpeJcwLG/MU5sL9n6pShtk6d59wr1vNOhEsgd2/Y5BPKaIXN7IEF/vkQrcV9lwMRPy6qF9+6t5nv6aaWF/j6r6v92qlJ/1zJ9v/Q6N5/8tGoP/xspt//D56v/8Lz1//xBUv//HNd//8v9v//0c9///Xxv//9yp///3pv///ap///8uP///pt///9Yv///rc"),
  padded 72 4096 13 335 (h6% "BY+wJAPwGBACwVQJAeeMjwFM527A4IJ9IJWGX+BiVbGAP9ogbCjvGeYZ6BOmEC+UpQn7oM/GFAsug6dWK3IrGWNhRUwg6LxDh65roFAyPMqzd6HwCFFSu2q5KjoXerWGhO9C9Lk/cZEVcIbSwvCkbeEZQrjgd4LdQQ0bbvZ2dgedx8Wr3HOgNfNrqYT7pqXUfog8zb+ESuMf2E5pj/OY4jf8Orzr/uLBWf+uJHL/6TXkf/nZ5T/+ZNTf/5ghD//mpKf/+gUr//6i2f//sp7//+8Zf//8Oz///xQf//+6b///5kf///TD///6pf///V7///6w"),
  padded 72 4096 14 345 (h6% "AyxqdgI8J+ABjih/gRG9UYC56JCgfLSLoFKcthg2Csh0IugxRhZC8fsOBDO/iLZtT8VYwjCDPUlM8fASshklA9dsquuZFmJ58VI4DZiNH4d/1JGICSFJo899NT5+x5LS5jTZgYZBNsvA8Ldqyk6Ct4t2XJyxQ7uOuzTvl4XsyfvTEyOp79LhvvpOLUx+CqAWv1esUJ/I4IXP7mgo5/qIO0v+WLzx/4OX6P/cfZd/9irNP/1ced//UHzP/9Pk1//1SYP//Xw1//9trv//35l///jiv//+Yl///5bP///fN///81P///pN///9Qv///qY"),
  padded 72 4096 11 354 (h6% "HOdxsBQ/NzAOA6BkCZVakAZ5S48EUcp4Atir+sHaK9vBMK7pAMFOU5h5Fv14SuQCyC27Fg0bkmf1kGokOImmgXblmoucAzbhbwHSZWuRBUWUJpC1othPRqSgqvnQ0dcQ4QIMQ5W4lna3INthFv0JwPPwnud05ph2ocwHPH8hkF63nEvvilyA19bM9rPx54bN+0reCP53bS5/g15aP9l4kl/0aWMP/Jyyx/8JxNv/vC5Z/+3lkv/7UkB//tSQP/+3oN//7xXP//wqx///Jqv//8/p///00v///Qd///8Fv///mt///9Gv///pl///9OP///p1///9Ov///p0"),
  padded 72 4096 13 364 (h6% "CDaV2AW477YD8Is2Aq3+z4HM8AiBMetgQMiGsSCBzmO4UvmyiDRfisogpA3GFBYcnQw0eobHUrDZZFbKeQKKCKEBd8IGXNaaZzx5H46DQ5RHGyVJPqNUWiL/Kv7IEaXh7mXbHlabIaOiI6Ta2p/acVVIQ7pRePud15HOjzJw/pe1Hdfz5U/nZfazpEb81dkkfvLZpD+oyVIf5HVt7/eH8tf9d2TL/0Nj2f/KvSj/8Wihf/wgMr//AQVf/8CU7//wvwf//HML//8yif//0mz///XOf//9kL///1If///Dr///5rf///Q7///6Qf///ST///6T"),
  padded 72 4096 14 375 (h6% "BKgIXAM6Ge8CNbWPAX6+ywD/0TRAqOPvwG4geThG6x9kLRmObBxSYE8Rj/7qCsEH5waAq12j4gju8ko8GRlVgJJQxIkbHm/D87w+0kDzIumCK5Mwqthqb/8ipZ6+5rL/XCY9laRaQtSqqbtup7a+uS8vLh1fYAYvAcykx6Hiwkvd43BV8+evdvvOxuZ+lKAfv4fo05/ZSnWP89cll/xH2/v+5Kmd/64LiP/o+tl/+boVP/5X2Z//k4Xv/+Unx//5krv//oJ9//+p6P//7Nd///uoP//+7Z///69v///il///80v///n9///9DP///og"),
  padded 72 4096 14 385 (h6% "BUVjPgOiK/4CeZdeAapm2cEbfhsgui34wHjEhbBNXmIgMPMmPh6VdS0S3tJWi39+dEbrOlxkHKba8mnt3FlmV4XszVMVeHRFIiFBFneIJAf+OxO7b06KsemjFb1wiDsNXZtBm+buRNdoBT5v1CElOa0SHR2S9W+vFnVvZ6n4CVvg+fbJ9Q5ohvw58iB+upyHv5UGkZ/dsyeP9UhAp/y9M2v/COYR/7jn6P/sIvZ/+p2jP/6V3V//o9yv/+lP1//6l7v//sAZ//+34P//795///xHP///C9///7Rv///jF///8yv///nZ///8+P///n4"),
  padded 72 4096 14 396 (h6% "BfPfKgQU5IMCw/p/Adn1WwE5dhVgzMov0IQnLaBUOpk4NQUXlCD19tQUPIp8DEU6kEdZL8kEWMX8goo9kjF3Z81k1i0veHjHjOpDV8nOJSNThpRD2LNK8lGINds/1msa4tDhoeirONoE9Zlw8PDyOiO0TZ3DR7KPKbI4d7Fzb7vj0VzV9hv94vybZRF+3PLsP6DP/d/ho4Rv9pAVV/0k0Iv/KLXJ/8JirP/u4Dx/+2H4P/7LEB//scwv/+zWJ//7c8P//vO9///DgP//8l5///zJP///JB///7gv///jV///8vv///m1///85P///nM"),
  padded 72 4096 14 407 (h6% "BrYWAAST1gQDFc5SAg32WYFaCbjA4OYx8JBh16BbjbBgOVbljCN34/sVqz/ujRNSX0fLGlaElq7wAqtP9JGIw+oE3yC3bH1P4UFFmJEwpjyv6NTKfiZrMYIfBfhSDmMn/gChp7JeRtyFqchyABoJupP6ax3wvSdPO6/Bd7hoDxPmcZTh9xOoBPz0ZO1+/CAOP6tznB/lLGQv97SPN/2At/v/RMN1/8qybv/xQ5R//Awlv/746V//vb0v/+/W9//8Liv//x85///NOv//9HJ///00P///N5///7sP///jZ///8sP///mN///8zv///mg"),
  padded 72 4096 15 419 (h6% "A8Y/BQKPk/kBt4qfgSMuzwC+lKoAeznZsE60niQxp73IHvF+URMLzZsLlFZ2xvQzGEQgFgiiavZTgWZyLjTNJJEAdA3EGEDqcuIj6h8FU6jxBSqnLL2Ft4JImwo5fkWaTH5Q1p14KW9zRpK5gCGonX60qc8NlmEHpjDM+99pWAH0bQbe+/q5X36ih3i/jBu6n9p9t2/0KSLn/FvD6/7o0AH/rqis/+j3Dn/5qkc//k9HH/+QEM//4/K3//kwi//+ZW3//6HG///qp3//+xO///7FX///o4///96H///xo///+UH///yy///+XA"),
  padded 72 4096 15 430 (h6% "BD0K1QLcUbmB6G3IQUHjB6DRlnFghtHvuFWsM1A1x0/2IViWtBRsnLaMW3pjB2LHucRcejaCi2PiYXePtCzWBPASeJNxdEMtoFilBpMIlDIKyaroAC711ZGUkxfjlSWgYsL02UVwyXCV0AG5+aLfHbBrcS8heoi3rfhLU+JiQxX1iOvc/GIYo37HPk2/mNHXn97HVS/1kZXX/M7tm/8MlZH/uXP4/+wgaX/6kCw//o6Ln/+g6u//6EmX//pEu//+p53//7EG///uBH//+8g///7on///qY///983///xi///+R3///yc///+UQ"),
  padded 72 4096 14 442 (h6% "CX86LgZgWToEOxHLgsYWm4HL/AiBJmLdQLogqah0QPM4R7rE+iu4ge8aU4Fyj6lG9kk0kxyFWMNRcxG9YYG94nD4+jB2OorZzMhMPthDqXExv9ZOfLRL5XBzxkofdZNMcADFt5pXKuNR3k902Aczu73iGZ5n91nvalQgp8o7swPtGNDt+YAPcv3Q0q5/SHk4v8U2+Z/tozYv+mksd/5X9fv/hb7Z/929Yv/2rQp//YmlP/9elh//1++v//ZbR//9vjP//3t1///hmv//+Lh///4Jv///XF///78v///it///8ev///kN///8iv///kU"),
  padded 72 4096 14 454 (h6% "Cp9UygcYS04EruGsgw3478H39evhQOUw8Mnej0B9dbz0TQfUei65qTkcAH3VEJSoE8mzl8ilnCfF4zTivHHP5SWBA0F1ro9VKUJOa6ZoqnpfuVbKYnJsHjWF1mOflCtXqaP9vHF7kOVdFc11sERHPBVRnt6KilrPd7Ezt89Hl7Pu9TUB+iuDCv4NAxF/XRJwP8wVLJ/v3ffP+x1xx/6PUWP/lkJ9/+KFmv/4BNl//ecyP/93OV//3jWP//fl5//+G6P//5C1///mOP//+at///43P///Y1///79v///iR///8Zv///jd///8cv///jk"),
  padded 72 4096 15 467 (h6% "Be1NuQPwNUCClhItQa2h/kETe+jwrohLYG0/zcxDkFPKKUg8qRjr6beO3YInSMMC8UUaiLeS8Di18awktkDw9tz6hiPNb0niL+6oR6UbVb7SIEuhZqumKodoaz4OwpmxMKvW4ITP/nOlY907PY2pXjNtnQ9VTAenwgEuc+nzsa34U5oY/WNmqn8hm0A/t8Han+kZJ+/465K3/d4L2/9f4RH/0lB4//NUY3/8llA//xucn//GFy//8cHX//yY4///NN3//9Eu///1A3///Tg///8tn///tA///9+3///w4///+J3///xW///+LA"),
  padded 72 4096 16 480 (h6% "A005xwIuvMYBbQhBoOur9lCWWet4XscpbDsIasgkVGDxFhc9/w1F0Y4H4VEdJJ+fH0KuY9/hiXob0N8FbPZ9A5kYRVMC7qYLAiaUqwRHCx8JZFXuE9FjIpD+OaTvAgrbKe2WcVqkMTpHovtdzorcLyzNiXeyG97D49o3hfYKLyj8jRESftUDs7+dDtif4AZIj/Xqalf85g9b/xIU6f+6lV7/7Evxf/qQT7/+iw6f/57/j//nhbf/+gFr//6Sif//qtT//+xFf//7Sz///sRf//+d7///2uf//+/D///4Sf///Dj///4f"),
  padded 72 4096 16 493 (h6% "A6uNSgJp6uMBkaTaQQIACLCjxarQZrn2AD+rhPwm/mrzF5kM444coYwIVwLsxN8PBBLQBJf5mwDuHOf//tCBiK94R48w1Ccg3VrVL3qQC10CgXYKhchjL17l2aqVjDjdm4SCcmOtt7q1lx3d+zEvbz6K6Ze5AHQT5nhxMfcC57r85zPIfvTla7+oDu7f47mOT/cg3wf9SSEL/zDXjf/D3qT/7wUyf/tW07/+wd+f/62qD//rUef/+vS7//7NTf//uH7//+9Qf//78D///uSf//+jb///23f//++T///4If///B7///4S"),
  padded 72 4096 15 506 (h6% "CCVozQVUhV6Dcm/OwjP9WmFkOIRw3lZB2Ikh6hBTlK+kMldLbR328hcRoMXoikAwQOXklHtTWYWIueIWJ5kMHnDek5FtAFBnm1CrY48G1zM6KexMWiiGd33O02AG0k2/4iu+5r68fHY6zEG8SjQRnp4xxQ9+y0Fn0cVgm+/OCLH6csow/iOap39j8zM/zhVN3/BrJW/7QdsH/pfmC/+YA6n/4smI//gFsH/94jc//3R2X//dHI//94XH//39m///h93//+Ow///473///f0///9PH///t2///963///v6///+A3///wK///+BQ"),
  padded 72 4096 15 520 (h6% "CQU2qAXfUI0Dx060gmcmNCGCnRJg8CCM6JNj4WBZZ8cONZjjYR/BpGASmST3ysR9buYp482jfTjDafQpMjUVHFnKl/ZgM1KDfqQsYe0cl6jXyOyBtNX2jzpqe2phMvXETw+O6JkgL3b9Uue8mEhoXrzbt8+Kkk431jFok/FtUhH7B5HA/lehGX91slm/0/w33/JUvM/73FRn/sdS2/+mK9n/5uSk//ktn3/+MwY//4nXX//ile//+OCH//5QW///mtn//+fa///5y3///iY///9VH///t2///943///vi///99X///vu///99w"),
  padded 72 4096 16 534 (h6% "BPxyLYM6x9lCEVMtoU7x/NDRePq4gXiUKE8WcuQvvzMgHH2SBpDNwqgJzB39JaXJh5M4Hx4B0J+dyQMlhGyPCg0hTijgOypL1EIWrZhMbA22jDZasOe7UwrNZbolNvrkQqXjdS0B6TvaKjTecKhLD2yv+tfKuxBr7SEQ6fl0dyT9x2WBf0NSpz/C0m3f7KEir/oD3tf+Mme7/3h+uf/ZRRz/9Truf/0Wpz//PDof/84N7//znkf//QLD//9K7f//1Vj///Wlf//9Pz///yOf//+sr///25f//+7L///3kf//+9D///3p"),
  padded 72 4096 17 549 (h6% "AsAGNIHFumlhIQtRQLX//2hxREoARau8QipbQSQZc7JLjx4QowjgT7mFJwsrovUbG0mtxlc48VRWmIYV5lFJvP+qqCbGPxWoCr9Lk2TQpiKMxYs5wyk9rvsxVN9tN4xzH+6ROv/j3p4XzLKvSUcgd7zsgYPn3SM1933xPP0QViB/AjIhv6w0it/k95Vv93vtB/1h2eP/NyCp/8VVGv/vURx/+2Jgv/7CJ1//rOtv/+rmp//6yjv//r7J//+z8P//7fJ///uHP//+w9///5gP///W9///7aP///c1///7rv///do"),
  padded 72 4096 17 564 (h6% "AwdbhUHxNLMBOywecMV6XMh6TYbQSt5Pxi1NJAcbGFXokAUiLgldP0xlaYPSkxfllOG/rvaY+mSmSIqYLUVL8T6lqTW52lYn0TOLzoyr5j1tmctFvnMdtDgxVuGsAbp0EWMDO2NB9R4/2JOvWROJl8MFsXPqKomp+Fd5Fv1eyIh/HdMGP7W0Ct/oJwzv+IaTF/22zzv/UXx5/81KTP/xpyd//Az1P/7xYx//uZqv/+4zl//7nvP//vKF///AEP//8Kt///wbv//+4N///5zP///XV///7Wv///cJ///7kv///cs")]
def p512x145 : Grid := ⟨131, 55, 88, 100, 8, 160, 512, 18573, 10000⟩
theorem ok512x145 : p512x145.block v512 512 72 145 28 g512x145 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x173 : List ℕ := [
  padded 72 2048 17 579 (h6% "A1QTTkIfsnpBVvNq0NXWu3iDzJccUEyTmjBcSRocysR2kPJlAsncyWsFrPo/IzsAYwHRphJlA27HHI8QslpOHXnLKj9H0xakUnMsB9uQ5ldRBNNRN7qVuTT0nOPMHYN09KQcO8A+yh5lG2EPZ7Eq58ihyHvsRaGV+R1PXP2lual/Nqs5P74yQR/q/CUv+XJZN/4Bgyv/aIjV/9Q1yP/zrFR//J+ov/8ZyN//xGSv//D+R//8Udv//x3F///KIP//8ul///yUP//+99///6BP///Xd///7SP///bR///7dP///bw"),
  padded 72 2048 16 594 (h6% "B03ESwSjLvTC6S7vQc5kZQEboboYq/0fsGcZq0w9GjjdI83YgZS+8agL42hXRr0dBpPHenNqGPcU4ScHx4igh9VBVokazy48OUdYfy+TLOCy1ba4fzaLe/LBwcuid1LrlsYDeC852D0P1T9e6omIj5ugZ0fcaXoL86P1ofvMSxD+mjTZf4ulHr/bBzRf9Idpz/yG9Lf++YyD/7SBsf/q2wD/+jy+f/54+T//mzif/+a6z//50ff//oQr//+lCf//6Yb///ntf//+FD///0Wf//+ur///2Zf//+07///2rf//+1r///2t"),
  padded 72 2048 16 610 (h6% "B/8fH4UNb1FDJ/FNIfLurNEwmPSgt9c+aG2zJf5AuKHnJcH3nJXIr1+MbloLZwSUk1ProXe6KvI9RS/SLQqkwOwQWIdMS68orYyY6sYITRC+MYbNi+VbhP5Pnc9yAkDtKZTleNIsTz1QYwGfA5J276UgeCff8Crb9OuCNfxAbrb+wmzUf5k9jr/fgwef9fiCr/z6nCf/HNbT/778Uf/t4Zr/+xYQf/60Kj//qttf/+q7D//6z2f//sCz//+y7f//7JD///qLf//+MD///0jf//+uD///2Nf//+zD///2cf//+zr///2d"),
  padded 72 2048 18 627 (h6% "Ai9ux+FfvnDA2qfyaIZiK+BRp55aMQ33bh0jWI+RHUE8CfDTPOW1+BLjPtUPqdMrPg0D+QbQjzgkcE4iWVCqOqjk1p7WWOwDxo5mVMEZg0/BxW24bWQs42bqw3TDdZE7qTek3lqvFe9jHwQnxq/Vy+t3zSH4ypvQ/YVpcH8qY2c/uagFn+laNg/44C+H/c/PY/9YGzX/zu8c//IHCX/8IBi//vRO3/+5t0//7gs3//uHq//+6Tn//7zW///vnn//+8Q///7C3///kY///9Kn///rS///9gH///sS///9jA"),
  padded 72 2048 17 643 (h6% "BMR9goL7rayh2HXBASD/Z8CuyOf0aIWfxD3OXgwkJFs0FOcQG4v1P4PGxKJ5w8psX8IZ/ZTVJ0+RkqCOXsVWfptVrjDe8xh2+dHM26EKdrWkBet6cFKJyuAq3us5E654A6yNPPxBv57iAnlPmAVzp9ruY6vzDJep+5GDTv6EAJV/g3xEP9gcgB/zg8xv/C8vx/7ctIP/q0vF/+f/sP/5YIt//jijP/+I/V//4bhP//h8J//+K7P//465///j/P//+It///24P///Kt///6WP///V9///65P///Xl///69v///Xw"),
  padded 72 2048 17 660 (h6% "BTE96oM7uWlh/aV14TZHnOi6yZtQbzD30kF0zxUmG/t3FfJKd8yAzyZHDFr2Q+6uhIosBK3FMB+yQqTKfGdYfoQMrx5UWdjjJtZNDALi1srg+huDlfMBzr1SqOzSwZl4qfn/PT5lpJ77xXoPodguF96YtWv0Ywv9/Au03P6um+t/kf7nP9zvdR/1FGAP/K3iB/8DwUv/twRh/+tsLv/6WYV//n1bv/+bZx//5oEP//mwR//+dpv//6BF///n6v//+V9///3gP///MJ///6Vv///VR///6xv///Wl///61v///Ws"),
  padded 72 2048 18 678 (h6% "AtJbSmG/q8sxEleHKKY/Qjxjn1YoOwlv8CKZzqSUDuVGC4Cu1qaGyR5TqiPeIglq+90e8h/0nGfflFR4jJqtOLUYGAI38QylsRA2nS62+2+OPG3GIAny6TCCrXcpO3E8om4sXr3TQq+Jv4In1WuRm/D3nJX6zJdk/jzgpX9qYnE/z3XCn/Casa/7OqHH/o5xe/+S5BX/4JZo//cv1n/9l3s//1v5n//Vgg//9UTn//1ZU///WoX//9di///1kX///QS///7/n///mg///9Jn///qO///9U3///qw///9WQ"),
  padded 72 2048 19 696 (h6% "AYfwVgDxvxfgk3PrPFjw+Yo1DhyYH0zq1xJDv7DKivm/pgVWfoNnBE/x5ytPfQ3BRdST62Q7UFoZgStBo8rXFl5vLDkRQWZsDLSzWbyItbydcILlH1gsdXSBejvu0HQedWt3D20mlmfKW6Z77Mcmcfk/Iyz9rMvofzdRMb+9xYJf6p6mb/lAmWf961ur/1+jBf/Q45j/8oD9f/w7Z7/++a5f/7qHz//uFAf/+30j//7jDf//ulL//+61f//7cb///qTf//+Fr///zZf//+jz///05f//+ob///1H"),
  padded 72 2048 18 714 (h6% "A1DslKIJJ2NRPGckuL36QKBw0OkyQkOKOCaAAPUWIT6GjJYYc8cVnCRj8n84Ki16yB0wnzgkpOy6B1iBspYvGawZmN4uzK0IfW1GyMA6O4JpufnOIiXI7IZ1fXiF/5U9LgtLHvSVaG+eyFnn3VSjc/Pg35n72N88/ptNNX+K3Ke/2l79n/Quz+/8X8x3/untS/+utjX/6NPA//mP0n/+Qea//4pjn//hx0//+GoH//4hC///iln//+Jg///39n///X+///8UH///m4///9FH///pU///9Mn///po///9NQ"),
  padded 72 2048 19 733 (h6% "Acr4dSEYcb8gqXphRGVMJto74tEwIwVcm5RCtoOLmOoYZpG8OwOu47rSC1/XlR+yZNicqgN9VIriii06+wlYAEq1LKNyDdabj4B7bpHr5cWU3t7o6K7DdwYCmLyR4NNetlTSD4Z32tfUB37z8GUUPfqSAzr+Jhzxf2HH8j/MTAlf73kYD/rV33f+bFhT/4eraf/c/1z/9hIYf/1BLT//Qqkf/85Mr//zRrf//NBL//82sf//zjb///M9f//8a7///tWf//+NL///zbf//+hD///0af//+kD///0i"),
  padded 72 2048 19 752 (h6% "Ae9NnFEtPpOotTe3xGvUBY4/d1KVJPRYjJVKBkeMItjxBtjesoPS/1mSHWjeUSiPD5ig8mAHVpPVfK4uTLaYb/i4jNXNl2ax3HrDeEQnucm4LPjqpD4qd7wvsLzbPjJe00pUr5GrEKfYRZYz8ffcLfskMSb+WgIgf3PLX7/SaFgf8X9tz/t9jJf+oUVL/5f11f/h4mL/93+Vf/2pGL//X2Tf/9YEr//1Sef//VJz//9Wff//1bL///Trf//8xb///uYf//+PL///zVf//+fT///0If//+hr///0P"),
  padded 72 2048 18 771 (h6% "BCthncKGMhDhgvcHsOU5wqiGVDQGTeGbjCyt9ocZXeOqjkFtkGfuhTu0Xtc4CmK3zGFKWfAWsSa0jl43v3ExuM6dmgzYYA2OiztXAwwOk5tLy33YjgzG8M52eHo/fMC93FwsnzgFbg+4VfzX5s9ya/dR7+H9EcbG/wf083+vvFG/5pgun/gjh+/9n5rX/0xpk//MRRH/8XeU//wFDH/+7/o//7kuH//t/E//+4AX//7iM///t9H//+yY///6HH///eW///8gn///ma///863///ns///8+n///n4///8/A"),
  padded 72 2048 20 792 (h6% "AR74Ggis8OSAZxldJDzNvz8jelrmFHuRPUuzz6LGnhTug7RdBuoNs7sxIKK6/p0EHqlUqPvnrULuTVgBDjkMonMutpqCDltt1osRxSX3xOis3B5258FjvINTKd6vniuvg3uxJ9K+7Vvv3CkV+lqiUP4QWdF/WXduv8k1Dx/uWyJv+nFJ1/5J7IP/fDYN/9lJrv/05yd//OW2v/8neB//xnIv//ESl//8Nmv//w3R///Dlv//8IJ///u1v//+o9///34P///IV///5hP///Np///5xv///Oc"),
  padded 72 2048 20 812 (h6% "ATQkR9C43COobba7EEBsBWElbaMLFYS0iAw+fgaG5YMP89iVncIfx7GJKYOh0qFORmBWss+jrja+E9hxCFvM1P1EVrDq5PN3mN6tyVI00OptL5R3oGDvPM3mr97NKACPjvOEh9cbw2PxfExV+vJxkv5GjN1/bGVSv8+r6V/wg3Iv+yVat/6DPVP/jgNZ/96uEv/2fqZ//VrgP/9IQJ//z13P//NuN//80TP//zQ9///Myv//8p9///wqv//+up///4FP///IR///5av///Ml///5oP///NM"),
  padded 72 2048 19 833 (h6% "ApR+5uGKeGPw6RZCRIhGIYpO1tJaLSPO3JmVBfSOWnUmx/l+6XRjdQcSZI9YUUsI4vqxYJNlXkbrQbG6S19aCwd6TYyhKPcBukcLmoXiFdgkaM7wmZrZeiZVh73Q4cefMvkLD7YwTUfl7Nw79vdHmfzuiNL++qMOf6rWwj/k19Vf94eCT/1qx5f/OwNr/8ayLf/vuxz/+352f/7IXr//rdof/+rV7//6pdf//qh7//+ozf//6LL///kQf//9l7///wbf//+Pz///ymf//+Wz///y8f//+Xz///y+"),
  padded 72 2048 19 854 (h6% "AsLRSQGkQfc49z1QmI/t8E5S63ZwL0hi4hqwxNGO6vsgCEH3bFSHObkyde54qVNVrNK1Rww8YBRDlDKL1chaaI66DbWknHcTZEoTof4lIds+Jmbx3OPdeqd+QL4De0MfRmdjz72AEtfonrwb9/A7Gf1GdTD/GQOuf7UZ/D/oO08f+J9P7/3C5Vf/VheL/87Ptf/yGfD//CsXf/74Kj//urff/+4zD//7gCf//t4D//+1cf//64j///mnf//9sr///wlf//+Oz///yWf//+UT///ynf//+VL///yp"),
  padded 72 2048 21 877 (h6% "vL7QfG+7A65BcrSfJfB/JpXEcHQMXMjaxvOHWXPe4NBKIoKDfSqmZ+ChwRDMVtz2VK5EjXVYdKChrNVZg6awgd37dypXEckGrLDqQV28d4k64DzCcL7ex8KuD4yD6ifWDGv78QogSfrD4n7+NB8Sf2VO7b/NBXcf74yvb/rOCLf+ZSyD/4Pw2f/bZbD/9XQ8f/0Ivb//L6Jf/8gxL//xZcf//EGz//8Npf//wpz//+/0f//7dT///oef//9xb///wof//+NT///yEf//+Rz///yR"),
  padded 72 2048 21 899 (h6% "yU7xmHalrsJFM79cJ/KbI5bTcnMM6YbnRzuFaKQDJDnCNH4zgTNtey6l+FphWNryDi8xj42Y4O6IjQYABdbF++ODgHreDcz+bSzr6jZyeDem5D0ItUfe44dq75dGqofaItrL8o+i/ftR5sj+ZtICf3cFuL/TE4Pf8ZLHL/t3SWf+mzBT/5TFmf/gg9z/9vjEf/15Cb//Tz7f/9DaL//ztDf//Npb//8z5f//y9z///Iaf//77T///p8f//907///wnf//+Lj///xxf//+PL///x8"),
  padded 72 2048 21 922 (h6% "1lExPH3FEwpJC/JhKf4yqhfl7g1Nd0l6x4OiQAQnQ9FCRk7SsTwTQsiqGcoAWsvaSbAXOMmZSU1abTSgTFbadETbiU84xdC8BpTteI2geNpNVD1J4LHe/SSuT6El+ofd3bcT8/EmXfvSGh7+lFeYf4bXt7/YdH2f81yUb/wMDVf+ymoz/6No/f/k8Vz/+Eclf/3ZLT//aiqf/9gwD//1paf//VpD//9Tvf//04L///Paf//8TT///rEf//93D///wgf//+Jb///xcf//+MT///xl"),
  padded 72 2048 20 945 (h6% "Aceq3FEKQnFImf6wNFgqmFAx+c1PnA0kyI+YPdrIlsCC1LAJnhqJQAWZXFMNOrljhZxh7SLeM1x+bVrC81bN3BLQdyNrilOojEth3d7dfvLlFd57DRfNPim4QN9UeuNPwpCw9+pmcwP4jI31/Xq/iv8qDbN/uoEFv+nlZt/5HqgP/ee9d/9gYnP/0ZPt//LQKv/8V6J//wJfP/+82t//7pTv//uLt//+3LP//7Ox///qlP//+TV///19v//+8J///4Lv///Dl///4jv///Ex///4nP///E4"),
  padded 72 2048 22 970 (h6% "eOLhCkZWyKwog3YSlxoJ/I0LKVCHSykthAo40GI3mpTVNL+EXKaCCTtZECwkr0S265jnF4ptB5U49sYmhauAUShNzNKCOOvMrfp4JtgVvQAB557fT1tPlVTBF9lGx8vyMeQV+ytJSP5XZ5R/cQx/v9DTvx/wv/7P+yw5d/6BLiP/jACt/92jUv/2DaN//TACv/85Ll//yl3P//HZR//8Vfv//w/Z///CNv//74d///s6P//+a5///2RP//+8V///4Ev///CV///4YP///DQ"),
  padded 72 2048 22 994 (h6% "gBkMGEo5EHgqk1mSmC5GWU2Zma0Hk4UihC5thKpJcYgJPWbu7qqj1l5bAS+RsCp04JlPivGNNkcgRtqr6LuJLhf50JVPZu1d9/14yxMzvUH8Jx75UfRPn2PYN90XYcPznPjt+6+Q5P6GnO9/gYvHv9Z4Rd/yo2KP+8ppJ/6zxzv/m9Bp/+J2aP/3fWl//ZrRP/9XaV//0rMP//QVZ//86xP//zWB///LaP//8a5///uzv//+g5///2fP//+8J///39P///BB///4Mv///Bw"),
  padded 72 2048 21 1019 (h6% "AQ8CPRScYUwGWVc1+zKKtoGcUXEIj7eoL+ik0lB0ticx8ovRgmVdXAs8ucjqL2IRQ2SzaAJbmsXkSy3cZBWHIyI5O6g+6qndqzhM8sf3EHr+Kug+Io5Sn1E2J2/BIrNH6cwsE/hNq039Yefc/yCHFH+29G0/6Jw8H/iqpu/9v/Xn/1McO//NRGH/8XNw//vsZ3/+4kk//7OCn//r7k//+s/H//6ps///pf3//+be///4KX///Ss///7T3///d2///76H///f0///8AX///gG///8BA"),
  padded 72 2048 22 1045 (h6% "jyMLTFJBheEuzjjammBH7g65BZHIJFYcJHZL7EpskPtpTk0iYLKkruRevAhLseBBDJoU+cLtjdQk1wDWgkOZiCRN13dmXvA2iFp58t9SPbff118nbXoPsRSjd+O/bCv2EYnR/JLH1v7XEkF/nXHRP9/wQp/1yEuv/M/LN/8Gvxv/tYs1/+pA/P/5yth//kSzv/+HId//38Cv//eOh//90NP//28F///ZSP//9N9///xiP//+o1///2sP//+7B///3qP//++J///30P//++o"),
  padded 72 2048 21 1071 (h6% "AS3jSKysyNQsYe6PeTb5+CiekuIOUNkFDskzpWFk+5L3Qq0J/RVtAd9mwQmykGVf/7a048yzW21mmK4lBVtHQhVna7U0Pj3i/3rc9O7lkXvYkeO+d4VEH3GjTu/NRaCH7kAqs/nnld398kww/1JVLX/HxSy/7io6X/p2Bm/+UQUn/3/c4//av73/9Wog//0PWH//M5Y//8mh3//xyO///FDX//8Jc///vOX//+wS///5Pn///Vo///7Wn///dC///7vn///eU///7zn///eg///70A"),
  padded 72 2048 23 1098 (h6% "T3pphi1Oo+aZlGD7jk46dsftPOSkWkyLKl6OxBFHZp+8r0w56V0jbFGxIHbcmbxuqk1loavW7uW305GpcfnUEv9+7sbVV3lZ+Si9eXQEHw5qc++nPz/H3/Sfy/SiccH8CrdE/qWncX+L3WI/2dCyX/Ox6O/8HZJn/syfc/+jA/3/5HvK//gJm3/9v1q//2CEH//U2O//9I3H//0CY///OOX//8ti///xWn//+30///5nX///We///7Vn///cg///7p3///di///7tA"),
  padded 72 2048 23 1126 (h6% "U483ei9yOUaar0uVDt5L/Gg1h7MkfgmJ8m/1sEVPvsrgszyxI174CeKx9sDFGhzWlu2QSqyHAXXO85maQTHXaaKG8Cfel3npOF89sodsXyS9mS+v0QkX4y7Co/XTjS38eS+S/szaPn+ZfZW/3nQUX/U9i8/8no3n/vW/O/+v1SX/6GLo//kysH/+FY+//3jpn//bky//9lwX//17A///V2n//9LU///zFn//+92///55X///W+///7TX///b2///7jn///cs///7mQ"),
  padded 72 2048 22 1153 (h6% "r3ZTJGM91wU3mr19nt5gppD7sBQJQy/9lQJcMwqv6pVZbi/cNMGAp91ljJK7tPNpFptyVRGOJk1Zl0JCgFu1HvOB4uX2aPTdt+17zv12vnKye59vXuovzEK8Z+3RkHP5uhOV/eAypP9LW5t/xSllP+03lh/6IE1v/jOPJ/92Aqv/14rJ//RmBv/8vx9//xt+P//ClJ//78Vv//vAt//+4cP//7H9///pAv//+FV///0Nv//+ud///2gP//+2Z///26v//+3t///2+v//+34"),
  padded 72 2048 22 1182 (h6% "t+190mehdww52QuiH/+wuRGLTgQJiWyf9SQxrWq/91iVda7QbMTy06BnG6poNaULAJvAGUSOR8f411Bt2+u7A9BZ5U6oYPXVTm18MJnhPph50999uGTP0ZuhJ+/F2Tv6bVRp/h8kmv9hAwh/zHTnv++fcJ/65wSv/nJEt/+JWvP/3V9p//YdVP/9PUx//z7VP//MOV//8lTv//xpt///C+v//7wZ///rTP//+M1///0gv//+ud///2YP//+05///2tP//+19///2wv//+2E"),
  padded 72 2048 23 1211 (h6% "YEXciDYJm1oeDbn6EJDBE4kNM3ME54QjqqLF1+ln2fG+vn8gk2QlSGS0Tl5uWyfC+G4FKy+HM8k0U67oCEngRrxk88eCj3tdvec+RW+JH12dfe/FbRKn6zzp8/jFdiH9h2mo/yvHk3+6KOs/6XbBH/jfeC/9yr7X/1SF8//NFW3/8TUC//vLn3/+1KS//652H//qMi//+j6X//57o///l4H//+I2///2k3///JU///6Wn///XE///7HH///Zq///7P3///aG///7RA"),
  padded 72 2048 20 1241 (h6% "AyUFRSnCK3WA+XcDuokG5g5Kn8rrqE4SzFWYvQ1rfBVc1hBI/RsuCtv9qDaAFNvH4yxxQtDUOhYuTl2pdWOvFuAZh6aXjvveP+Dp83cRwvtr6pd+WySXP2uBtt/MiZIv7n1CV/onGMv+FarZ/2KDqv/ObS1/8LaEv/tiRt/+orcP/5r5Z//jaIv/+BRV//3Zev//bQ1//9ksP//1s5///S+P//8sx///uoP//+XB///00v//+td///2DP//+xp///2RP//+yV///2TP//+yZ///2TP//+yY"),
  padded 72 2048 24 1272 (h6% "NIV/tB1DEcdQKHhwCNhT6TTNG7PylchBIWGPCpi7fud5YrytyzOny8ha3A8QDeNTr7ck6JfTqHnlAd2LZ3Lyo4/LeuYB7T4VNRpfSoqp774FllfoauHr97epgf0kjND/CERaf62ouL/lJz7f92rcj/1PmHf/LLML/8B9Jf/tUCb/+p51f/57xb//lNqf/+L+L//4RBf//fOr//9zvf//2PL///Quf//78z///mkf//9N7///rIf//9dz///r+f//9gj///sH"),
  padded 72 2048 23 1303 (h6% "bXzEhjzHjOmhcdDc0j8ZLUnfbfcVTLKbGtK9pYF+PwYiyMpzx2jNtUO2YVktHBBk2y5pbDm3XkYS+8Cb98Hnhq7w9rJa93yE9/q+uAsl34lLYM/Vw6In8TveG/rt9NX+SmR+/284Yn/RA4Q/8Qxqn/tWSO/+k0iX/5LgU//gCVX/9tX4//1tgn//Suc//88XX//y9s///Ijn//8QC///u63//+qW///4Wn///OO///6bH///Vq///61H///XC///65n///XQ///66A"),
  padded 72 2048 24 1335 (h6% "OPzl3B+Fyq3RSTtlaWZWazUR7cVytqQOmXEDD6zCpxodZgAn9rUezznbgbccLitS+ZdDsCyDtWqXVeLkpML0z9Nze8QRAT5sSY+fbBO8z8qzfaftH1sz+W4uff3BI+r/Pxdif8B42D/remrf+X/8T/37b2f/YuXr/9E1Vf/yWuz//BrJf/7pMj//s5Kf/+tmL//6gWf//ogL//+Y3f//4dr///Ywf//8Wj///nef//9Mr///qgf//9XD///rDf//9Y7///rI"),
  padded 72 2048 24 1368 (h6% "OzznSCCnBgSR2GebSawwsCUzgyJKxoxXnXhvC2jGEBYcZ4sUQ7XOq6+bzsi4zkyN9LdRyD7bu0t/EeVNwiL1yI6xfCaT1T6SnVBferiv79AxzwfvJR8r+ik2+f4DaCb/VhyPf8hPYL/uF8ff+lqsD/5BYPf/eMnT/9fovf/0XED//LDef/8UCj//v4Ff/+6jT//7XFf//sAb//+muf//5R7///bmf//8ez///nqf//9K7///qHf//9Tb///qjf//9Uz///qn"),
  padded 72 2048 25 1401 (h6% "HsAmXFDkNjfJM3Pn5PisoWqqSx+paxDqrr/VTuFkry4oNIP0rhs7r0BODCnnFzYMtEuvi7jF4Gic7PPHPM17V+ahvkDYON9a8KRvxBA0x+qZQoP4fR0t/WjnDv8fatt/tVNdP+eiUN/4M36v/Y1tJ/8/RKP/xeqZ/+7a1P/7CzF//pi+P/+cSV//5NBv//ivd//+CgP//3dt///ZFv//8+N///u6v//+SZ///z2v//+kZ///02P//+nx///1Bv//+oY"),
  padded 72 2048 23 1435 (h6% "f4XVWUXP1DAl53GtlGqpT6rp20DlypTP4w1UZi2ZGdx01Oke8G4wHG24vAZ9XROq067XJNani/ANC9NLXRnvCpZ2+aq++X2sNTc/KKAlX7Nxn8/lQKhH9tF14/zniAn++bSk/6rOSn/k20G/94UxX/1nTI//OJRH/8Vk0//vIUH/+z3u//6vBH//pE8//+dR3//5We///irn//93C///083//+/I///5Rn///PQ///6MH///Se///6XH///TC///6Y3///TI///6ZA"),
  padded 72 2048 25 1470 (h6% "IQNSNFIDOQDJv6qTRTwwTyLKVC2JegrSiMa6x2Bnz9B9Nely0BvY0NnuUCJbV1L6oDO7qF/t5WVFpPXMDO58JYtLPpFAs99505VPz7cTl+7qEeP6DsAt/fgqPP9Rimd/xoVKv+1qeB/6GyRv/irG5/9w+Xv/1Ugp//OAJv/8arl//v5Bv/+455//7K7P//rK9//+lmP//5q9///hmP//9c9///wcP//+Vp///zvP//+hh///0Yv//+jt///0gP//+kE"),
  padded 72 2048 25 1506 (h6% "IiOpjRKQ/Z2KBGGCFV0EEILZyHCFgTXRfsoBJORpSQcgtpCO8RwhsPmOb2lIl2Av2OvBJO8556MRoPayhZJ8gIkxvrSN95+HSAhP1MBo9/DD7Dv6ua59/jSqRv9mi3x/zavAP+/NPh/64tNv/mq3h/+FBMv/225F//VYdP/89UF//yXzv//EAd//77Xv//uYp//+y1v//6fl///ktP//9nt///w7P//+WJ///zmv//+fx///0Iv//+hl///0OP//+h0"),
  padded 72 2048 26 1542 (h6% "EaG1+2mO3gs1JB8skr6iMwl0cYkSxBb1fGaWAvW1Wf2s25hCWe4zi0SnRoVQY7ZRQ/njJO/G9N0nb3vEM8Y+akX6n2p9qM/JyfKX7KpfE/k4TBH9qcRE/zVsR3+8oV2/6gFOX/j0BU/9yQzX/1FH8//LOCH/8F/A//t3b3/+te8//6PiH//mtW//+SG3//4ii///e7n//9le///znH//+4E///4oX///LE///5uX///O+///573///Ps///5+Q"),
  padded 72 2048 25 1579 (h6% "JGCOv5OoeF1Kiso+JZy6jOr3i3E5juhSYNA2zt1sDsSSN8iQT5yotgSuqOqRp3hJA1vLFBo566ohQvhNhiZ9IZQbvvKQW9+evQSP3Xdp5/PxwCv73RJR/psJ3v+J0xp/2Ze2P/PAJZ/8KuqP/tMCp/+leev/5VDJ//hKOv/90L1//2RhP//VVl//9GZP//zUd///G9P//7uV///pPP//92l///xev//+Vp///zQP//+b9///zmP//+dF///zqP//+dQ"),
  padded 72 2048 26 1617 (h6% "Er4A6eoY1bvFZiEcqt3CnGmC6HX4yrZVNGmSoMW2rZtHnCzJHk5zfMcXYZ0/S8Gc8gnnxuPi9ruCU3yB6U4+tDp3n4bSkG/Uc64n8Jtom/qmhMX+LDt2/2MHfH/MRLo/70NfH/qvqQ/+WFHX/36ZE//ZQLX/9KBy//y6Hn//E2y//75XX//uA8//+xjn//6mG///nPn//+Fo///1bH//+9u///4zX///KY///5hX///M8///5qH///Na///5rg"),
  padded 72 2048 26 1656 (h6% "E0nkpIpcMjkVhhtHQuy453GJzpOCzdiqUWr5rDy3S9gvHHFz0A6Q0huHbfJnG8a3Btnp2mk295A+kXzVoRi+1J0Gn5MiOG/ZDMCn8kstm/tCByH+YzWa/3YZ2n/SwiM/8W3BH/tk/e/+km+n/5DXc//e3BX/9lAi//05GX//N+4//8iXX//w0m//+9iH//7Xo///qVH//+RS///2DX//+/c///40X///Jw///5Zn///L0///5g3///MM///5hw"),
  padded 72 2048 27 1695 (h6% "Ceo1K/VPRwvS0rkIRX2ntlbIP9ZtaG91GrYpL7qb8X22DllZ7UdWRq4bvMX3keW+nqb15KM1fCqm/b6RZKrfeSeqD88u2IfunKRj+eiVzf3m5PT/Si+6f8OJHb/sQJOf+asXT/4B+zf/YpFT/9BW5f/x2gD/++Gbf/7S2z//q4Af/+iij//5l9f//jxz//+Aaf//2bz///NXf//7RT///gUf//8Zr///khf//8oz///lWf//8rr///lf"),
  padded 72 2048 27 1736 (h6% "Ci5PHcVvu8ua4fjN9YS3jBbLeN/1aeJuHbbNgC4cOSsk7ngjeGdjS0zbwjDgvef2jiz2yW0WfIVMV760tLmfhq2Iz9RFrxfwfltz+peGEf4lRlD/YAVbf8sI/T/ux3Bf+oDQL/5HM1f/eIj7/9cq+f/z7f7//IAJf/8A/z//uKIf/+xIz//6lNf//n8T//+RYf//3d7///RHf//7dD///gqf//8YL///kFf//8kb///kwf//8mr///k3"),
  padded 72 2048 25 1776 (h6% "KcXv/NY+ViGrw3B4Ni5OHqM6WJrVrRxb+t2qrd5x9YUtOlUnG92+Oo7PHRLwx6ggm6PedsaB82PmmPtUj3B+TCUSP2OZep/IyM7P7NQRR/l0n2v9ze9V/0a/hv/ECXt/7PIWP/oOyd/+Lo/P/3RPl//W4LP/9B9B//yhYv//Dxt//710v//tpJ//+tpv//59l///hPP//9QV///uXP//+DV///xXv//+OZ///x/P//+Ql///yGv//+Q9///yHv//+Q8")]
def p512x173 : Grid := ⟨127, 53, 86, 122, 8, 184, 512, 20399, 10000⟩
theorem ok512x173 : p512x173.block v512 512 72 173 23 g512x173 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x196 : List ℕ := [
  padded 72 3072 27 1819 (h6% "CrNIPbWunzq6/0s1vZIxRybRk0AwbJuc4Tf/9w/cvdhvjrCyhWd7B5njy/6oMevyn1j4YUpyfSWxjT7yumPfnkD3T90UV6fzueMz+8HZ8f6O4Pr/hLdnf9eMO7/y9u2f++BJz/64OEf/nCWD/+Iomf/3QCj//Xtnf/9JrT//zSqf//HyD//8Ggf//uSD//+q3f//4/D///WZf//7rr///g0f//8S7///jEf//8a7///jff//8cb///jk"),
  padded 72 3072 25 1861 (h6% "K8++jBcz2+UMNVSVFmJhGfNRz2wtt4coxOI4+9Zz6+J6uyo4mV4XMX6vQaKHJ7bpiRvkWIpN9bEVTPw3P1B+oeIaP4N4Kd/UbG3P8QDpN/rtHDv+UBzh/3LrPv/SvWN/8b61P/uX7p/+qdWP/5orx//iQwP/93ix//2YEP//VHB//9B4P//yt5///Cpv//7RF///mHv//9gp///u+v//+Cx///w+P//+KB///xYP//+LZ///xcv//+Lp///xdP//+Lo"),
  padded 72 3072 28 1906 (h6% "BZmC++L1NfpZjXI4oM9fp/RrmhBtt4wJLVyKdGaOmkQph3FkMRPH6ysp6kBgHvevgbF83hpDvtZhKx+TN8uP2Ntf1/Ijepv7K8CF/lhvnv9xVCt/0MV2P/Cj+d/7GCRv/nYyR/+Gy/P/22Sl//Umfv/81+1//xkAv/+++V//7eQP//r3J//+lEv//5T1///d8v//8+t///svP//94x///wNv//+Fx///w8v//+IV///xFv//+I0"),
  padded 72 3072 28 1950 (h6% "BbhjdPsDjg6tlAQCBtJW4Dhs69T6OCAYg1zKY7qutXUh13zHWIPMnQrx7CgXBPhyQjd9KpxHvvPxBh+ecyov3Q1bF/OtuXv7ufJt/orP6v+C2pt/1sGbP/Klc9/7wPXv/qygd/+YACP/4Li5//bETP/9UtJ//zy2P//JHd//8LQv//u5t//+x1v//6Hh///hDP//9Jh///tNP//95F///wCv//+Dp///wov//+Ft///wvv//+GE"),
  padded 72 3072 27 1996 (h6% "C6zOb8Yi2x4jNKy29apbi9rcWy6dcVjbnzoNXgTdnfGYTw7SDTeh8xej29XOTfJKwor64UHXfh25R79RQVRfwat8D+oe62f4cc+D/W8kDf8ksor/uAtPf+jOFL/4qB2f/bemL/9NsWf/yphL//BL5f/7dqz//rXbf/+jTz//5h3f//i3L//94vf//1jT///HDf//6jj///bCf//7xb///fpf//8Cb///gmf//8Fz///gyf//8Gb///gz"),
  padded 72 3072 27 2042 (h6% "C+dX/7Y9xqnrQOE/Ha/P50jewiwXcmO8uLp/dTOdzftIjyK80SeqFFMz3xn5kfOVWPL7YdgJfk7rHj9jwzbfyIPED+yb3Pf5VUwj/b7y6f9AMRj/wVe6f+vkIj/5qVxf/gnKz/9naAf/0ntz//Kqhf/8KRT//ukuf/+xvT//6hMf//nFb//+KMf//2oL///LAf//6wL///bZf//7vr///fJf//79j///f7f//8AL///gEf//8Ar///gF"),
  padded 72 3072 29 2091 (h6% "AwgCFVWV7cKW0yUye21A+dW4QnhlHNfxpE66qqP3frll281RHIHsZr8y+IcNZX0xFy6+9cf6X57kSO/dHopX86qkI/u1X9X+h/A8/4FoWn/WGyO/8l/lH/ulb6/+ojSH/5Qzc//fYdH/9k8Q//0r2n//MBY//8UeX//vdg//+1f3//6pU///mH3//938///zhn//+uS///24n//+7Q///3pX//++C///3zX//++k///31A"),
  padded 72 3072 29 2139 (h6% "AxXGoZ2cMmYA1fVxeW5/o/K4zWsh3ROkH+7T7vFniUHas9GkBX3uJhp++TkDIn12wZe/EJzMX6kOaO/g5+in9Q2pS/w1Kr3+tSMo/5Eccn/bdrk/9CtLn/w8ci/+0udH/6OaO//kKDn/98Ju//2aWX//UEO//85IX//yAm///AjH//7X0///pEH//+DM///0IX//+v2///24X//+6a///3f3//+8q///3n3//+9G///3pA"),
  padded 72 3072 29 2189 (h6% "AyMPHDmiNtDo2KVp12+ugg+5UNJV3UvQ9E7rl2+XkxIkA9WmO7nvws0M+dxgeH22ZPC/KQCVX7JAMU/kUHzX9kut6/ynFcn+3Tvs/575iH/gK8c/9bz7X/y/2g/+/RPH/7Dga//oQL3/+P9w//34Nn//a3a//9X83//0I+///Jun//7+G///rdH//+MI///0lX//+wy///21H//+5Y///3VH//+7M///3bn//+7i///3cg"),
  padded 72 3072 29 2239 (h6% "Ay/qJP2oAjqA2zig4HDPRmI5zXxLHYDYrM8B0JfXnD5ok9lguTnxQMTK+nLV733wt9u/Pz8Jn7qYbw/nZJLn92mC+/0M+qH/AOz2/6tBhH/kUiq/9x1q3/0ymI//IbpX/7xbg//rx03/+g8C//5IO3//gok//9x9n//17a///RYX//8dw///tZ3//+TO///07H//+xS///2wX//+4Q///3KH//+5u///3PX//+5+///3QA"),
  padded 72 3072 29 2291 (h6% "AzxFhN2tjQRO3av/XnHguwy6QvSinbKR188WjLKnpMKdY9zSjVHyn+4I+vx7xH4l0NU/U2X9X8IeY6/qJ6Rn+Gi4g/1nhKH/IHzG/7YQY3/n9Ke/+FCf3/2WI0//QV8n/8Y5C//uyyH/+vYi//6MAH//lfm//+Hwn//3au///Xs3//83m///u+H//+Ys///1J3//+xU///2pX//+2+///2+X//+4K///3Cn//+4Y///3DA"),
  padded 72 3072 29 2343 (h6% "A0gvphGy3j1i4ALvd3LkgTk6sf+N3eFXT48p9SUXrLFOq+AD4zXz49G6+3rSn35WUGy/Zbc838jshi/spCOH+U1aE/24PR3/PH3m/7+brX/rJmg/+V1T3/3syo//XMmX/866u//xYYH/+7uG//7FmH//pmo//+aFn//4qY///c8n//9M0///wOn//+c6///1Tn//+xC///2hX//+1o///2yX//+2k///21n//+2w///22A"),
  padded 72 3072 31 2398 (h6% "1OYnnG372Jk4jrdXHPZnfW7GkIzng0KTK88AIEntAgX2+L0ZLH1DJEa++4DPH6CUX2/dkFf388J/e/u3VaH+hjUG/3/vA3/VS1o/8f7KH/t8Gi/+kbTn/43vA//dGLn/9YEW//zlj3//GMC//72OH//tDg//+pZH//5sa///hQH//9eA///xN3//+gA///1Yn//+wc///2X3//+0K///2ln//+06///2oA"),
  padded 72 3072 30 2452 (h6% "Aa9HSFzeY6hVciuJqTpgz56dvjrmjxr/09emaoET3Wv0gfLVuOb7Dqnwfiuwgj9VMAwfwp6Sj+pGrcf4bgXr/WdC9f8fotz/tYFmf+es/z/4MPkf/Yk3D/88Yyf/xGKT/+4kFf/6vLb//njOf/+PtT//3+1f//bG7//9Rsf//yZr//+1+f//4/7///RHf//6tL///X0f//7Gz///ZUf//7MT///Zof//7NT///Zr"),
  padded 72 3072 27 2508 (h6% "DaQPPAcFgkODmVXbcdZu/LjvYVeoeXCG271xsyJfBH7Aj6Ckq0fcWYXD8tx9xfs6ZWT+SuS5f2X1xr/KjRnf7b7U7/ndeuf9+Mkb/1cwkf/KCbj/7wtDf/rDaz/+aQ0f/4aH7//cUIf/9ajr//0IUf//Jlz//8Dgf//tCz//+exf//3cL///KXf//6Oz///Vif//66b///YIf//7EL///Yrf//7GD///Yyf//7Gb///Yzf//7Gb///Yz"),
  padded 72 3072 31 2565 (h6% "3MGIY3FwcUM6Dkt6nZpdrG8LpAV3n+/Gm9q6tz3xu7Fy+p0KvH3+oUQ/Q5nrH7vdny/nuYLX93tWK/0OmTX+/8sY/6pEG3/jxyO/9t0Kn/0Xfm//FwlH/7hYA//qVOH/+Y4A//4cnX//dCa//9fWn//0cQ///JxX//72K///qDn//9/6///zCX//+ki///1UX//+ta///12H//+vY///19X//+vw///1+g"),
  padded 72 3072 31 2624 (h6% "3yJ+6nJ5m7m6gCL93cqLs+8fvMsHqDJyS94TEEXzEUfI+yM6aX4yh/o/V1zR38NFT0/qdHd3+HjZo/1pB2n/H4Js/7UzO3/ne26/+BinH/1+qE//OCSn/8LFa//tjbn/+ofu//5m03//ibu//9353//2JS///RIn//8U4///r9X//+G0///zWn//+k2///1N3//+sE///1pH//+to///1u3//+t8///1vw"),
  padded 72 3072 32 2683 (h6% "cLOW+Lm6nX2dddHTzvvpOYeZRBDD1/FBrfCWGc76JhDrfc8ou78w9M5ftKiMr+T7t5f2dLyT/K30mf7c0fj/ndMAf99te7/1XnBf/JZfL/7sPXf/qmrD/+Xh/f/4KO7//a69f/9S97//zf7f//GSD//7yQf//rnz//+XDf//2vz///GFf//5yT///SYf//6i7///VTf//6t7///V8f//6wL///WE"),
  padded 72 3072 31 2744 (h6% "440xvHRiaD87UHrMXiIWV29D/dFXtv4GS+QF8qH1bG4g/A58536M4ls/eYXBX8/7RY/vG9i3+iX1a/4BCIn/VHPI/8dThX/tlKu/+hy1H/4mL2//bYnX/9N5S//yreH//BLC//7bPn//q1W//+d03//4wM///cRH//9Ci///utH//+QK///zs3//+kQ///073//+pA///1Nn//+qA///1RX//+qO///1Rw"),
  padded 72 3072 30 2805 (h6% "AcsvgXDqhU9Sd165xbyTU/keqIYgD3sq7tfNTveT7Op/zfjqEAb9Z/ZbfxBk1b+qzgaf4iiOT/W0q6f8gPBb/tTG3f+dkMT/4CSkf/Xb8L/800Sf/wXDz/+0NIf/6WXD//laYf/+ENz//3CMf//WJr//83nf//wNT//+plf//31T///Jjf//54T///Rwf//6Yb///Trf//6fr///UFf//6hD///UKf//6hT///UK"),
  padded 72 3072 32 2869 (h6% "c8J2ELsKoqVeBAZNTzc9OeexqYAz4dQQMfSIh0z7s3RYfmkUtb9rqRFfyrL+z+0gx9f5audD/b0pjf88PGr/vtTuf+qm7z/5HrSf/dGlj/9R5xf/ypo7/+/iFf/7NUL//pfvf/+XPT//4Y3f//cLD//9Rof//x5b//+wPf//4Mz///Kif//54L///ROf//6ST///Sxf//6YD///TGf//6ZL///TK"),
  padded 72 3072 33 2933 (h6% "OlXxdJ227A0vFsyzN6Q1C9vcU+wB8lE7EPrSRgN+EQg/v0nAux+9120P6FQDp/ena/v9Ge0J/wIsTv+qhLZ/46n8v/bBtB/9CI8P/xA7d/+1iTP/6T8l//knzP/9+Gl//2e1v//Tp9//8w2P//wmZ//+zlv//5pB///ayP//8PZ///llP//87R///oTP//9F1///o7v//9IJ///pDv//9Io"),
  padded 72 3072 32 2999 (h6% "dYdkMrvKsJMeVFI3L1hVt3e/G3mD5zYMbfaoE8b8hqi5frnoKL+KHh7f1f92T/FA44f65lmj/kNIPf9q3Kr/zsUpf/ACBz/6433f/mSMz/+Atof/2T8b//RhBf/8j9T//v45f/+0zD//6ecf//lXL//941f//0Zb//+5uf//4rr///Lcf//5zb///P4f//6Ej///Q4f//6IT///RGf//6JD///RI"),
  padded 72 3072 30 3065 (h6% "AdlZunjwh2E5eeH8fr2cjMTfFE9oT6ZWFYfeV+LD84m61ftzGkj+XKbff2s19j/L+y3f7hWrD/nsbMf9+IYz/1U9wf/IwqD/7mqpf/p+PD/+TYgf/3wur//Ylgf/9Fxb//yXWf//AJr//7RSf//o0j//+HWf//1TL//+8+f//40z///Lff//5vT///PFf//59L///P5f//6AL///QEf//6Az///QGf//6Az///QG"),
  padded 72 3072 31 3134 (h6% "7jDcHXjmPdW9NCSBnumfGs+VIeCX14K0C/DdO1H6azrs/fh23H9FwMk/vjGWH+kW6I/4JIR3/VicK/8eEcX/tgrO/+gsZn/4ckk//aTA3/9Gxe//x/yn/+9Lg//7EsX//o5I//+TSX//32+///XVX//8mQ///sCH//9+0///x03//+Wk///zUH//+ca///zqn//+du///zvX//+eA///zwX//+eC///zwQ"),
  padded 72 3072 32 3203 (h6% "d87BVDy/JM0euVPJr4F6wwfPoKh77b+BJfk0hbL9gT8xfxizDL+tbXOf4vJhz/Xtbnf8j1z7/tfN/f+d6VD/4AYlf/W9mj/8wrQf/v5I7/+xJqf/6Dqr//jtKf/96k7//2M9f//Rmr//8eqf//uBD//+cvf//2lT///BOf//49j///K7f//5kT///NTf//5tT///N0f//5vL///N7f//5vj///N8")]
def p512x196 : Grid := ⟨127, 53, 80, 138, 8, 204, 512, 22056, 10000⟩
theorem ok512x196 : p512x196.block v512 512 72 196 13 g512x196 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g512x209 : List ℕ := [
  padded 72 3072 33 3275 (h6% "PDx+Wx6C5Ofvax4Od8aSEqvqIeFR98hZXPz0Ei5+4sjiP5kl19/bb2aP8zAtp/uTpkP+fuPN/38CmP/VdeB/8jCAv/uWPR/+nK0P/5H91//edPP/9eqB//0BJv//Hfd//71jP//sHd//+d2v//399///SNv//7gp///hPP//8fB///lMv//8ux///mJv//8yZ///mXP//8zJ///maP//8zQ"),
  padded 72 3072 34 3347 (h6% "HkYZ9s9R6IhHvENLm+X6JXn2Iavg/E6M8H6i6t+/gN7Nn9JYeY/v1kMH+lw8E/4Pnx3/V+LS/8fs6H/tlWW/+gunX/4a2e//aAGX/9EdI//xv/n/+7oK//67bX//oDs//+Ojn//3cS///U8X//8YG///qpn//91q///w0n//+PM///yb3//+Vk///y0n//+XC///y6H//+XW///y7A"),
  padded 72 3072 33 3421 (h6% "PNZcrh7CTX6PhOItV9DkkxPuNV9Z+V5yOv2Py29/HZykv68JQp/jdH8P9hTLl/yanzv+2sct/56Zav/gJF1/9b2/P/y/c9/+/CfP/7Af9//ny9P/+MHR//3aKv//XWl//8+IP//xLV//+zwP//5Y1///Xtv//7zJ///h2v//8c5///kev//8nR///lGv//8pl///lPv//8qF///lRP//8qI"),
  padded 72 3072 35 3496 (h6% "D0bkGoe3p4Yz5BOtFfVb9yj7/17lfoOsbD90ubHfzbImz+4VgWf5tarz/dLDqf9CAPT/wC8Ef+rjoT/5H4vf/cthL/9NtSf/yI8r/+8Dxf/63f7//ndvf/+Lj7//3XLf//WcL//8xUf//u+D//+eaf//2Zz//++Lf//4er///Gsf//5A7///Iyf//5I7///JRf//5Kr///JX"),
  padded 72 3072 33 3573 (h6% "PVu4rZ74vt0PmszFB9mXUnPxnIPV+q5TTv4PZoF/TV8+P8Cknt/p2NKv+F2pF/1oZIv/IgXZ/7beaP/oRiZ/+GuuP/2dot//QuHv/8Y+F//ulnP/+s21//508v//ii5//9wtv//0pp///CeP//6Tt///bCP//78N///h1v//8YB///jkv//8ex///j+v//8gV///kEP//8gp///kFP//8go"),
  padded 72 3072 35 3651 (h6% "D2XYQOfEO2Gb6R3PufdZnbD8xdRQfs/WUr+RhwXf2G0cz/IFhWf7Ie7r/lRdyf9vZJb/z9PNf/Axp7/65IOf/l/zz/99nTf/171b//O9ef/8T7b//uZOf/+sJj//5tJf//g9j//9fJf//x9j//+qHf//3Bj//+/kf//4ar///FNf//4xL///Glf//42T///G4f//43b///G8"),
  padded 72 3072 34 3731 (h6% "Huc/QY+TlSEH1qgSa/BvcWn6N2t6/eEhOH87olQ/ufIL3+dbSe/3dEKX/RRHg/8EMG3/rHTi/+Sy8H/3Npc//Tb6X/8hWw//u3oH/+swO//5v3H//iJU//9xSX//1MO///J0n//7gK///mE3//9cM///ua3//9/Y///wsX//+Im///xQ3//+Ky///xZH//+LS///xa3//+LY///xbA"),
  padded 72 3072 36 3812 (h6% "B8AyDTvndZdp9q3t1PyBV7B+tOn3P4cZTl/Ucl/v8IagF/qUNfP+ILfh/1zdRP/JSQZ/7evGP/odnd/+HRPv/2eAF//QjHv/8XDV//uWlv/+rQZ//5qxv//hkt//9q2P//0F9//+++v//585///Ylv//7qp///fyv//8IV///hqP//8Pp///iGv//8RV///iMv//8Rs"),
  padded 72 3072 36 3896 (h6% "B8YSnFvpzwg195sDfvzdfHh+2DdTP5RtzF/ZaBzP8lgWV/s8SFv+XHwN/3HKMP/Qf0p/8F4AP/rump/+Ya4v/32lF//Xk1P/86Gx//xCVv/+4KN//6nmP//l9N//9+jv//1b1///Ekv//6Sl///ZtP//7sx///fmv//8E5///hHP//8K5///heP//8MN///hjP//8Mc"),
  padded 72 3072 35 3979 (h6% "D5b/wWfX76iL8OfYWfpizfD98HAwf0Dqh7+7uXHf5/Chj/ejyuf9IuTL/wh/uf+tqVj/5QL3f/dI/D/9Oj2f/yF9z/+7N9f/6wIz//mo5f/+GKj//21of//TQD//8d4f//tFD//+SNf//1HL//+1Bf//3bD//++pf//4Cb///BGf//4L7///Brf//4OD///Bzf//4Oj///B0"),
  padded 72 3072 36 4066 (h6% "B9B6fAvt8Kzl+Tkb+v19Vvx/FQwhv6s+oZ/h1t7v9Wosd/xWPfP+wBXZ/5RulP/cW6p/9F0iP/xBzx/+0Eyv/6EeJ//iwdP/9xg9//1P8v//MRN//8FpP//srB//+cbP//3b9///Msv//6wZ///bBv//7tB///e9P//789///f8v//8A1///gLP//8Bp///gOP//8B0"),
  padded 72 3072 36 4153 (h6% "B9UPVtPvvxhJ+ezmgP3CQ1B/LxgKv7TyPB/lZnbv9rPUt/zLrAP+6Ugl/6KphP/hMmR/9furv/zKTR/+/IFv/68yJ//nKfP/+HMl//24rP//UBN//8pkv//vNl//+nkP//4Kx///Pjv//659///bUv//7rh///ehv//74h///fUv//77l///fgv//78R///fjP//78Y"),
  padded 72 3072 36 4243 (h6% "B9k/snPxY/bB+o/Kvv4AbJd/RnqJP72d9R/okYeP99fQt/0zNyv/DXGp/68Y/P/laA1/92Kzv/0//V//InNv/7s5t//q6YP/+ZjV//4Q5P//agx//9HfP//xTx//+wqP//4wN///Rwv//7Ap///bav//7pJ///eBP//7zp///eqv//72J///e0P//72t///e2P//72w"),
  padded 72 3072 38 4334 (h6% "AfdFwvb8uQlPfsjz1L+OKdkf1uJWL/FY84f62VVr/jbN9f9jssr/y1I4f+5/4z/6RSBf/iaoT/9pcif/0MgD//FiZf/7hxL//qSRf/+W3L//3/hf//YHj//8wwf//uBr//+Tkf//03L//+xRf//21z//+5if//3Xr//+7qf//3f7//+8Kf//3h7//+8R"),
  padded 72 3072 36 4427 (h6% "B+CXEJv0QJ8x+6l21P5rMrN/bmFFv8xQaR/t5zrP+cA8x/3fSOv/SSVl/8N+gP/sRCF/+afzv/39SF//XxWv/85SV//w0ov/+2S5//6aBP//khh//91Kv//0eJ//++HP//5l1///Urv//7Hd///bKP//7iZ///c4P//7pR///dTP//7q5///dZP//7rN///daP//7rQ"),
  padded 72 3072 37 4521 (h6% "A/Hk8n36vtHm/hFApn9MYhk/v6VmH+lAHM/4ERmX/UWFs/8TH5n/sMzM/+XlW3/3hNe//UibX/8kXU//u4sH/+rp+//5kIX//gtu//9nW3//0Kw///DLn//60k///hfH//88I///qyX//9kM///tbn//9vI///uIH//9x6///uS3//9yi///uVX//9ys///uVg"),
  padded 72 3072 36 4618 (h6% "B+axeCv2nDnV/I9vYv7Bl29/jmBRv9f+iJ/yGuwP+z2GN/5ka3v/du4x/9L/Zv/xbyZ/+1n+P/6JYV//i49v/9wzt//1FBP//Kyl//76xP//rgF//+Ugv//2mB///G0v//6GJ///WIP//7Hx///acv//7Zl///bkv//7eF///b2P//7fF///b6P//7fV///b6v//7fU"),
  padded 72 3072 39 4716 (h6% "/SrVf370Aec/njgj39zIz2/ze9UH+5xeq/57TX3/e2Iy/9Nh2X/xMvo/+yjIn/5wZW//gOsX/9gei//zopn//DQ0//7XZX//pV+//+P23//3EY///QF3//7ry///k8H//9IO///rOn//9jG///s/H//9qU///tcX//9sI///tjX//9si///tkw"),
  padded 72 3072 39 4817 (h6% "/Xdx3X8RRTu/qT4nX+DhCe/0+7EX/CbtU/6sl1X/jKjC/9lY4H/zOkQ/+9arH/6pts//k4M3/94Ns//1f13//MdC//8D73//spo//+fO3//4KC///U23//7/k///mHH//9Ly///rRn//9hw///stX//9no///tE3//9pE///tKX//9pa///tLg"),
  padded 72 3072 39 4918 (h6% "/bz7EH8rtmy/syjJ3+SL0g/2UfMn/KHsE/7YJpn/m9wW/96SlH/0/y4//G2pX/7bRI//o4RX/+Mjc//3Fg3//UQe//8pkH//vbe//+sEX//5Ds///YwH//8Pc///nA3//9OK///rPn//9gG///saH//9k2///stH//9mA///sxX//9mQ///syQ"),
  padded 72 3072 40 5023 (h6% "fv3Zwb+hun+f3gMnb/Pnr0f7wJzr/oc21f9/NH7/1JN3f/GPnb/7Q+Lf/nf8T/+C7Df/2JqL//O8Af/8N2T//ta3f/+kkT//435f//bWL//85ef//t8j//+N7f//z1T//+ntf//1kD//+vAf//2CT//+w7f//2J7//+xZf//2Lz//+xg"),
  padded 72 3072 40 5128 (h6% "fxo4B7+sa6Ff4fyUr/Vcm/f8R2Bj/rc32f+QDqD/2mfCf/OMIj/77o4f/rBjD/+VRUf/3nor//WVdf/8yfL//wNGf/+x2z//518f//fwj//9M4f//vNr//+Swf//0ED//+n6f//1er//+t3f//13L//+vaf//19T//+vyf//1+r//+v3"),
  padded 72 3072 37 5236 (h6% "A/mdxQH9r+rs/yw5UX+1O42/5fM+X/cLc+/89n43/vvky/+qK9X/5BBE//cHSX/9J+Q//xvi3/+5Os//6i4X//lF0//9563//1S4///GxX//65M///gbn//8sw///oan//9Pc///qun//9ZG///rWX//9bm///rgH//9cM///riX//9cW///ri3//9cW///riw"),
  padded 72 3072 39 5345 (h6% "/pVtHX99KHO/0WKpH++bmG/6T7D3/g1TS/9XiTn/x9vi/+2LWn/6A7a//hWR3/9k+m//z4on//D7G//7XV3//pCa//+Min//2om///MwH//7Sw///iA3//8yG///ok3//9Og///qdn//9WW///q9n//9YW///rFn//9Y2///rHX//9Y8///rHg"),
  padded 72 3072 40 5458 (h6% "f19QSD/GPbof64Df7/jSFUf9hKz7/ydMZf+3E2j/58pBf/gSFT/9b/ef/y6yz/++BLf/62lL//mfDf/+BwL//2K9f//OAz//73pf//oz7//9zlf//xnL//+a4f//0Tr//+mff//1Ez//+prf//1Rr//+qef//1U7//+qrf//1Vj//+qt"),
  padded 72 3072 40 5571 (h6% "f3HTBr/NGIif7gHJL/m46gf91qSb/0P9ef/A+Vj/6yegf/kyib/9zxsf/02Xz//H5If/7oQj//qUwf/+UZj//3jwf//UeL//8U5f//qzT//97uf//yEr//+cEf//0SD//+lif//057//+oHf//1Eb//+oxf//1G7//+o6f//1Hj//+o8")]
def p512x209 : Grid := ⟨127, 53, 81, 151, 8, 218, 512, 23296, 10000⟩
theorem ok512x209 : p512x209.block v512 512 72 209 13 g512x209 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x0 : List ℕ := [
  padded 70 0 70 4294967296 0x0,
  padded 70 0 1 4287013653 0x0,
  padded 70 0 1 4279074739 0x3988,
  padded 70 0 1 4263241016 0x6c00000036000158ad,
  padded 70 0 1 4247465909 0x1440000025600035bb9,
  padded 70 0 1 4223912709 0x3d400000c1600080847,
  padded 70 0 1 4200490199 0x10000007bc00002314000eac5f,
  padded 70 0 1 4169462260 0x200000004800000fc000005f0a001a8d23,
  padded 70 0 1 4138663677 0x50000000b800001b140000c8ce0029d612,
  padded 70 0 1 4100485436 0xa0000001b800002f5c00019fa00041a848,
  padded 70 0 1 4062659643 0x1200000037000004b880002e934005e9fcb,
  padded 70 0 1 4017729386 0x200000006d000007b2400052bde00880ac6,
  padded 70 0 1 3973296412 0x200000034000000c080000bd5c00085bd600b890b4,
  padded 70 0 1 3922079159 0x6000000550000015680001295c000d70b400f9f0ff]
theorem ok540x0 : Triangle.block 7 540 128 70 0 [[1]] g540x0 7 = true := by decide +kernel
def g540x7 : List ℕ := [
  padded 70 3072 1 3871522642 0xa000000830000023280001beec001434ba014483b8,
  padded 70 3072 1 3814541947 0x12000000cb000003a400002aacc001e456e01a4afb9,
  padded 70 3072 1 3758400571 0x4000000200000012d000005b380003ecbc002b1f0a02102f00,
  padded 70 3072 1 3696229433 0x800000036000001c30000090200005d6e8003d436c02963748,
  padded 70 3072 1 3635087576 0x80000000c000000560000028f00000da18000866540053b0420329a3c8,
  padded 70 3072 1 3568338691 0x8000000180000008a000003c3000014ca0000c29e00072129203dc9175,
  padded 70 3072 1 3502816502 0x1000000024000000d00000056400001e9e8001115740096ac56049ecb5e,
  padded 70 3072 1 3432132079 0x180000003800000140000007d000002d6480018151400c6a31605855ef5,
  padded 70 3072 1 3362875227 0x2000000054000001d800000b170000415300021078c00ff33de067ce600,
  padded 70 3072 1 3288916614 0x3000000080000002be00000fea00005e770002d60e001474e5a079d5901,
  padded 70 3072 1 3216585939 (h6% "AQAAAAQAAAAMAAAAP2AAAWaAAAhReAA81xwBmta4CNAQKA"),
  padded 70 3072 1 3140023283 (h6% "AQAAAAYAAAARwAAAXEAAAf2AAAvCWABRnLQCAtoOCi/bmg"),
  padded 70 3072 1 3065284577 (h6% "AgAAAAiAAAAaAAAAg2AAAscgABA9kABrISwCeYb2C6LShw"),
  padded 70 3072 1 2986786750 (h6% "AwAAAAuAAAAmAAAAvGAAA+hAABZ6MACMmAADClocDUZ8VA"),
  padded 70 3072 1 2910300891 (h6% "BAAAABAAAAA2QAABCOAABWbQAB52SAC1ADQDrWmyDv3AWg"),
  padded 70 3072 1 2830525882 (h6% "BgAAABaAAABOAAABdsAAB4LgAClUsADo3PwEcPA6EOixHg"),
  padded 70 3072 1 2752939514 (h6% "AgAAAAkAAAAfAAAAbkAAAglgAApFoAA3BRABJoS8BUqFlhLnJyQ"),
  padded 70 3072 1 2672525475 (h6% "AgAAAA0AAAArAAAAnMAAAtmAAA4bMABJRggBdCSMBktprhUbibA"),
  padded 70 3072 1 2594462409 (h6% "BAAAABIAAAA7AAAA20AAA+0AABMQYABf6RgBzyJsB2ZQohdi0iQ"),
  padded 70 3072 1 2514019524 (h6% "BgAAABkAAABSAAABNEAABW9gABnWAAB9hvACP7m0CK+9+hnhfXs"),
  padded 70 3072 1 2436073017 (h6% "BAAAAAoAAAAiAAAAcQAAAatAAAdqoAAie5AAobn4AsIHnAoXIM4cceLz"),
  padded 70 3072 1 2356176319 (h6% "BAAAAA4AAAAvAAAAnIAAAlMAAAoowAAuGiAA0ELwA2DCZAu0cu4fOk9A"),
  padded 70 3072 1 2278902335 (h6% "CAAAABQAAABAAAAA1oAAAzHAAA25wAA8v9ABCF/ABBZVhA1zhO4iEsAD"),
  padded 70 3072 1 2200085566 (h6% "CAAAABoAAABYAAABKAAABGiAABKZQABQH0ABT1iwBPBkYA9v7CQlIwZ2"),
  padded 70 3072 1 2123997126 (h6% "DAAAACQAAAB4AAABlIAABgGAABjfIABoPMABo9oQBecv+BGRjIooQRjC"),
  padded 70 3072 1 2046747727 (h6% "CAAAABQAAAA0AAAApAAAAiwAAAg2gAAhVKAAh6YwAg0k4AcLvcAT961WK5X9/A"),
  padded 70 3072 1 1972310376 (h6% "CAAAABgAAABGAAAA3wAAAvSAAAsYQAAsGqAArkaAAokLyAhTnXwWhgaKLvX+fA"),
  padded 70 3072 1 1897065627 (h6% "CAAAACQAAABgAAABMQAABAsAAA8HwAA6cIAA39yAAyFLkAnTqsQZX5eqMosGwA"),
  padded 70 3072 1 1824694070 (h6% "EAAAADAAAACCAAABngAABXmAABQgQABMgKABHB9gA9J/MAt+MhAcY77+NigQRQ"),
  padded 70 3072 1 1751838387 (h6% "GAAAAEAAAACyAAACNAAAB3GAABsCQABkOYABaGvABKly6A1sVMwfuSp8OfecWw"),
  padded 70 3072 1 1681894263 (h6% "IAAAAFgAAADyAAAC+gAACgWAACPWwACBy0ABxBvwBaETeA+MgpAjOsTAPcu3tg"),
  padded 70 3072 1 1611757642 (h6% "EAAAADAAAAB0AAABSgAABAwAAA2JAAAvoYAAqCGgAjawsAbJ3ygR/In0JxLQIkHPKTA"),
  padded 70 3072 1 1544548412 (h6% "EAAAAEAAAACcAAABvgAABXMAABIaAAA+nkAA12nAAr7q4Agcg9gUpmEcKxe/JEXTc7s"),
  padded 70 3072 1 1477405947 (h6% "IAAAAFAAAADUAAACXgAAB2AAABhFAABSZ4ABE/RgA2cRkAmt4EAXrN9kL3c+rkoDVxg"),
  padded 70 3072 1 1413184833 (h6% "MAAAAHAAAAEgAAADMgAACeUAACA4gABrUAABXdkgBCz2gAtzt7ga9ObYNANbKE4wLlw"),
  padded 70 3072 1 1349257252 (h6% "QAAAAJgAAAGEAAAEUgAADVIAACrcgACL0wABu1UgBR5mQA2IAAgepqP0OOzzjlKEaWU"),
  padded 70 3072 1 1288224141 (h6% "IAAAAFAAAADIAAACCAAABdAAABHIAAA4d4AAtFyAAixJYAY3z9AP3MxgIqFRxD4B1rBW0ZpA"),
  padded 70 3072 1 1227679260 (h6% "IAAAAHAAAAEQAAACwAAAB9YAABfNAABKfYAA6K7AArmLYAeLYKASkeO4JxKsAEN1z9pbQZzw")]
def p540x7 : Grid := ⟨128, 55, 34, 75, 8, 14, 540, 10474, 10000⟩
theorem ok540x7 : p540x7.block v540 540 70 7 19 g540x7 = true := by
  apply Grid.verify_ok 8
  decide +kernel
def g540x26 : List ℕ := [
  padded 70 1024 1 1169982483 (h6% "QAAAAJAAAAFoAAADsAAACn4AAB+WAABhV4ABKUwAA2KQQAkTjdAVlMs4K9PBMEkSrr5fppSO"),
  padded 70 1024 1 1112937467 (h6% "QAAAAMAAAAHgAAAE9AAADhgAACoCAAB/TwABe8iABDOagArn3QAZC9PIMRgByE8O2ZJkKYrf"),
  padded 70 1024 1 1058676324 (h6% "YAAAAQAAAAKIAAAGpAAAEsgAADdkAACk+oAB4LGABStiYA0ACeAc3wKANrHdSFUwdAZonYfb"),
  padded 70 1024 1 1005200645 (h6% "QAAAAIAAAAFgAAADYAAACOwAABkcAABJJwAA1eEAAmAjQAZamcAPegHQITvjsDzah9xbsCQwbSqK5Q"),
  padded 70 1024 1 954428571 (h6% "QAAAAMAAAAHQAAAEgAAAC+gAACFOAABfywABEtAAAvqdgAe+xwASSduQJgP7SENdd9xiUMeAcaTNIQ"),
  padded 70 1024 1 904547522 (h6% "gAAAAQAAAAJwAAAGCAAAD/AAACxGAAB9kgABYR8AA7uwgAluPSAVlRCAK2y14Ep5nIxpTOFYdjMSFA"),
  padded 70 1024 1 857275763 (h6% "gAAAAWAAAANAAAAIEAAAFTQAADpoAACjOwABwdmABKOeAAtkriAZSviwMVAMyFHzNfxwZH7MeqsH4g"),
  padded 70 1024 1 810974421 (h6% "wAAAAeAAAARgAAAKyAAAHEwAAE0uAADUUgACPO6ABcKVgA2/ceAdmcvwN+vfIFoOzfB305ikfzILmg"),
  padded 70 1024 1 767176084 (h6% "gAAAAQAAAAKAAAAF0AAADlgAACWAAABlMgABEekAAtOmgAcYSwAQd4yAImrboD8RklhiiVG0f1fumIOfewk"),
  padded 70 1024 1 724403575 (h6% "gAAAAYAAAANAAAAHwAAAEygAADHQAACE2gABYXQAA5GRgAi6/UATsu4AJ/ZX8EcH8lhrrK1khy6D3IgXKTE"),
  padded 70 1024 1 684017943 (h6% "AQAAAAIAAAAEYAAACkAAABloAABBtAAArRQAAcRzAAR4JwAKqVhAF2bTgC4eF0BPltAodS6CqI8TV5qMclSX"),
  padded 70 1024 1 644691903 (h6% "AQAAAAKAAAAF4AAADbAAACHYAABW0AAA4agAAkMjAAWX8wANAWgAG8OGQDUle5BZDkJwf13RDJdEC46Q0ymC"),
  padded 70 1024 1 607628887 (h6% "AYAAAAOAAAAHwAAAEjAAACzIAABx7AABI/oAAt+IAAbycYAPwBnAILkZoDzlRABjK5fgiekauJ97cXCVFO59"),
  padded 70 1024 1 571639999 (h6% "AQAAAAIAAAAEgAAACkAAABgwAAA7aAAAlawAAXnwAAOl3AAInugAEw1aQCaEGUBFrTQQbkhvAJUkDsyn9168mVgTLA"),
  padded 70 1024 1 537784624 (h6% "AQAAAAKAAAAGAAAADaAAACAQAABOWAAAw0QAAeWQAASYuAAKnomAFuNXgC0NvWBPSzfAehbC2KC2YXSwcg2SnXoDtw"),
  padded 70 1024 1 505001127 (h6% "AgAAAAOAAAAIAAAAEkAAACqgAABneAAA/vwAAm/iAAXJ8AANEYEAG3ZFwDSg3GBaHJBghvnTQKz3+sC5KR9woZljqA"),
  padded 70 1024 1 474217952 (h6% "AgAAAAUAAAAKwAAAGCAAADhgAACHyAABSqQAAxvCAAc8tgAP+DEAILw5QD0dzwBl4oTglJecQLmKNpjB1svypZXY9g"),
  padded 70 1024 1 444490036 (h6% "AwAAAAaAAAAOQAAAIAAAAEqwAACycAABrPAAA/bIAAkKlAATflcAJvhrQEbf08BzCNSgo1zywMbIr0jKuB2UqYwxqw"),
  padded 70 1024 1 416627422 (h6% "AgAAAAQAAAAJAAAAEwAAACpgAABiYAAA6QAAAiicAAUE3AALNzwAF6KxgC4bDgBRvAvggUJGcLLjV0DUTwA804faYK1eWNU"),
  padded 70 1024 1 389791422 (h6% "AgAAAAUAAAALgAAAGUAAADhAAACB0AABMJAAAsgUAAZaIgAN5qwAHJ/JADZ5bsBeIERgkQnyMMOhAPjie+IA3IIZArEnQzI"),
  padded 70 1024 1 364685581 (h6% "BAAAAAcAAAAPgAAAIUAAAEpAAACqYAABi4AAA49AAAf7wgARHMkAInF8AD/7mMBr074AogJJYNUirpDw5eXY5WK3xrTLI98"),
  padded 70 1024 1 340567913 (h6% "BAAAAAoAAAAUgAAALEAAAGJAAADf4AACAegABI4MAAoHEgAVC3sAKWTrgEsMRcB7WPVgtLZpAOfnoHj/7kTQ7mSEFrhjF6A"),
  padded 70 1024 1 318046679 (h6% "BgAAAA0AAAAbAAAAOkAAAIFgAAEkgAACl3AABcoEAAyCogAZtkYAMXFaAFeIiICMZlpAyLauwPtvyYEPJ1Zw90T0hrvVlRA"),
  padded 70 1024 1 296467467 (h6% "BAAAAAgAAAARAAAAJAAAAE1AAACqoAABfoAAA1iwAAdbAAAPmHYAH2FIADr654Bl9ByAn5UjoN6etHEQQvVhHvQv0QA9QCi/OebU"),
  padded 70 1024 1 276353734 (h6% "BAAAAAwAAAAXAAAAL4AAAGYAAADf4AAB8UAABEsgAAlIrAATUIwAJg6iAEXx14B2HbaAtIfE4PXrLREl1IEpLuPUCQkM6dTCeLvJ"),
  padded 70 1024 1 257130089 (h6% "CAAAAA4AAAAfAAAAP4AAAIbAAAEmIAAChtAABYIwAAu2PAAX5iYALhniAFLWTQCIpdMAy/AVwQ9IbEE8tCNJP1qMhRHrTjTFp5ZK"),
  padded 70 1024 1 239244906 (h6% "CAAAABQAAAAoAAAAU4AAALGAAAGAYAADRDAABwWwAA6t6AAdYmwAN4I2AGGOaACdSMgA5Vk4YSoeHXFUSRsxT+T8URqaYpzIsUxs"),
  padded 70 1024 1 222193832 (h6% "CAAAAAwAAAAaAAAANgAAAG6AAADqAAAB9sAABDmAAAjzKAASYtQAJBekAELA2AByu+CAtMeqgQGPVYFHKUwxbSpKaWDn+WkjT26yy6mlhw"),
  padded 70 1024 1 206359116 (h6% "CAAAABAAAAAkAAAARwAAAJGAAAEywAACjgAABW5AAAtVuAAW4kwALA+GAE/PqgCGNqyAzsfWwSAC2EFlu4mxhrOMCXHuw+0rzzFwzn2JAg"),
  padded 70 1024 1 191300040 (h6% "CAAAABgAAAAuAAAAXgAAAMCAAAGTAAADU2AABvtQAA5ZYAAcdXAANbqKAF9M5wCcyDEA7C7PAUGbpSGGolcBoYIR2YNeGaU0TKyS0T8TUg"),
  padded 70 1024 1 177340916 (h6% "EAAAACAAAAA+AAAAfAAAAP0AAAIOgAAETeAACOvgABINiAAjLNgAQSG8AHEp0wC2NTUBDIXMwWWsE6GpGHKBvOdKmZTA15U8j7AM090jXA"),
  padded 70 1024 1 164097824 (h6% "GAAAACgAAABSAAAApAAAAU0AAAKxAAAFkuAAC2XwABay2AArb4QATtycAIYyFADTdU6BMNp3QY042+HN+07B2YXG+aZ7BDFEyNBu1mg9JQ"),
  padded 70 1024 1 151844586 (h6% "EAAAABgAAAA4AAAAbAAAANcAAAG1AAADgIAAByzgAA55oAAcXhAANVFQAF7xbgCeSc0A9DP7gViUPgG3cwyB9G6Fcfaluom4GBWhTMMl8tjRGjQ"),
  padded 70 1024 1 140247796 (h6% "EAAAACgAAABIAAAAkAAAARwAAAI9gAAEj8AACT1AABJgUAAjbNAAQWEkAHIpXAC6c48BGZ3VAYTsbIHlfOqCHV63khTuElnJ+sQtVKy6MtsmumI"),
  padded 70 1024 1 129537504 (h6% "EAAAADAAAABgAAAAvgAAAXUAAALtgAAF6IAAC9PgABcwwAAr+jgAT7WAAIiEmgDagGQBQz3ZAbUinsIWY02CR9h4YjOfKhnbsBIRXFQVAt1bks8"),
  padded 70 1024 1 119425071 (h6% "IAAAAEAAAACAAAAA+gAAAewAAAPUgAAHqEAADyQAAB0/8AA2i8gAYRHEAKMKigD/tE8BcnyeAeqe7sJLZliidNaYIlNjPIntmNzJY+SgWN99NLs"),
  padded 70 1024 1 110102803 (h6% "MAAAAFgAAACsAAABSAAAAoUAAAT8gAAJ3kAAE0UgACStkABDQ/AAdY2EAMGwggEpxZ8BprxGAiRy3sKDbCZCo084gnN0Wln/RJcNazBrpOF/sHo"),
  padded 70 1024 1 101321593 (h6% "IAAAAEAAAAB4AAAA5AAAAbIAAANOAAAGfwAADLjAABiEoAAt9fAAUt5QAI4wGADlyqoBWkU3AeGoXYJkOA7Cv9KawtRKItKUfvZ6ERHC7XJgNRTjbz8t"),
  padded 70 1024 1 93241375 (h6% "IAAAAFAAAACgAAABLAAAAjoAAARRAAAIa4AAEE+AAB8E4AA5Q6AAZYToAKsPPAEPPKwBkMUmAiJwvAKoy5IC/1cUwwaoFHK1uILSIpMVDXlJnUjlQWtK"),
  padded 70 1024 1 85647832 (h6% "QAAAAHAAAADQAAABiAAAAu4AAAWmAAAK6wAAFOkAACc5YABHSdAAfDu4AM2I+AE/uBYBzy9VAmsKqwLz+rsDQ3SrQzt8aJLXzpNyNCRAvYASsoLnASzH"),
  padded 70 1024 1 78673278 (h6% "QAAAAJAAAAEYAAACBAAAA9YAAAdbAAAOFYAAGqjAADFSYABYQKAAlzPgAPWsYAF3BboCFOYKArppTgNEZ/1Dir6m43GT+8L587wKRVv3OYaUotzopWcr"),
  padded 70 1024 1 72133904 (h6% "QAAAAGAAAADAAAABcAAAAqwAAAUKAAAJlQAAEiyAACH7QAA9+qAAbSZwALfQUAElRFgBt0cSAmQ43AMS0g2DnBXoQ9bMUaOqDCqzHNWeMlaSuA2M8s/M6jfoWA"),
  padded 70 1024 1 66138593 (h6% "QAAAAIAAAAEAAAAB4AAAA4AAAAaUAAAMbAAAF1OAACsUAABNdKAAhkMAAN5HcAFcUgwCAB4aArxMmANy8CcD+WZ9xCYGQIPjn+PjP6W42mdj0jWTCeVW67DMXA"),
  padded 70 1024 1 60530194 (h6% "QAAAAMAAAAFgAAACgAAABJwAAAiaAAAQHgAAHfAAADaWAABguIAApPqgAQx3MAGdJyQCVDCOAx/jYgPdXukEXpJiRHoeg4QfdNQzYxCvkngkO0WY+qHE7RjN7Q"),
  padded 70 1024 1 55397817 (h6% "gAAAAQAAAAHQAAADSAAABggAAAs0AAAUzgAAJjmAAETLgAB4IAAAyaYQAUKXCAHnrDQCsupGA43UvARQdfGEybXtxNFTLYRcNlNDhkizioh0ZbGepRUk7mkiFg"),
  padded 70 1024 1 50607530 (h6% "gAAAAMAAAAFgAAACYAAABFAAAAfoAAAOmAAAGtwAADDKgABWpoAAlQ8AAPYxcAGDIdgCPtdgAx+LKAQJYiQEzytvhT0/74Utb0CkmxCUo6n4arqYpXX9pCdp6u+phtk"),
  padded 70 1024 1 46231847 (h6% "gAAAAQAAAAHAAAADIAAABagAAApUAAAS7gAAIoEAAD30gABsj0AAt/ugASsGgAHOSMgComn8A5k18ASRA+cFV3duBbcCuEWMh1uE2qIG481UcnKoXWuBqWTxnPDULA8"),
  padded 70 1024 1 42156987 (h6% "gAAAAUAAAAJgAAAEIAAAB3AAAA2EAAAYkAAALFMAAE6jAACH6AAA4tzAAWrDoAInTCADFiAIBCPbwAUohzgF7K78BjmijwXwfT9lHBuK8/EEgzq36WGNrnlXGPHv6Ns"),
  padded 70 1024 1 38441617 (h6% "AQAAAAHAAAADAAAABXAAAAnAAAARmAAAH7gAADioAABjSoAAqUAAARZKIAG14TACjksYA5l/9AS+P1QFzfF4Boxew4bCpG+GVz4ERV4RmcQUQUjixvUxObNLA8Ly98tZ"),
  padded 70 1024 1 34989380 (h6% "AQAAAAJAAAAEAAAABzAAAAzIAAAW7AAAKPoAAEhnAAB9TAAA0pgAAVUBAAIP5AADB3qoBDEwgAVtGtIGhacUBzo9kodU4J2Gwr+mZaG34dQ3rrEy1cnDMbfzOzjz8djH"),
  padded 70 1024 1 31847459 (h6% "AQAAAAGAAAADAAAABWAAAAlgAAAQsAAAHbgAADSsAABcDgAAnU2AAQSwQAGfvgACeUzQA5LWqATcY8QGLrX8B00lQAfzYXKH7Yy3RzDKgKXlnAsUWor4yuQY+3G8W0+69Nni3g"),
  padded 70 1024 1 28934512 (h6% "AQAAAAKAAAAEAAAABwAAAAxgAAAV0AAAJpQAAEO2AAB0/wAAxVeAAUJjQAH6RmAC9sZQBDW/KAWg0zwHCKvuCClyAwi75IkIj7K6h6Nl/6Yq8rPEfXV6ivIndInAmjlU9bUw7w")]
def p540x26 : Grid := ⟨129, 55, 50, 75, 8, 36, 540, 11363, 10000⟩
theorem ok540x26 : p540x26.block v540 540 70 26 26 g540x26 = true := by
  apply Grid.verify_ok 8
  decide +kernel
def g540x52 : List ℕ := [
  padded 70 2048 1 26288247 (h6% "AgAAAAMAAAAFQAAACUAAABAwAAAcaAAAMdQAAFaeAACT8wAA9lEAAYyuQAJlfSADiM3ABO/0KAZ9PJwH+KpWCRdsGgmQXAIJODhSiBg5XKZwRfTEn7Neav+tNB3EnAA09oA/rQ"),
  padded 70 2048 1 23840219 (h6% "AgAAAAQAAAAHAAAADEAAABUwAAAlAAAAQGQAAG7KAAC6/QABMy+AAeeUQALmgEAENX8wBcg+IAd4logJBUTKChzD9Qp1RZmJ6lY3iJFacua2yYfkwd67AwzqeG3IdW8e9z+rYA"),
  padded 70 2048 1 21620370 (h6% "AgAAAAMAAAAFgAAACUAAABAAAAAbsAAAMAAAAFLMAACNAgAA6ycAAX0ugAJUWgADflaABP1BEAa9//AIkQMUCitr+As1ox8LZqzUCqKjGskMU7Im/QdAdONE0QsZnWcVzBUO4vfwhSA"),
  padded 70 2048 1 19571291 (h6% "AgAAAAQAAAAHAAAADEAAABUAAAAkMAAAPkgAAGqAAACzZgABJ4QAAdiPAALYkIAEM9rgBef48AfZrpAJzuIsC3LCUgxoa2gMaXHWi2SCw8mLRjrHRDAwZQR52TMmAeAFz42dFPiWz+k"),
  padded 70 2048 1 17716596 (h6% "AgAAAAUAAAAJgAAAEEAAABuAAAAvEAAAUHgAAIhQAADjJAABcYsAAkb2gAN1zUAFCC3ABvXYwAkaI+ALL4s4DNdVIg2weqUNeQ+bDCw/hIoLpK6HitEh5STUKQMx3BFF0s/suPkwHLs"),
  padded 70 2048 1 16008288 (h6% "BAAAAAcAAAAMgAAAFUAAACQAAAA9UAAAaAAAAK54AAEfbgABzb0AAs5rgAQzr4AGBGCACDD1kAqJy2gMvPRQDmHqWA8U6N4OmsYWjP1j7EqPmDBH0hbS1UThmlM9Y4Wd1ezPnPm/5c8"),
  padded 70 2048 1 14464856 (h6% "BAAAAAYAAAAKAAAAEIAAABvAAAAvAAAAT5AAAIXIAADePAABafYAAj4hAANxFoAFFCHABymY4AmZIhAMJr5IDnNzSBANgrAQkDK6D8l7IY3T8jBLFIESyBiUH2VkAl+rSGJIqdjXLIr6RCmk"),
  padded 70 2048 1 13046305 (h6% "BAAAAAgAAAANAAAAFgAAACSAAAA9gAAAZ0AAAKwgAAEa+AABx4IAAsk4AAQ3ZAAGIXHACIOuwAs7FaAN/a14EF7A7BHkGboSKijtEQrKfw6zltqLnI0vCF9v4hWCvYwLUwujMdueC476v+j5"),
  padded 70 2048 1 11766998 (h6% "BAAAAAoAAAARAAAAHIAAADAAAABQAAAAhWAAANxwAAFmnAACOn4AA3HDAAUkFgAHXdrAChOroA0WCSAQC6wQEnnyvBPfeLgT3FNZElkC8w+YEd/MJRBmiKVF8RWgfcKzXS9DUd42Mdz7MX9k"),
  padded 70 2048 1 10593717 (h6% "CAAAAA4AAAAXAAAAJgAAAD7AAABoQAAArGAAARpAAAHGPAACye4ABEEJAAZCzYAI1x3AC+jWQA851eASYAMgFNKvNBYK3+YVrztQE7oWuZCFLIuMsDn/yOs11UW9wwAbZvxLteCs/977m4I7"),
  padded 70 2048 1 9537532 (h6% "CAAAAAwAAAASAAAAHgAAADGAAABSAAAAhyAAAN3QAAFnuAACPKgAA3k0AAU6tAAHlvoACo+2QA4D5oARpMzwFPZr0BdihawYXrVsF5tjGBUnvnYRdmvtDTtXgMkv5wQl2gK4w3BHxLXi+OWs+/ybqw"),
  padded 70 2048 1 8570942 (h6% "CAAAABAAAAAYAAAAKAAAAEEAAABrAAAAr2AAAR1wAAHKWAAC0XgABFKAAAZr0AAJMHKADJnEwBB4VGAUanTQF+EbwBo5MmAa54mOGaoJ8xaoPE8Sb7CFzciWZwl0cGul9bWaY3k8zj3lJb3m/FcCfg"),
  padded 70 2048 1 7702403 (h6% "CAAAABQAAAAgAAAANAAAAFUAAACLQAAA4oAAAW2gAAJFSAADiLgABVp4AAfZJgALE2AADvfhABNGOOAXh9IwGxoO8B1OcmwdnDSCG9KfSRg0ts8TbE0wDlVEAgm3h3aGEFwaA4G1eFnnK3Js/KmixA"),
  padded 70 2048 1 6909221 (h6% "EAAAABgAAAAqAAAARQAAAG+AAAC1QAABJMAAAdRQAALg0AAEbZwABp+4AAmU1QANVRAAEcGjwBaGGAAbFK2QHra7+CC0O9wgip3IHh8TCxnTuFqUcDPgjuOI7Qn6OVWWKmd1E4nZCeHpFHkw/PZgaA"),
  padded 70 2048 1 6197797 (h6% "EAAAACQAAAA4AAAAWgAAAJGAAADrAAABeMAAAlUgAAOhuAAFheAACCiEAAuk8wAP+mAAFPmCwBo3AUAfDEGgIq7veCRgKMwjp+cEIIW40xt93JKVdo8Mz3C4Teo7S2ZWQ2Mi25GGQMXq2gfQ/TxeUg"),
  padded 70 2048 1 5549466 (h6% "EAAAABgAAAAsAAAASgAAAHYAAAC+AAABMMAAAeTAAAL5EAAElFgABuHUAAoJigAOIl8AEx+dgBi91kAed3dAI4s0oCcbstAoZofEJwNRpCMRKXUdOe19FoNcO0/+8u0Ke8AjJlu44/OY4Ll17IVPmP19OB0"),
  padded 70 2048 1 4969018 (h6% "EAAAACgAAAA8AAAAYgAAAJsAAAD3gAABicAAAm0gAAPFwAAFv5AACIloAAxLEAARFKcAFso6AB0Qj0AjRPAgKIpd4CvyImgsunxkKpAkDCW2mN4fAAYVF5GoLZCLl5Tqum56pnL/Cjufy4FZ7hCnIP24PgM"),
  padded 70 2048 1 4441155 (h6% "IAAAADAAAABQAAAAgAAAAMsAAAFCAAAB/MAAAxugAATI4AAHNbgACpQsAA8J+AAUnXgAGx9ZgCIYPcAoxPagLivhQDFPJ7gxcsXsLl73giiBPosg1yafGKV2FtEYvHuK+E1hVomX4KumZr0J74QZzP3uzMw"),
  padded 70 2048 1 3969420 (h6% "IAAAAEAAAABoAAAAqAAAAQkAAAGhgAACjoAAA/bgAAYKkAAJAJAADQzgABJQ/gAYxfIAICS/ACfVvEAu8q1ANGV8EDckoRg2f73AMmEYACtlMGUitvahGbnATNGj0X7rNEaTtp8kR7usmWjJ8Nr38v4gWd4"),
  padded 70 2048 1 3541314 (h6% "IAAAADAAAABYAAAAjAAAANwAAAFZAAACHYAAA0pAAAUN4AAHn3AACzrwABAVCAAWR/wAHbskACYKkYAueXpANfvCIDtfb7A9k54YO/qkkDaob8wubjgrJKaioxrSid3SLt+7q29E2raz/y2LsoBmqfIcREb+Tgul"),
  padded 70 2048 1 3159424 (h6% "IAAAAEAAAAB4AAAAuAAAASAAAAHBAAACuwAABDdAAAZqYAAJk2AADfKAABO7CAAa/IQAI4eyACzWagA2AnDAPdgZYEMLiyBEiiawQdC4QDskOHIxj1VLJp1ujxvqxklSt20TS6hFnAbH05bDuAZBSfNEJUj+d3XN"),
  padded 70 2048 1 2813572 (h6% "QAAAAGAAAACYAAAA8AAAAXgAAAJIAAADhwAABWaAAAgjwAAMBQAAEU4IABgt6AAgpOgAKmcsADTF+YA+rMRARr6tYEuYyaBMLa04SB3DgD/noYQ01NVrKKKoyh0Gcs+TP3NB6+Am+Cba9T0LvUTPSfRYsHz+nY/s"),
  padded 70 2048 1 2505615 (h6% "QAAAAIAAAADIAAABPAAAAeoAAAL1AAAEigAABuOAAApIQAAPBVAAFWBIAB2AlAAnUeoAMmV8AD3d8IBIdHsAUKMEoFT0GpBUZ8O4Tsuc5ETfwso4MK8OKq1Dwh4gh65TxJKGjBX6etbtGMWrwinK8fVWwpz+wAYk"),
  padded 70 2048 1 2227295 (h6% "QAAAAGAAAACwAAABEAAAAaAAAAKAAAAD1QAABdcAAAjIwAAM+uAAEsFAABpgmAAj9DgAL0yoADvQagBIbG0AU6NswFvGlcBfU8agXWJwIFX4mQhKIQDkO6+jvSzEpRwfPPbrlEizN+xKkUdG/orsS8bMN032Q522/t+n3g"),
  padded 70 2048 1 1979919 (h6% "QAAAAIAAAADgAAABYAAAAiAAAAM+AAAE8wAAB3uAAAsnQAAQUKAAF1CwACBoUAAroSgAOKlAAEa0nABUdBkAYDFJwGgXMaBqntIwZwIsWF2K5ABPlkxGP0K0jy7fgbkgVsjM1MmTpKx9ETM3Dwlfy8scoxX3HLhM/vw00w"),
  padded 70 2048 1 1756810 (h6% "gAAAAMAAAAEwAAAB0AAAAsQAAAQ4AAAGZQAACZWAAA4nAAAUfYAAHPTAACfFgAA04LAAQ8juAFN2bwBiVr+Abne9QHXh++B3E1owcXW1OGWjUzhVVSoWQvcFjTEFS9Ahcd7/lUkJAEyuPjWHHtof488vdbH35pjc/xZaHQ"),
  padded 70 2048 1 1558865 (h6% "gAAAAIAAAAEAAAABkAAAAmAAAAOcAAAFeAAACDkAAAw6AAAR4kAAGZ+gACPOkAAwmbgAP9FYAFDDFgBiIlIAchN3AH5oYUCFDX4ghJFWIHybzDBuJDEUW0Zozka8u4ozLI/0Iolch5XE8qbs3VJAly3DQGvS97uh+J82sP8t5wQ"),
  padded 70 2048 1 1380704 (h6% "gAAAAMAAAAFgAAACEAAAAyAAAAS0AAAHFgAACpQAAA+WgAAWlQAAIAPAACw7YAA7UagATOv8AGAXfABzOEIAhCNJAJBu7cCV87Igk18scIin+XB3MMGwYYCVqkqhSqw1XMJfI6EN91Y/ETJNCwQTRzwEUNPWh3fJ+UpysP9Da3Q"),
  padded 70 2048 1 1222923 (h6% "gAAAAUAAAAHAAAACsAAABBAAAAYgAAAJJgAADY0AABPLgAAcZQAAJ9RAADZoQABIGQgAXFYMAHHgPgCGwvAAmH+kAKR0voCocg9go1SWIJVyrYiAp0VsZ+pt4k6UGb43jF1OJLQ6+Ra1Z1CtNqFHB0lrHJvZ0+Nl+eavGP9WwvU"),
  padded 70 2048 1 1081200 (h6% "AQAAAAGAAAACYAAAA5AAAAVQAAAH9AAAC9AAABFaAAAZHoAAI60AADGAwABC2SAAV4VIAG6xHACGw0gAnWO9AK+8sIC6+d6AvPB/oLTAopCjND/4iq1UOG6bawJSotnzOcLMrqXGlqhXKZ/T7WDTeBdWMRZT3OzSqfp3O2L/aGS8"),
  padded 70 2048 1 955917 (h6% "AQAAAAEAAAACAAAAAyAAAASgAAAG8AAACkwAAA8wAAAWIgAAH78AACyiQAA9REAAUcowAGnOKACEKdQAntxGALchXADJy3oA09zWANNBaUDHcZHgsb5GGJUdDcR1eFVWVrxWsjv2jowm05Y4V5niSK2I+zN3YisPw9/JYI36+tHa/3g14Q"),
  padded 70 2048 1 843612 (h6% "AQAAAAGAAAACwAAABCAAAAYgAAAJCAAADVgAABOIAAAcNwAAKBgAADfLAABLvuAAY/PwAH++4ACdlagAuwAuANTE+gDnX2kA77RIgOvbpcDbv2KgwU3Z6KAeOtB8mXQiWu5qzz4u/J8n3s9i2AfC0c2vtSWnbYy32+J3ZpH7dELY/4aYvQ"),
  padded 70 2048 1 744514 (h6% "AQAAAAKAAAADgAAABWAAAAfwAAALwAAAETgAABkCAAAj1AAAMmyAAEVzQABdQcAAeaVwAJmcwAC7KCwA20o2APZOLQEIXbaBDlDlAQaEXyDxbaLQ0a0/SKuG12iD4cJ+XydseUBirneo4+yXmHGOs23Uc+hXeDE1c+TvnP374pCY/5N5yw"),
  padded 70 2048 1 655861 (h6% "AgAAAAMAAAAEwAAAByAAAApwAAAPQAAAFjgAACAEAAAtdgAAP14AAFZdwAByr+AAk91wALh40ADd+BQBAMiYARy0/wEtnVQBMGIdASPCPeEI3WoQ4x41ELeAspCLajSWY3VMqEKY4jQp5mK7mNjCwA33x4YHgkbRG+c+FD38SBzW/58p3w"),
  padded 70 2048 1 577775 (h6% "AgAAAAMAAAAEAAAABkAAAAlAAAANkAAAE8AAAByQAAAo1AAAOXUAAE9NgABq9QAAjHZgALMBoADcp1gBBj6UASuS2AFH7a0BVvNvgVWnUEFDSuEBIcZmUPVjUZjD3bdEkxQqtmfGFQVEyF2uquIX4tk70iTuGTOV94uuWSvpXOQp/KQkAP+pmxg"),
  padded 70 2048 1 508060 (h6% "AgAAAAQAAAAFgAAACEAAAAwgAAARsAAAGZAAACS0AAA0CgAASJAAAGMogACEUYAAq9QAANht4AEHksgBNWNwAVz8BgF5JrgBhV7iAX7q1IFltXaBPJLT0QjCykjQyYmsmvkjimwnuW1G+DqfK9pdJNmcIgUuOTvlV5SRD2vrVoMx/PioEv+zD6Q"),
  padded 70 2048 1 446765 (h6% "AgAAAAUAAAAHgAAACsAAAA/gAAAW8AAAIPgAAC8AAABCEAAAW0QAAHt6AACjBgAA0ViAAQSiYAE5nrgBa6LQAZUTRgGwQ5EBuJ++AavW3kGKpbChWO1poRz3S7DeEiyIovkgnnCIISZJH4B+LMtZQ1n4Sw+OV3Pb95zUwqvtJjGN/UUULP+7feE"),
  padded 70 2048 1 392151 (h6% "BAAAAAcAAAAKAAAADkAAABSgAAAdwAAAKogAADwkAABT0AAAcrMAAJmbgADIoQAA/r3AATl0MAF0prABqsfQAdV9UAHusTUB8eEbAd1SiwGyw8hBd0l0kTJLRADr5OJYqy4HvHT1MDFLRRyCLbg3DtpRmpgOdFOCd6SeDkvu1Pfh/YsXwP/DG8w"),
  padded 70 2048 1 344220 (h6% "BAAAAAYAAAAJAAAADQAAABLAAAAa4AAAJoAAADaoAABMqAAAaegAAI+QAAC+UIAA9emAATS+4AF3gZABuRyYAfMNGAIeOmoCNDtnAjDIBAIS7q3B3Z8fIZdDwUFIcV5Q+gwE5LN2v+h5XNXlTWBpOq6dYZ0aps3fjo980Per1yOD8F8OGf3KQwT/yeLq"),
  padded 70 2048 1 301598 (h6% "BAAAAAgAAAAMAAAAEQAAABiAAAAjAAAAMdAAAEYwAABhrAAAhboAALOIAADri4ABLQ9AAXW4QAHBO6ACCWlAAka17AJxTu4CgpXxAnawAoJNsNACC/FJQblYeLFft/VZCLY5zLvtci59zNRcT3ggBK9923sa+RqFjqlclCeyoFcT8cw4Lf4D/qb/z/8a"),
  padded 70 2048 1 264259 (h6% "CAAAAAoAAAAPAAAAFoAAACAAAAAtgAAAQDAAAFnQAAB7+AAAqDIAAN+cAAEiWwABbxuAAcKYgAIXYLACZgmoAqX0fALOo5oC2Wx1AsMcUoKNC+iCPTMFwd0VuSF3ycNJF6qGwMRwNcSCM0yuUYP9yjBWVlvbR2D6DsGiCfe456j78xl7Pf439/7/1Wwz"),
  padded 70 2048 1 231122 (h6% "CAAAAA4AAAAUAAAAHYAAACnAAAA7AAAAUsAAAHLoAACdOAAA01wAARY7AAFlhAABvxgAAh6R4AJ9KIAC0hTIAxObpAM4q2IDOsHxAxec4ILSJT9Cci9Z4gMANBGQ+LZ5Jxi1yM0ZUzqGnc3sU4qBgrEpqwnbkr94rtivWQe+yYWL9E18lf5nW1D/2k22"),
  padded 70 2048 1 202144 (h6% "CAAAAAwAAAASAAAAGwAAACaAAAA2QAAATEAAAGpAAACSaAAAxqAAAQiOAAFY0AABtncAAh5fQAKKzaAC83GAA04MqAOPyxQDryw+A6YX0QNzi4kDHE1LgqpGOWIqls+BqufTkTbE4XDVxmEeivrSylWD10Wx9NLQ29o33o7uP7hnxDczm/Vl6bn+keyg/96hJQ"),
  padded 70 2048 1 176479 (h6% "CAAAABAAAAAYAAAAIwAAADIAAABGgAAAYqAAAIhwAAC6cAAA+sAAAUrUAAGq4AACGRsAApEdgAMLkkADfmygA93cOAQd/vgENRd6BB3IkwPYsCWDbMoIguZT86JUZlRhxew4oUbftzzekaRgj1enRVd2PfIyunux3B7RhG8Cq0hXyUmSa/ZobDn+uKTa/+KDIQ"),
  padded 70 2048 1 154076 (h6% "EAAAABgAAAAgAAAALgAAAEGAAABbgAAAfwAAAK6AAADsiAABO0wAAZwSAAIOYgACj1yAAxkPwAOiSoAEHxVABIIAKAS+NrwEygI6BKEfoQRGMvcDwsTDQyWdyCJ/3isR4aGbyVcq4TznWIR0k6NEw1laWwKzd+ZYHF+tqE8Vt/FXzfSz8/dTOnX+21lq/+XyWA"),
  padded 70 2048 1 134272 (h6% "EAAAABAAAAAcAAAALAAAAD0AAABVgAAAdsAAAKOgAADfEAABK+AAAYwkAAIAwAACiFsAAx6rAAO730AEVJ2ABNrREAU/YkgFdLPIBXFsPAUy1vIEvhbKBB+kuENpEO2irZKnYf5f3iFn165A8DUggJfqpVZbNihmtC+VaxydvWuPJ7RzZ9JOQmP4KyIJ/vrX1v/pBcc"),
  padded 70 2048 1 117017 (h6% "EAAAABgAAAAoAAAAOAAAAFAAAABvAAAAmUAAANHgAAEcEAABerAAAe/IAAJ7iAADG3kAA8mOAAR7vMAFJDqABbKwUAYWapgGQULoBiqoqAXR9nsFP0mABIJnfsOv1l2C3OO68hu7+Rl4peEw+QUClpwdYpNdAsyGtN8PpJzYPytPOHAsd9ZMq7v47sdx/xcCvP/rvOg"),
  padded 70 2048 1 101794 (h6% "EAAAACgAAAA0AAAASgAAAGgAAACQAAAAxgAAAQ1AAAFpkAAB3egAAmvgAAMS3gADztEABJeAgAVgQIAGGIVgBq2SgAcNMUAHKQhgBvnV4gaBnwoFzAtCBOyVsoP665djDmyfojoQHVGJxyfNAeIDXKBIFydexfhstYisL50QDqKPSDEmF9oCuIv5ojkh/zCDEv/uKiM"),
  padded 70 2048 1 88553 (h6% "IAAAADAAAABIAAAAYgAAAIgAAAC7AAAA/wAAAVhAAAHKgAACWMAAAwQMAAPKdgAEpf0ABYvHgAZsHcAHM29gB8yN0Agj85AIK4bwB93wpgdAhi4GYwaABVz89gRJXCrjQX4pkljrQgma+fItCqofQqRbGg5geVhUtio1lJ1EhOlPVs8Gx91o0Fv6RHNF/0dFVv/wTXc"),
  padded 70 2048 1 76896 (h6% "IAAAADAAAABAAAAAXAAAAIAAAACxAAAA8gAAAUgAAAG3wAACRPAAAvKIAAPAmAAEq4gABardAAawjwAHqWbACH6GQAkYSmAJYiwQCU7kdAjbxcoIEjoaBwa6boXVRu5EnDUJ43a5vyJ4qW9xrHALbRN2yXKoYpp/YiJRSLbF18YddmlD72SHzKfgjyjr+tje+f9b097/8jWO"),
  padded 70 2048 1 66774 (h6% "IAAAAEAAAABYAAAAeAAAAKgAAADmAAABOIAAAaTAAAIvoAAC3WAAA7AIAASmkAAFuyYABuI0AAgJ/YAJG1wACfvz4AqRzJAKx89oCpI8fAnx4+AI9Q2tB7WE64ZUDYLE8mO4Q61hxHKY1HmZvecsURwmvIisT8VeY7sXtTdZng7dpS0QD3E6Tffjb8yb+169df9uImT/8+K8"),
  padded 70 2048 1 57880 (h6% "QAAAAFAAAABwAAAAoAAAANwAAAErAAABk4AAAhuAAALH4AADnQAABJwIAAXCBAAHBlQACFmeAAmlwgAKzzLAC7fuAAxD3TAMXfJQC/zV1Asl1TIJ7QIDCHIlHQbbGpgFTQOQA+YdAjK5ycVxz5D9ISTS6SywLlPTZUjCZLfnic0d0YQkr30dJvfmGKgj+9jpmf9+obL/9WCm"),
  padded 70 2048 1 50171 (h6% "QAAAAEAAAABwAAAAmAAAANAAAAEeAAABgwAAAgcAAAKxAAADhiAABIpQAAW9YAAHGfwACJPoAAoXTAALiQQADMi6wA20wgAOL0vADiQZgA2NQVgMdZ8uCvf2DAk6o28HaNE8harj+eQgIG5i2w8CaeErHcEtWw5Cs/BcH2bGDfA4beNgnfr1r4+IFVoX6IUda/xG2lH/jUq6//avzw"),
  padded 70 2048 1 43411 (h6% "QAAAAGAAAACQAAAAyAAAARQAAAF0AAAB9QAAApuAAANvgAAEdoAABbNAAAcj0AAIv6QACnYOAAwtyQANxfUADxkUgBAB36AQYWLwECUugA9MBeAN55dMDBpiDQoR/waH/xpaRg0tgCRcF10S/QJ2sfLm1ck1138et6EYTGg3wXo47oKL3iIjNU+SUsgn6sEUa/yq8Ln/mnkO//fZbQ")]
def p540x52 : Grid := ⟨129, 55, 59, 75, 8, 62, 540, 12512, 10000⟩
theorem ok540x52 : p540x52.block v540 540 70 52 27 g540x52 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x79 : List ℕ := [
  padded 70 3072 1 37562 (h6% "QAAAAIAAAADAAAABCAAAAWgAAAHkAAAChgAAA1eAAARewAAFoWAAByEQAAjZEAAKvKwADLXYAA6k/AAQYtuAEcSVABKhk0AS2owwEmAUUBE2/8APeRvuDVGfOAr14pOInB/aBnKR/ySZKqkjHybEagSCSVE+KT24uzOWRWmZH565Z+icXkanSs+bv7P37MkGE/0EzPn/pilI//jeGQ"),
  padded 70 3072 1 32443 (h6% "gAAAAMAAAAEAAAABWAAAAdQAAAJ0AAADQQAABEeAAAWOAAAHGQAACOhgAArz0AANKWAAD2xcABGV4AATd6EAFOEygBWnKqAVqv1AFOHFiBNYE9ARMVmyDqKfzQvpjGgJQegIBtxF0sTYCVGTQdqYShYuJBlGZ+euvrKJdGrunzw528T+3mkSTE+khePX7qcUc/1WaG3/sKVy//nFFQ"),
  padded 70 3072 1 28022 (h6% "gAAAAMAAAAEAAAABUAAAAcgAAAJgAAADLAAABC8AAAV2gAAHCMAACOoAAAsWoAANgagAEBLMABKlbgAVClsAFwu5gBhzqgAZFLigGNJ3cBeoRhAVrDl0EwznmBAKJWgM6kIeCe5iVsdI3n7lF9GzQ2Ser+InqaZNTnX4XsISAJdsNATmOkjNdN6JD+OPrJQG1/BYmHP9n4J5/7nsov/6jv8"),
  padded 70 3072 1 24160 (h6% "gAAAAQAAAAFAAAABwAAAAlAAAAMYAAAEGgAABWAAAAb3gAAI5sAACy9AAA3JwAAQoxgAE5rgABaDSAAZI7YAGz47AByX1kAdAh+AHGSK8BrC3ggYPs+UFRPTLBGNnYYN+3+FCqOwcIe5mrMlWTWS84fRpkI5JKgJVmpB0sVcIodtbXdZurCKmx6nIHYvtA5jd/HmJ6P94byJ/8I6ev/7QYo"),
  padded 70 3072 1 20830 (h6% "AQAAAAFAAAABoAAAAkAAAAMIAAAEBAAABUoAAAbiAAAI2oAACzkAAA37YAARFOAAFGrIABfTBAAbFRoAHe4UACAXwIAhUqTAIXDngCBf++AeLmhgGwuyDBdBye4TKSDmDxofEAtfhxvILPVzhZtKrWOq84Z6SmAUIV4o5cTIhgMabpc3hTsR4f9ewv6RT7rnWOfzTczL/hztMf/Jj6b/+91Q"),
  padded 70 3072 1 17927 (h6% "AQAAAAEAAAABgAAAAkAAAAMAAAAD8AAABTQAAAbQAAAIzwAACz8AAA4jQAARdiAAFSNgABkGkAAc6hQAIIkUACOVSwAlwEIAJscHgCZ+TYAk3CiQIfy2OB4f0vgZn8GMFOKX3xBJ14mMJCEHiKQ2LkXexKYzzmJlaluKuw1lx9d4y5k4LG+1HNw7bjcsXt0b2O/BPkBH9JbE+/5Sa8H/0Bv4//xmxA"),
  padded 70 3072 1 15429 (h6% "AQAAAAGAAAACQAAAAuAAAAPgAAAFIAAABrwAAAi+AAALOwAADjsAABG+gAAVueAAGg+gAB6PwAAi9twAJvJSACon7QAsQVoALPnDACwq4CAp1mzgJikioCF1tpAcKFsEFrViQhGHE8iM7vlOSR2/4AYisqvz8Z7OymxntHltLQIUzovaXHDD3b87xJrDnvU/so/HCIPn9b+mU/6CH7X/1eEc//zedA"),
  padded 70 3072 1 13256 (h6% "AQAAAAIAAAACwAAAA+AAAAUQAAAGsAAACLQAAAs6AAAOUAAAEf6AABZAQAAbAOAAIBfgACVGeAAqOVwALo50ADHfFAAzzd4ANBY3QDKaCsAvamrwKshASCUb95Ae5XiGGKfhNBLVwkkNwmEDSZrhD8ZnyVvUFQXhkn0kmU10bWmo0Wbro3HHA9c8Fk0o3wvONI/MYRm39s6EO/6tIin/2wVA//1H2A"),
  padded 70 3072 1 11388 (h6% "AgAAAAKAAAADwAAABQAAAAagAAAIqAAACzQAAA5cAAASLQAAFquAABvMgAAhcIAAJ2CAAC1MeAAyzvAAN3UWADrLxQA8cBSAPCB4QDnKz8A1k5OQL9OG6CkLgdwh0IumGrStbhQx28KOm5vVihnnv2atE49kOBnWUo2HIQ17cNvO1CGE9nK7sxi8YoVn3yCZvO/RP+fH98Jgo/7TZqH/34qY//2jcQ"),
  padded 70 3072 1 9766 (h6% "AgAAAAMAAAADgAAABQAAAAagAAAIoAAACzgAAA5sAAASXAAAFxAAAByJgAAisgAAKV0AADBBQAA2+lgAPQ4IAEH3hABFN5cARmfxgEVNy4BB56bgPHJBcDVifmAtVKmsJPRkYBzinTAVn4Jij30OYwqcJ9+m80X7xFs2a/qdu4FtgktfrNbEEvpzpSlyvKpiyV8z+gMP1bwBl/igTwP+9dJB/+OPgP/98+4"),
  padded 70 3072 1 8376 (h6% "AgAAAAMAAAAFAAAABoAAAAigAAALMAAADngAABKAAAAXZAAAHSkAACPKgAArJQAAMvpgADrrgABCfGAASRvMAE4ySABRNdUAUb/XAE+g2MBK7UrgQ/9ecDtsS/gx7n7sKEkjVB8rdowXGjxoEGPIdMsf3gYnOWl1lH3gpYqtinOFiOa0iNlGput0gO/ivO0+Pp9Fyqqv2c9OV/lno3v/FGDp/+cWYP/+Ob4"),
  padded 70 3072 1 7170 (h6% "BAAAAAUAAAAGgAAACMAAAAtAAAAOkAAAErAAABe8AAAdxgAAJNgAACzYgAA1mEAAPsDgAEfaAABQS7gAV2uwAFyPfgBfJEoAXsdeAFtaXoBVDiQgTGBuMEILmgA26xrgK9qEXCGWf5YYplsckVI/MEumYdyngDHvVKByfkK9HqLtj1XZvNuxGA91Ufs0vSwYGV9WWDMP3Y119/oclqP/L8yR/+o3Sv/+dvc"),
  padded 70 3072 1 6138 (h6% "BAAAAAQAAAAGAAAACIAAAAtAAAAOoAAAEuAAABgIAAAeVAAAJcYAAC5hAAA3/YAAQlWAAEz4YABXTqAAYKGIAGgr0ABtMMoAbxgMAG2IJQBoepkAYEO9QFWLHsBJNMHIPD9slC+fOEgkHKNvGj70SBJFUzXMLeKF58aoj3TCdMuCzEQZQZWEhfjd/GTRdhYwfz1mZuRfZYYBD+Dx+Lf6vro7/0gWjf/s9KT//qv4"),
  padded 70 3072 1 5246 (h6% "BAAAAAYAAAAJAAAAC4AAAA7AAAATIAAAGGAAAB7oAAAmuAAAL+QAADpUAABF1QAAUgIAAF5KwABp8xAAdCGYAHv0vACAnyQAgYdeAH5kMwB3T2uAbMlTQF+qhYBRBbVIQf9YNDOj4aYmxZFEG+iDNZM/hxRMt7m2SA1/s7TkP2hC2yPVxZuEqLLgL9BedtA+bz2dDiufc5Z2r+QNgFf7UYyb/13VMf/vYWz//tpa"),
  padded 70 3072 1 4483 (h6% "BAAAAAgAAAALAAAADwAAABNAAAAYwAAAH3AAACeYAAAxSAAAPH4AAEkZAABWyAAAZQWAAHMZQACAHhAAixR4AJL+eACXASwAlog4AJFjHoCH1VzAepQoYGqwRzBZb4BASB1n2DfdppIpiVTLHZ2xspQ9kiUNQg1oyFPDIpUFX+i66Y1uJaFD7RziRTjFd35dIb3PngzfgHNi7+bczxf71My7/3ENRf/xf+r//wJu"),
  padded 70 3072 1 3824 (h6% "CAAAAAwAAAAPAAAAE4AAABlAAAAgIAAAKJAAADK4AAA+rAAATFoAAFuEAABrugAAfEuAAIxRoACat4AAplUQAK4QaACxBcQArq4jAKb8YQCaaSzAieks4HbNaMBik3goTq9KXDxaCBIsb/5NH2MfjpVCATKNzje1qJoi3FUmK7Kq96gYJabTLXDkQ0+YeCL4hb3+34cfjFYYL+lt86f8S1t7/4I3rf/zXwj//yVv"),
  padded 70 3072 1 3262 (h6% "CAAAAAwAAAAOAAAAFAAAABmAAAAgwAAAKYAAADQgAABAwAAAT3AAAGAGAAByKwAAhT+AAJhiwACqdaAAui+gAMY90ADNbRwAztfKAMoOfwC/M82ArwIOAJq4D8CD7qHQbF7UsFWk5CxBDIwML3C57CEzEY8WSWkyTlpZ7ajfr32FRjXlcwVHHYWsIf6m5iTDL3i8kr2+KniUX5ctpK/rvqoX/LUYK/+RWy3/9QDg//9Dng"),
  padded 70 3072 1 2778 (h6% "CAAAABAAAAAUAAAAGgAAACGAAAAqgAAANaAAAELwAABSoAAAZJgAAHioAACORwAApKEAALqYAADOzgAA38AQAOvwIADyFkgA8VQqAOlfagDamYSAxg1awK1QRwCSSzagdvZfwF0VqGBGA4a+MpPv8yMSRkQXVl36TufM8uklFevlZdEkmxKP0kWxQCMS5++3GHlNWKi+UxnbX6ErSO/t2r/X/RRfK/+e2Jn/9nEY//9d7Q"),
  padded 70 3072 1 2366 (h6% "EAAAABQAAAAaAAAAIgAAACuAAAA3QAAARSAAAFWwAABpCAAAfvQAAJcSAACwrQAAyq0AAOOtAAD6BeABC/ewARfakAEcWRABGKiQAQyzgAD5K0uA33r2wMGac0ChyfswgkL1mGTumvhLMM8CNc/xeiT6pseYZVnWj3Sx/Mlpbal1hJbDex9ZSWW2HwgC6Z+ZUXnUDbA+eHvSn6pCUG/vwK/H/WkmM/+qt5n/97GS//90kw"),
  padded 70 3072 1 2011 (h6% "EAAAABAAAAAcAAAAJAAAAC0AAAA5AAAAR4AAAFkAAABtsAAAhXAAAKAQAAC8+AAA2yYAAPk4AAEVcoABLd4AAUB54AFLd5gBTX7oAUXpFgE06T0BG5U+gPvKi4DX8U9gsqixII5s2fhtSOaUUKN+aDktdMwm8Qp1GXj0fxACXyxJrV/QxaLWXtsrxuIJus1Xxus6A/l6UqOEPps48t+ynNev8XpWh/21Wqv/tUVh//jLYP//iEU"),
  padded 70 3072 1 1710 (h6% "EAAAABgAAAAkAAAALgAAADsAAABKAAAAXIAAAHJAAACL0AAAqOgAAMkcAADriAABDt8AATFfgAFQ60ABazSgAX35MAGHS3gBhd6EAXlDsAFiDWoBQcwtARriUQDwNMMAxMdFMJtYCYB2DnysVku1mDyh+VMo7wpRGo2V8VCO+iQp8Ayl9cAwAUM3s3u5vz5A/Oy7E2N6yBaDPrsZKV+6MYwv8wa+J/35AUv/vonN//nAJP//mTE"),
  padded 70 3072 1 1451 (h6% "EAAAACAAAAAwAAAAPAAAAE0AAABgAAAAd0AAAJKgAACyMAAA1bAAAPxwAAElQgABTmoAAXW2AAGYmgABtGjAAcagcAHNP8ABxxioAbQN4AGVLQsBbJuRAT1V5EEKy3RA2GogoKkwO0B/WizgXDlDQkA2eLgq+ZB9m6XWsBEb1MvKMhjVRdzwBPtDQHK1w39YRu4n3al7NiE1Ptii2x/BJEEv9G4aB/41qwv/xsIl//qW5v//p+I"),
  padded 70 3072 1 1231 (h6% "IAAAACAAAAAwAAAAQAAAAFAAAABkAAAAfIAAAJmAAAC7gAAA4kAAAQ1YAAE7xAABa9oAAZtrAAHHwIAB7dOAAgqVYAIbSrACHe7IAhGLOAH2chYBzksCAZvrqgFi/xIBJ4q+4O1pPpC31BCAiRKvOGJak2hD367tLQnzcxy+FSyRpx2LanKvBTX4vYi7TkxmJceFchrvfRvge5vxHb7zqr6fx25OL/Wv3Uf+a2YL/8318f/7URD//7R6"),
  padded 70 3072 1 1043 (h6% "IAAAADAAAABAAAAAVAAAAGgAAACCAAAAoQAAAMWAAADvgAABHxAAAVNAAAGKlAABwu4AAfmKAAIrFgACVAYAAnDmQAJ+zdACe8swAmc/2AJCElACDqlOAdCqrIGMhu0BRuW6YQQPxFDHcqDYk1RgSGjAF6xHps3dLyUqFp3Y57RSMiCsKrJu3kYT4XF7WPamYctdEgTwv2ZIe/sNtz8MpSlfzS4HD/bS0Vf+m3aT/9RVtf/79A7//79j"),
  padded 70 3072 1 884 (h6% "IAAAAEAAAABYAAAAbAAAAIgAAACpAAAAz4AAAP0AAAExAAABawAAAanIAAHrVAACLOgAAmsIAAKhvoACzOvAAui+gALyMSAC54QQAsiXVAKXEBYCVjukAgqv8AG5t7iBaKVDIRwssiDX5MPongKljG9WkixLf+DmMURXgZ7yrBhSuxlvKvCOxhYuCimrYyF3Cc78k6rx7AFXfFLOdz8jcUTf0l7UD/fWtJf+xfAj/9noXf/8gQz//8i6"),
  padded 70 3072 1 748 (h6% "QAAAAFAAAABwAAAAkAAAALIAAADbAAABC4AAAURAAAGEQAAByrAAAhXgAAJjKAACrvoAAvUOAAMwr4ADXSfAA3ZPoAN5IBADZDLgAzgXxAL3ZcgCpn+ZAksPogHrUVIBjUlDoTYR5sDpXNNgqTtLoHYvA+BPdEbZM2x5bKAN846TQ00xKy2o2rZHfPdTbOoYYdJvcC7zBw4ufKSL5r84c0Ff1xpA7/jBHff+69fj/97UFf/8/Dz//9DN"),
  padded 70 3072 1 632 (h6% "QAAAAGAAAABwAAAAmAAAALwAAADmAAABGwAAAVgAAAGeAAAB7GAAAkGAAAKbGAAC9ZAAA0x8AAOarAAD2pUABAbuwAQbTqAEFM/AA/KXoAO2HkADYySsAv9THwKRixgCIQr+wbSMEQFRhGkQ+62B6LTeXAR9NJlYU3dxujWWj/chJyQgU8kHv+tpAFSGX++kU3Y2Sy3VrWmM9A5L0HzvwOG/S5K239tdSO/5kgAH/w1Du//jHyH//WaU///Xsw"),
  padded 70 3072 1 534 (h6% "QAAAAIAAAACgAAAAwAAAAPQAAAEsAAABbgAAAboAAAIQgAACcAAAAtaAAANAqAADqfgABAzaAARjDwAEpjYABNBzwATdOKAEyfNgBJaUmARFwsAD3KwEA2J18gLfX32CW7yCAd76oQFu3LbhDwxBuMEK8miEeM4aV5LhzDfHmd8iQMcp1E2GVSujKVCWd6O3Y38hQEXYwPcO9QVrbH01mxI/XSV93989VY/6Te/H/ysE8//m52H//cNM///dpg"),
  padded 70 3072 1 451 (h6% "gAAAAKAAAADQAAABAAAAATwAAAGEAAAB1wAAAjYAAAKgAAADFAAAA47AAAQLyAAEhVgABPSoAAVSUQAFlwoABbx7wAW+HCAFmewwBVDzWATnVOQEY/M2A8+oPQM0Mk2CmwZmAgw+s2GN1PPRI0Vc4M2dxFCL5VcCW7mKuDn4hXkjV1N11M8oi6vbdKMWjlZMg4eUBE3box8a9eqWlH11stu/bRnkn+K4j6/69QIn/0UyA//qMlX//hMu///iuQ"),
  padded 70 3072 1 380 (h6% "gAAAAIAAAADgAAABEAAAAVAAAAGcAAAB9gAAAl4AAALUAAADVgAAA+JgAAR0oAAFBwAABZJUAAYOVAAGclkABrY4AAbTOcAGxRSgBoqusAYmhLAFnpWYBPvLRgRI8k0DkWxlgt/ZKgI88lThrswLYTiRKrDatxgwk4wUul/1Atk8LkztJG1H6dVPIlusEnAA9qRFFCOPp73d3l1hQvbBFf19sQ8AP3u5Gd/l4NLv+4r0J/9ccdv/7RdR//5YrP//5xc"),
  padded 70 3072 1 321 (h6% "gAAAAMAAAAEgAAABYAAAAbgAAAIYAAACigAAAwoAAAObAAAEOcAABOKAAAWPoAAGObAABtfUAAdgGgAHyI4ACAgvAAgYGAAH9I8AB53CMAcYD/AGa7msBaQFlgTN7PwD9pDXAym6qwJwrK0h0XBysU61ZZDoMGnwm1VrVGQ33ZY+Yd48pX80ExXL6eqMR3pZVrk0UXOXSIy14OnmTPeHbtl952A7v4j2r9/otSRP/A/wB/9w2iP/75sN//6Ubv//6s8"),
  padded 70 3072 1 270 (h6% "AQAAAAFAAAABgAAAAdAAAAJAAAACuAAAA0YAAAPmAAAEmIAABVlAAAYjIAAG7vAAB7MwAAhk7AAI+HYACWJzAAmZKYAJldDACVWl4AjankAIK34QB1NDSAZf8coFYO8wBGU2fwN5tK2CqBS9wfYnO3Fl7Q3g9isEBKNTit5oi7w5QJgplSaPiepWRqjrTHsaorbNXdDTno2WdeNRQZT4QIkLfhmKPT+VELhf60RV7/yG/sf/gu9r//HPpf/+yFD//+4B"),
  padded 70 3072 1 228 (h6% "AQAAAAEAAAABgAAAAeAAAAJgAAAC6AAAA4QAAAQ2AAAE/AAABdaAAAa/AAAHr0AACJ1wAAl90AAKQyAACt/CAAtHCQALbroAC1CFQArrIwAKQuMwCWGCcAhVOrwHLyxWBgFfcATcttoDzy5VwuKtMWIckoqxffdHcQR9VhCrbbXWbOLyTULKLfYnmvkIVr3uPcysvh724Iy4a6Vl0AHljpzA+Os3on5HUZC/n/7WX+2OCU/88FaH/5LFw//zuRn//vTU///wuA"),
  padded 70 3072 1 191 (h6% "AQAAAAGAAAACAAAAAoAAAAMgAAADyAAABIwAAAVqAAAGXwAAB2iAAAiAgAAJnMAACrFAAAuvgAAMh6AADSnyAA2IjQANmQqADVYYAAzAkIAL39UQCsFK6Al2/HwIFZAgBrHorAVe2I0EK0rggyEprwJFHTxBlxF4iRNJhgyztlX4cUchMkT8zGsoo+QuFzLYZ6zc5MCm8vbry6vmaynnqaui+YoJZn5xenw/qfVqX++ee6/9TmsH/6DF+//1ZW3//xtm///zDA"),
  padded 70 3072 1 161 (h6% "AQAAAAIAAAACwAAAA2AAAAQQAAAE6AAABeAAAAbwAAAIHQAACV8AAAqtgAAL+4AADTnQAA5WmAAPP0AAD+ICABAv9gAQHvwAD6tsgA7ZCsANsxgQDEteeAq4TdQJEnLWB3GypQXqw98EjU6zA2L2sYJvXLZhsPRKwSJjNxy8E8KYdap+aUcpJZ8ppyFl16QQoS0LChIXBG4ao7IA8LXpnniK+hwSz36X2XQ/su8rn/F1uU/9oXeH/60CG//21/3//zxu///1BQ"),
  padded 70 3072 1 135 (h6% "AgAAAAIAAAADAAAAA4AAAARgAAAFUAAABmAAAAeQAAAI5AAAClMAAAvYAAANZcAADuvgABBXIAARkjgAEod8ABMjIgATVZkAExWzgBJiTAARQwtAD8gNcA4IXxgMH368CipGjghDwQIGgnBxBPZ2XIOo1Alim8ExUcvfQaEx7UFwxJiJrHoWoOhJVAaZKqcCGdgSqXaNN6bNlxUkQ9O3yK9J63PlOPqjkS5+uxbJv7sYE1/zHdEv/et0x/+3zKP/+BuN//9Y/P//9rU"),
  padded 70 3072 1 114 (h6% "AgAAAAMAAAAEAAAABMAAAAXAAAAG8AAACEAAAAm4AAALWAAADRkAAA7rgAAQwQAAEoSgABQe0AAVdggAFnF0ABb7lgAXBL0AFoWFgBWAWsAUAepAEiA88A/4hpgNq/WYC1wFWgkm7wUHJM1lhWXfpsPyFpYiydMhMeeEzYFBuM0EzSpTkn59wnVLdsFNq6CILZh9Z4StYkR/dyTxNqO9MYEh7Sa+QPsfz0V+2xOJv8JtIR/0lxTP/iyeV//BNWP/+TLh//9xZP//+CM"),
  padded 70 3072 1 96 (h6% "AgAAAAQAAAAFAAAABkAAAAeAAAAJAAAACqgAAAx8AAAOegAAEJkAABLGgAAU7YAAFvSgABi+kAAaLZgAGyW0ABuQAAAbXYgAGonOABkcJIAXJ5/AFMl8EBImG/gPZQ6wDKzDagoenMkH1APvBdzf9IQ/ia0i+geeAgQmQrlR6Tqo1du9hILpZY5NlgokLJXxw9jlULENi1SHFzQDGZvCTOVd7r0hYvuSwGl++F9KP8kTEF/16b3v/maIR//JfQv/+iZF//+Gcv//+Vw"),
  padded 70 3072 1 80 (h6% "BAAAAAQAAAAFAAAABoAAAAhAAAAJwAAAC6AAAA2wAAAP+AAAEmgAABT3AAAXjIAAGg5AABxcgAAeVHAAH9N4ACC6xAAg8p4AIG3nAB8sb4AdO/4AGreZIBfFCNAUkOHIEUmv2A4bB34LKUpHCI7CDYZaaubEkGmBIyvaOLIhcD6RYk2YTN6SAU6HS+oRT6tyiS2EcOrZSUV8LbJt+FdCN2XDxxDFqfA0gTb7+9vbfxLk6T/PCIbf9xZHj/6Za2f/0LEr//r38f//mGr///pk"),
  padded 70 3072 1 68 (h6% "BAAAAAYAAAAHAAAACQAAAArAAAAMwAAADxAAABGgAAAUbAAAF2QAABp1AAAdgYAAIGdAACL/oAAlIPAAJqQwACdnxAAnVEgAJl/eACSQcQAh/C7AHsfqYBsjiTAXRPV4E2JZUA+skVoMSrayCVdiaobf7d2E5YwjY1/EYKI/pZdxcwmmNOdftyaLrrRvUbuR9a5uLr6Zqj6Vzdf6xcdPuH1zy4znzfGSRez8XNI0fyseQT/UbAtf+CNjD/7Giaf/1wQ7//uuOf//p+D///tF"),
  padded 70 3072 1 57 (h6% "BAAAAAgAAAAJAAAAC4AAAA4AAAAQgAAAE3AAABagAAAaCAAAHaAAACFHAAAk2IAAKCoAACsLgAAtTTAALsMYAC9J9AAuy/AALURRACrBRQAnY5PAI1vaQB7ls/AaQW2oFa1IvBFfWggNgPc9CixKF4dsLz1FPhR145U1GQJebaGhg+rGxPAp7QaQBGsYU8BFvy9QkKwaBzhdrfue5TdcaQXbz7kEwfLUbkb8tT6rf0D9sb/ZPWsf+RGgz/7uFzf/3IHL//xK7f//tQr///wD"),
  padded 70 3072 1 48 (h6% "CAAAAAoAAAANAAAAD4AAABJAAAAVgAAAGRAAAB0AAAAhKAAAJX4AACnRAAAt9wAAMbmAADTgIAA3M4AAOINAADiriAA3mggANVGUADHrUAAtlUiAKI5C4CMfXyAdlG8QGDQ4EBM51I4O0CuaCxAEbAgAszsFmuJdo8ypmAJ+DGYBlRTxVPkDIpiUVktSVb4EbjAtqTtaYR3ejh2824dob7hL06NBNfP/u2z9BpYMf1TqGj/dleMf+eZr7/8RE3f/4VD7//zS4f//wFr///yl"),
  padded 70 3072 1 40 (h6% "CAAAAAwAAAAOAAAAEQAAABQAAAAXwAAAG8AAACAwAAAlCAAAKhwAAC9IAAA0YAAAOSYAAD1bgABAvKAAQwswAEQTKABDsdgAQdrqAD6btwA6G3eANJhqQC5h74An0GsQITwkiBr0j3gVOU+uEDXuaQwApkAInBCLhfr/QuQFhPHSniSbaaZUVdEB0H1UmJdgZ1evAbkxAxNNmrcG284+BLfXc7Pks9dE6FX1EqEQ/VCQN39m23q/4XYF3/qiW8//L60X/+V7g//9R4X//8n4///9LA"),
  padded 70 3072 1 34 (h6% "CAAAABAAAAASAAAAFgAAABoAAAAewAAAI+AAAClgAAAvSAAANWwAADuUAABBhwAARvmAAEuegABPKIAAUVFwAFHjmABQv7QATeK8AEloQQBDiWWAPJgcwDT3NCAtED7AJUjooB35VZAXZPdCEba/+g0A6iMJP+DGRl9T3kRAR40SvvsuCbfM+3UKpFGonNC33FmXj4kx0smA2wnQbG5c0aCnfli9C9qql3n2EUe6/ZRsvX93KDk/5PKW3/tJzi//Sq2n/+kfm//9rHn//9I2///9oA"),
  padded 70 3072 1 29 (h6% "EAAAABQAAAAYAAAAHQAAACIAAAAnwAAALkAAADUAAAA8MAAAQ4wAAErUAABRtwAAV9qAAFzkAABgeaAAYk/QAGIwyABgBAgAW9PgAFXOewBOQyuARZtOADxP7MAy3X/gKbeu+CE+6kAZuVF4E0+wvw4OjjIJ6olEhsbQfaR8SXZi4C8AUclKX/0TZB6KoPXdNFtyQEsymp0qW1is0u553txniEm6a93O8uH2+oNi/dH59H+FzHG/6Ayin/vdV2//Yj4X/+xFS//+Aun//9ky///+AQ"),
  padded 70 3072 1 25 (h6% "EAAAABAAAAAYAAAAIAAAACYAAAAsgAAAM4AAADuAAABD0AAATJAAAFVYAABd5AAAZckAAGyegABx9oAAdW0AAHax0AB1kjgAcgEUAGwbDgBkJnEAWo3gAE/Wd4BEkqMgOVOGUC6bMugk0bBwHD5GQhUFoGkPLHobip23TkcyZZlEug2sEwIFk/Ha8HStHCH7WqUPph5dQz3ys1xv31ukawPulYBR55GmrmPgvStZ99HyGP4KSFh/kxBUP+rVKN/8YHgP/3b8t//vA9v//k2V///fLv///lM"),
  padded 70 3072 1 21 (h6% "EAAAABgAAAAkAAAAKgAAADEAAAA5gAAAQoAAAExgAABWkAAAYRAAAGt8AAB1agAAfmAAAIXagACLXEAAjnagAI7X4ACMVMgAhvDIAH7hJgB0inUAaHg3gFtPtgBNv6yAQG9DUDPu2dgorMhcHu90HBbVBmUQWA/gi1eeG8eg61Lk+OJfwyQa2KHsiokFJMP/hKkSNjRfBX/DtBZJZZvsVoWur3uLx5pevFPjcQmV+Ja2CP49N5F/nvLmP+1Ned/807tv/4kMp//xYdP//o1h///kPP///pg"),
  padded 70 3072 1 18 (h6% "IAAAACgAAAAsAAAANgAAAEAAAABKgAAAVgAAAGHgAABuUAAAevAAAIc4AACSrgAAnLkAAKS/AACqMkAArJtAAKuqcACnQfAAn3z0AJSxKgCHaOAAeFcTgGhGOkBYBIYgSFBbUDnH5egs3fy8IdV/tBjDHzMRlGGgjBn8wIgTWMMlOUyPE0a0mcn+PFQZLVv0bq0GI8tgvQTANMnxZtwxMBvuyB1d96KOgQvl9G1J+Uvwcv5rrrZ/qbAnP++Dbd/9Oezv/5jpx//zcQv//sRd///okP///tI"),
  padded 70 3072 1 16 (h6% "IAAAACAAAAAwAAAAPAAAAEgAAABUAAAAYIAAAG6AAAB9IAAAjDAAAJswAACpkAAAtqQAAMG5AADKHIAAzy7AANB04ADNpmAAxrogALvr8ACtupgAnN6FAIo4+AB2vnNAY18/gFDxemBAH8wgMV7zFCTrAMYay7u9Et5xR4zi1JEIiG9dZXqR+/NpbMiSD9F7KTXQxEaw4D6BYmUs9DV1pSmcclsOjt80myeqKFCr6EQT4fnxAhj+lZqAf7NJGD/xeHHf/ZOLT/+msff/9TbL//7zPf//7Db///8D"),
  padded 70 3072 1 14 (h6% "IAAAADAAAABAAAAAUAAAAF4AAABtAAAAfQAAAI4AAACf4AAAsgAAAMPAAADUaAAA4yoAAO8sAAD3ooAA+9+AAPtoAAD2AzAA68ZwAN0YzADKrVAAtXRJAJ6FIICHA7gAcAUFoFp25pBHDnTINj7k9Cg5Vs4c9HF/FDl4No2z9F/JASu15b05DSOMiTDyIW1YVT4z2nK0qNZaZAHJ1TYbEcScsIoBbvUHPjexRcJT6minjfqInIb+u73lf7vvVD/zN73f/eLOz/+yxWf/9sCz//8bkf//71L///8s"),
  padded 70 3072 1 12 (h6% "QAAAAEAAAABYAAAAaAAAAHoAAACNAAAAoQAAALYAAADLoAAA4VAAAPYgAAEJPAABGaAAASZUAAEuboABMTkAAS4+gAElYCABFt3wAQNXKADrvyIA0Uh/ALVIq4CZF6fAffC4QGTYXrBOivjwO3W/2Cu59NgfOF9fFaIV/A6LLO8JfDqcRgCAtvOvosVyMtxm+UZtKDS4VXawZY6mBTa4qEJc6zZHzwlsY5e32+iL7F+v3fsSUcz+3g88f8OlIL/0wsEf/igoL/+9PSf/+BMD//894f//8fL///9O"),
  padded 70 3072 1 11 (h6% "QAAAAEAAAABgAAAAeAAAAIgAAACgAAAAtwAAAM+AAADpAAABA0AAARzgAAE1IAABStAAAVy6AAFpvwABcN+AAXFegAFq2iABXVqAAUlZuAEvvtQBEcxIAPEDPwDO/+MArVM0gI1f6IBwPxWgVq/+sEEULkQvdvCaIZ1u0Rcbp6EPalqoyfqc+eZE8Dbj0v8MakRBg1FOjavcu+4i3WcPYz63T/q8nSMElI8co3JnvgGGu+4wvMX7kHAa/v0yIH/Kk0w/9iKG3/5lWC//xmPH//k4C///W1X///Qs////aw"),
  padded 70 3072 1 10 (h6% "QAAAAGAAAACAAAAAmAAAALQAAADQAAAA7AAAAQqAAAEpgAABSOAAAWcQAAGDCAABm0gAAa5uAAG7LwABwHiAAb2UgAGyP6ABnrnwAYPKIAFisQQBPQ/aARTCxQDrtNcAw7O9wJ5JLqB8nx8gX3HPiEcQJ/wzaHzMJB4DzRiiafkQTyArSnrtiQaJwYDz9jb+QlVqeClWforyv2ktUGiANoq336uXXVeCbA8uitcHw64D0+/Z+oX8Aq+m/xkjyH/QvNc/91huH/6awQ//zk3n//ozK///dFX///YM////gw"),
  padded 70 3072 1 9 (h6% "gAAAAIAAAACwAAAAyAAAAOwAAAEMAAABMQAAAVWAAAF7gAABoMAAAcQgAAHkCAAB/rwAAhKeAAIeQAACIIOAAhjFAAIG88AB651wAcfr0AGdj1wBbprYAT1TaQEL+7OA3KFCgLDzJ6CKJtmQaO3eGE17xWQ3mV5QJsBVvBo52ckRO2VDyv4wZgbPfBw0GY+YimZ5hGFeUEiOws5HCmnkkCI4aTHCXYlG3A8/W7OnyPWDI/Fh+X38awbc/zJsxH/WQyW/+Gu4X/7Jw+//1TUX//sMO///icH///ek////lw"),
  padded 70 3072 1 8 (h6% "gAAAAIAAAADAAAAA4AAAAQgAAAEwAAABXAAAAYgAAAG1AAAB4oAAAg6gAAI3kAACW2gAAng0AAKMCAAClVkAApMIAAKEmEACakHgAkT68AIWamAB4MgMAaarsAFq0PkBL9lHgPgTHMDFTt9AmMXbwHMVLABUSsx8PABvZCl+B94b3dLgEiyh9UuC8TinFVboxDyi23J3PjGtZe1jwMYUkJlrOQ1+OOteBl238ayPTvrUF83RX8Pyx2oh/MlK4v9JDwR/2ymRv/ldqZ/+8rSv/9sqF//7xdP//5vp///4+v///6g"),
  padded 70 3072 1 7 (h6% "gAAAAMAAAAEAAAABMAAAAWAAAAGMAAABwgAAAfgAAAIugAACZQAAApigAALHoAAC72AAAw2cAAMgOAADJYkAAxyKgAME/IAC34BAAq2UMAJxfLACLhV8AeaRXAGeMWABV/x8gRaBu0DbrJJgqK/fIH4H/YhbkLtMQKkasCxdmLIdke2bkyTHN8wKNjVHW9kvZF+0+5qH2gO5bWXXWMlDY6hsgOwCOWeMOR3kDKrvXZtsd9JTUUv0D/cB/R8lGv9de+t/34tLP/o0DJ//Fqfv/+BZJ//8Zev//6tt///6HP///7Y"),
  padded 70 3072 1 7 (h6% "AQAAAAEAAAABYAAAAZAAAAHIAAACBAAAAkQAAAKGAAACyAAAAwhAAANEYAADeXAAA6SoAAPDQAAD0vQAA9IPAAO/uQADnBQAA2hNYAMmkwAC2epYAoXw3AIuiowB14rEAYRiGAE33FSA8/ZOoLnPG7CJs5IQYz7t7EWIzp4vV+igH1GoqxQhJwiMkn9VR6I4ujSCYflSmB6l7XSlmMbMUrHGbbkuCzncuCteDUfwL2snxKfWdlCz9Tq47f1sgA7/b7h4f+NrvL/68APf/zXkb//kz+f//O6D//+4if//+xD////C"),
  padded 70 3072 1 7 (h6% "AQAAAAEAAAABgAAAAcAAAAIAAAACUAAAApwAAALqAAADOwAAA4oAAAPWAAAEG0AABFaAAASESAAEoaAABKwMAASh7QAEgrkABE8fAAQJCQADs4MwA1J+4ALqffgCgC4oAhgCMgG11pUBXK0QAQ6GbaDMXMQgljr6iGtqOtBKq5AiMnO1syEgs8KVI7lYTRzT04fo/BGUpO0DIqgsxKV7vA6Wz0l5CW7k3Ug6TCLh3jQghe93zYAH2kneS/ZMjS39ssH2/4AiUn/m4Ow/+5Ypn/9RQW//6LAH//1kC///w7n///ve////yw"),
  padded 70 3072 1 6 (h6% "AQAAAAGAAAACAAAAAkAAAAKgAAADAAAAA2AAAAO+AAAEIAAABH4AAATWwAAFJUAABWYQAAWU+AAFrrQABbCsAAWZdgAFaQiABSDRgATDsSAEVcZAA9wccANcPUQC27aKAl+j3gHsSz2BhNiHQSs+ZKDgPMSQo4c8SHQBYlhQBVRUNakfWCL6NokWKa+rDaerqkgvWeqUxvUB4rfYgTGClrjc0iB7CHABXCE6tO+TXlhU6s+De4/X3cpEk/dE3Yn98eS4/47ASH/p7ik//Cd9H/9o+g//7AR3//3II///zS3///yI////1A"),
  padded 70 3072 1 6 (h6% "AgAAAAIAAAACgAAAAwAAAANwAAAD6AAABFgAAATOAAAFQwAABbKAAAYYwAAGcOAABrYAAAbj2AAG9pAABuu4AAbCRgAGeuuABhgcgAWd8kAFEeAQBHpBAAPdzjADQw0MAq/JlQIorNaBsPu+wUqDCKD1rdRAsb4lwH0agYBVoq1IOP8bLiTh87yXNQbFzjQOFGh115Ek6LvjmsdBlkGJRF8S1N5W03ERgCO7GET13npV9Q+OWme34QUAW/gn0TX+KxRe/5vfSn/spTE//KehX/99tS//7ubX//4eG///1TX///0a////2g"),
  padded 70 3072 1 6 (h6% "AgAAAAIAAAADAAAAA4AAAAQAAAAEgAAABQgAAAWYAAAGJgAABrEAAAczgAAHqEAACAlAAAhQ8AAIekgACIFwAAhkKgAIIhEAB7zgAAc4YEAGmjUgBelrQAUt5YgEb7JIA7ZhXgMIcCYCat0LAeDt4YFsK3uhDIyhsMDEENiGoZPUW3YQLDxtDcYm0sQ2mELWEA7AbutIu66atQnkTDLWPt9Nj7QXwtd8mZhyEwXeO3Vp256Z7q6vmFziB+P3a0P49Q9p/l5VYP+nhwt/7wkZv/0Xcx//j6OP//Ff5//+ZyP//9v9///9kv///+A"),
  padded 70 3072 1 6 (h6% "AgAAAAMAAAAEAAAABIAAAAVAAAAF4AAABoAAAAcwAAAH3AAACIEAAAkYgAAJm8AACgQAAApK8AAKawAACmBIAAopCgAJxd0ACTnoAAiKsEAHv8JgBuIYMAX7W3gFFRhgBDf6PgNrK68Cs+txghVfxQGQp0qBJR1gQNDBcICQrebwYYyNsj/6HBAo0Hl7mVUdEs9N1G9pAWKgZSqusfLk7wyxlfQB0NoBgL1zCI7Fu81rYV63hFwPoaamh+atMNv5sB7l/oyhsv+x9m1/8SgdP/15zl//n0XP//ODF//+pbv//+G9///9+P///+Q"),
  padded 70 3072 1 6 (h6% "BAAAAAQAAAAFAAAABgAAAAbAAAAHkAAACGgAAAk4AAAKBAAACsYAAAtzAAAMBIAADHGAAAyzAAAMwyAADJ5QAAxDngALtRQACveyAAoTMkAJEXTgB/24IAbjqwgFznoMBMf0QAPX4tcDA6U8Ak4YAoG3wXGBPzSR0OGVjUibKJN4Z9ccQEOc+kAq1afLmmjgIE/ask0JRjH1FUrCK/LzK+eVm/TN/NxnXZpz8CrivB+wIV7S7NKvqi3L9+kkgRv6WNRt/rYEuP+7NWJ/8wUFP/3Pbt//rMOv//VXJ//+2sv//+aR///+TP///+g"),
  padded 70 3072 1 6 (h6% "BAAAAAQAAAAGAAAABwAAAAfAAAAI4AAACdAAAArQAAAL0AAADMIAAA2jAAAOZoAADwPAAA9xAAAPphAAD50YAA9TGAAOyHQADgEwAA0EwgAL3aWACpiOgAlDY9AH7B2IBp+qUAVo/pYEUGljA1s/EQKL2/wB4fRMoVsbyXDza1yApin+QG5jO7JHXPRBLOYrTRuAH4mQaAzaaYqeDfVqXYQ7ARL/caHD6nLetAomdMxIDLxtLIJe7IJzT7IRktfrZ2aD+vIqUf7bTYz/w3cHf/SrKz/+GpFf/7iAL//26sf//wgr///qqf///pT////r"),
  padded 70 3072 1 6 (h6% "BAAAAAYAAAAIAAAACQAAAApAAAALgAAADLAAAA3oAAAPFAAAEDIAABE0AAASDgAAErOAABMaAAATORAAEwroABKNsAARw7wAELOwAA9oKoAN7wrADFhewAq1GxAJFb4YB4kOPAYbF/wE1IezA7psIgLOXlHCDvzUAXieeLEGHL+wsZhMIHUgbRpLMBysLvxflhyX1ApQ9FuCKc3rs4WJLN9TDoEtradTnnbg4pHtdZtClTy1YyEfBCQ+j7lKtWftdLcz+3wWBf78i6r/ysMaf/YdBz/+W9Of/8KbD//4Q1f//y6L///uGf///tD////u"),
  padded 70 3072 1 6 (h6% "CAAAAAgAAAAKAAAADAAAAA2AAAAO4AAAEGAAABHQAAATPAAAFIoAABWvAAAWnIAAF0PAABeZwAAXlVAAFzGYABZuiAAVUTgAE+PMABI03IAQVm7ADlyKgAxboRAKZvUACI8ygAbhYv4FZlYkBCKIAYMWeWmCP2AkAZgLYnEZ1wQIvYzc/Hwcj3BPHd4iMRwnbh2x/NcRgJ/LihCZyxWnbSmDG5LMcaywoNzi+GqZdl9Vnrz5MLrfGiJqD7/0cKfvVQqr+/kXsf8aacT/0ULyf/djmj/+lPNf/8tgL//5a8f//09L///xAf///wD////w")]
def p540x79 : Grid := ⟨130, 55, 71, 75, 8, 92, 540, 13982, 10000⟩
theorem ok540x79 : p540x79.block v540 540 70 79 33 g540x79 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x112 : List ℕ := [
  padded 70 2048 1 7 (h6% "CAAAAAgAAAAMAAAADgAAAA+AAAARgAAAE0AAABUQAAAW0AAAGHgAABn6AAAbQAAAHDsAABzaQAAdEYAAHNewABwpkAAbCZwAGYC2ABedfgAVc4GAExm8gBCo0KAOORUAC+C+QAmyVvwHu7MuBgV1SASTJbeDY8hSgnLLVKG5JBlBLm5jKMnq3+iDRcB8Uxu8bzM/syYey47U0gtYqGpR9RvlxNAOwygn122xzsUW5PFN/XcXIkq9ODBMXy5jpW/GCZ1H8Qe1E/xpO13/NPlg/9b9z3/4gQk//sZzn//S6O//+mhX//9q8///83H///8q////8Q"),
  padded 70 2048 1 7 (h6% "CAAAAAwAAAAQAAAAEgAAABSAAAAWwAAAGOAAABsQAAAdKAAAHxgAACDQAAAiNQAAIzSAACO9QAAjwgAAIzqAACImGAAgixwAHndeABv/TgAZPI6AFkwJgBNLsKAQWCzgDYrKOAr319wIrajqBrRGcgUNyS8DtzqkQqnOC+HcPE2RRBJQ8NbMkdSKqi4iVzE43DVq6FAf5oZOUpWD9kqSeZQF4ZBvezRbYYG2ugWW5tJNdHfEslO9cygX30EuuS/LodaH8pQF4/zOl7H/TMZs/9wU9H/5fHC//vGtn//Zbu//+0En//+Cg///9X3///9M////8g"),
  padded 70 2048 1 7 (h6% "EAAAABAAAAAUAAAAGAAAABqAAAAdQAAAIAAAACKwAAAlKAAAJ2gAAClSAAAqzgAAK8SAACwiAAAr2YAAKuVQAClH6AAnDSwAJElaACEYHAAdmnCAGfQvwBZJSGASuw5gD2XskAxfumgJttyKB3I3gQWR3pIEEFAqwuQDuyIBCwJxWpE3YOQSOjCSNq1wW1Ne0jeX2nAg/9wbkx2ruUrRfUtl/WXXo0AQiyW7Z7H06JfDvXhm5CY9qcgK31Jwrq/QuaEX8/mum/0pR1n/YeMG/+CO+X/6V6Y//xcMn//fBo//+/ln//+WW///9zX///9o////8w"),
  padded 70 2048 1 7 (h6% "EAAAABAAAAAYAAAAHAAAAB8AAAAigAAAJgAAAClAAAAscAAAL1AAADHkAAAz/AAANYEAADZZAAA2bcAANbQgADQpQAAx1VgALstUACsn5AAnD6IAIqxpgB4qI4AZs3aAFW6wABF7SGAN8D/ACtt15AhB9mAGIRMLhHANkcMiBjQCJ+iDkXIcekjx1tPAmfmrJF+JvoE5ym48IhmH5dOkyVQrD3jW1hiI8TtLYRB5v+ME1upGXr54/5G7PdzBNh9iZ6Iv1WVUx/U+3qP9ewZx/3TBQP/khn1/+xg/P/83mx//49sv//yXN///pzP///il////gP////Q"),
  padded 70 2048 1 7 (h6% "EAAAABgAAAAgAAAAJAAAACkAAAAtAAAAMQAAADUAAAA4sAAAPBAAAD70AABBMgAAQq0AAENHAABC64AAQZHAAD870AA7+aAAN+dgADMsVgAt+AwAKH7HACL1oQAdjpggGHUZcBPLZ5gPqRggDBq/RgkishMGuqTNhNXTsQNjXaACUIC7gYp8qRD/9914od7WUGPJBHQ7/KmRozCOFJQpdRWLS8yy1jK3X6tWMysVxCK1RuvbC9R5jc9lPgvVSF9xBciP2aLBt/Zjikv9w/hZ/4Vyyv/oAVt/+7/IP/9TsF//5/zv//0dJ///tWP///nZ////kv////U"),
  padded 70 2048 1 8 (h6% "IAAAACAAAAAoAAAALAAAADAAAAA1AAAAOoAAAD9AAABEAAAASGAAAEwwAABPXAAAUa4AAFL9AABTLgAAUixAAE/zIABMjSAASBQoAEKwtAA8lzwANgSEAC85FIAodG0AIfB7wBvd0zAWYQrAEZF+DA15cH4KF2fdB2BqmoVCu9yDqK17wnswMQGj5Nz5DpDwWKn0ytxoGMhRPjJs0aRG4AoUrKMci4btvoZMJ3ALYJ8zzcgxPGjtWhcjehNJVj43oYAffoFSj92DVmf3bOXr/gWL7f+UVCz/6xTHf/xSnj//bBhf/+uMr//9j4f//8Fj///63f///6L////1"),
  padded 70 2048 1 8 (h6% "IAAAADAAAAAwAAAAOAAAAD4AAABFAAAAS4AAAFGAAABXAAAAXBAAAGBgAABjwAAAZgQAAGb7AABmhoAAZJeAAGEvwABcZJAAVl1oAE9SUABHh/gAP0rYADbphoAurwLAJt2K4B+qlCAZPEeQE6is3A72cEALHvqnCBFtWwW2BGuD8WlAoqeXXZG+F99ZHXzy3LImPCBsbXOyQGW/maVZlPgVLPzU68BHriZknPSbao5lAcwGoGbuwPHleo9CqT5f9mOfitCZT+EF3Xf4WxOT/j/ozf+hdfr/7cXbf/zSCz//gRlf/+6Wr//98Gf//8t7///7tf///7D////2"),
  padded 70 2048 1 8 (h6% "IAAAADAAAABAAAAATAAAAFIAAABaAAAAYYAAAGiAAABvIAAAdPAAAHm4AAB9PAAAf0QAAH+hAAB+NgAAevoAAHX6oABvW0AAZ1WQAF41EABUUkoASgxDAD/BpAA1ygDALHAeQCPtytAcaaYIFfbrOBCXDVoMPLjFCM+tKQYw2qIEPj11AtYWmCHZSkH5LNf9BLqB5hRwzp6mQpp6piZqlmXVq3BZS/hLVEZ8S7uLdBequc+smOLwE4jrewM8CL6FXsufliKfb+Q5MXf5Mm4b/nQ8Zf+tItz/8CVjf/1BdD//k0/f//Ezr//+Qvf//9QD///8af///7r////2"),
  padded 70 2048 1 8 (h6% "QAAAAEAAAABQAAAAWAAAAGAAAABsAAAAdQAAAH2AAACGAAAAjaAAAJQwAACZUAAAnMQAAJ5IAACdsQAAmuSAAJXiwACOySAAhc8gAHtFKABvjtgAYxxqAFZiagBJ0WuAPc5gADKsYYAoqJpAH+iSuBh62kQSWbLYDW8q/AmZ9lCGslcSBI6HxcMGQsgh9Tk+ETx6nUjC8bD8dTCNZETKto0ndxT41ia6kOwucC42kv2/e30nHUnTHGA28U/Cg3tuoKI+p7d6X6Bw/6/nHNV3+fM1G/6ir23/t2nw//I3v3/9oei//6LzH//zbW///oi3///bI////P3////E////9g"),
  padded 70 2048 1 9 (h6% "QAAAAGAAAABgAAAAcAAAAIAAAACMAAAAlwAAAKIAAACrwAAAtGAAALuQAADA6AAAxAAAAMSgAADCmQAAvdiAALZwAACskaAAoI9wAJLWsACD6LgAdFHsAGSfowBVVkYARui6ADmx2UAt8KtQI8eFEBs93UAUREvGDrnxSQpycWmHO7nwROL9BmM4f6JSEhqgSUyBTCTLhGqKeZrRtEb6QT8ogPDYlp/C2sxjIrHmqOQyy4XSNZHWXu4q8nkvVnvSyA4+x3pVH6nkRw/pvV8X+qEIK/7MODn/wIca//QKLH/99gm//7B6H//1Vk///sQX///hK////X3////K////9g"),
  padded 70 2048 1 9 (h6% "QAAAAIAAAACAAAAAmAAAAKgAAAC2AAAAwwAAAM+AAADbAAAA5QAAAOywAADx8AAA9FAAAPOEAADvZwAA5/oAAN1iwADP8CAAwBYgAK5mIACbhSQAiCCCAHThcABiYbCAUSIcAEGEC+AzxjcwKAUA6B490EQWVK1OEBsrzAtXpxIHy/MwhTrkWGNsVpiiL6ZpOVzCj+DUI2XQfgGowkkjUuiphXoNVxVbeeyV5nX2vc8XI44Hvl3ZbpTQ844cSHwvP1k+5I4L37J4ku/sGtTn+zw4I/7w/mH/yIfS//WgXn/+PrQ//7wQn//29Y///vYn///mM////eH////Q////9g"),
  padded 70 2048 1 9 (h6% "gAAAAIAAAACgAAAAsAAAAMgAAADYAAAA7AAAAPsAAAEKgAABF4AAASJgAAEqcAABLygAATAsAAEtNAABJiYAARsVAAEMR8AA+jQAAOV4wADO0+gAtxWAAJ8Q9ACHjq4AcT8LgFywTkBKSFAgOkJzgCyxkcAhhUC8GJFh8hGWy50MS+bviGRUu0WW+grDoi5GYk4TY1FtWyQQ3N10mIJsl7dLSaulqoaF6NeIZGNsxyNLZtHs66OV27ph3FOPWPSRwaR8hTepvv9dBR+6UKoP7j/Q1/vHxJP/Ecod/8+b6P/3BLV//n3uP//GER//+Fkv//8gl///6nP///45////1P////Y"),
  padded 70 2048 1 10 (h6% "gAAAAMAAAADgAAAA8AAAAQgAAAEcAAABMAAAAUMAAAFUgAABY4AAAW8gAAF3EAABerAAAXmMAAFzcAABaFIAAVhngAFEIkABLCngARFTcAD0ktgA1upgALlY0gCcyHwAggDIgGmb2MBUAP7AQWRFkDHKiAglERXcGveNJhMqeawNTW9oiQOjnwX2bmDD2YUGUm0Uzxl+H+Pk5ZuOWIbP8vxNZ7Dcq4GI6lf3xpTs9mj05uUTgEOdP3T13wkqVvWCxQZ81FpEPxfV25/Bao3v8Cyyt/xEBlP/LsCF/9XPHv/4Okl//rRpv//OnZ//+Yav//9EV///7fv///6B////2P////U"),
  padded 70 2048 1 10 (h6% "gAAAAQAAAAEgAAABMAAAAVgAAAFwAAABiAAAAZ8AAAGzAAABw4AAAc/AAAHW4AAB2HgAAdQQAAHJdgABuMsAAaJwgAGHEQABZ5WgAUUWAAEgx2gA++b0ANekSAC1DhUAlQKCgHgk9ABe2eaASUi9wDdiowgo7REoHY5Z3hTadm4OXrU1iatCBEZaBEQEEsPh8oziOWGPLbJE7mx8FIszLQ9PgRHpLHhMJZhkWfaNJBpe5vduj2OkRXrZ4ZbpMvZkCqt9HbSbPy5U5h/H4+Wv8epb9/yzdPv/SINx/9tHbP/5STF//uO1P//V+d//+ogv//9il///8PP///65////3P////U"),
  padded 70 2048 2 11 (h6% "gAAAAIAAAACgAAAAwAAAANAAAADcAAAA7gAAAP0AAAEKAAABFQAAAR4AAAEkAAABJrgAASXgAAEhQgABGNsAAQzPAAD9bsAA6zWgANbAAADAwuAAqf9YAJM1oAB9GGAAaEHHAFUrYYBEKWfANWnCcCj2dugeutVQFop4fBApDowLUfLLB77TZkUs5EFjYGqfsiavXrFWlVzg0CwTrnuciq5HxWd8qMg23Za0NlqMZo+OdqfpqRuEbLWR1XCwzPH8evV7mkHwvrCDjV+hZ3lP5t4KN/m8smP+izV1/6+aWP/wB3Z//Rn+v/+GLx//7iBv//2w9///vfv///m1////dv///+8"),
  padded 70 2048 2 11 (h6% "gAAAAMAAAADgAAAA8AAAAQgAAAEgAAABNAAAAUUAAAFUAAABYMAAAWngAAFvUAABcIAAAW0gAAFlEgABWGgAAUdpAAEykEABGojAAQAiAADkQpAAx9j0AKvLogCQ6mIAd+JagGE14wBNOK3APBBg4C25A8AiDFXIGMrYVhGlUHUMRaoFCFZtwIWIU/LDldT24kTgTIFnEzNA2N4ZjIAIByJJ7xlfKcywDVcp0wrMmXKmlrz40HOMvn7d2JIhvvMbESJ7+2LMvs+fJt+qydZv6YYfN/pwmYv+t3aF/7mrMP/yIc5//YB6P/+Xyd//8NLP//4Nx///yLv///q9////iv////A"),
  padded 70 2048 1 11 (h6% "AQAAAAIAAAACQAAAAoAAAALAAAAC8AAAAxgAAANCAAADZAAAA38AAAORQAADmWAAA5awAAOIkAADbugAA0okAAMbMgAC43cAAqTDgAJhM0ACGwlwAdSLgAGP2yABTtT6ARL3bADdUu0AroVYwIa/aUBl0rPgS0WGADZprogmc08EGo1TPBHp7TsLzkuPh5mFyETHU8Uy74DhIcMsmvEI2lqAmCIxuFWWzDovN8EhGZTFEY2iHMH3KTnAK7cDx13oS1lo+KoA0H3YLVO/Zpyi39fUvy/2In6n/b1Ss/+FBpX/5+4K//uyLH//Tcc//+Y8X//8uE///6Nn///3M////zX////g////9A"),
  padded 70 2048 2 12 (h6% "AQAAAAEAAAABQAAAAYAAAAGgAAAByAAAAeQAAAIAAAACFwAAAimAAAI3gAACP4AAAkEwAAI76AACL4wAAhwmAAICHQAB4iqAAb1JgAGUr0ABabUAAT3CmAESNpQA6FAoAMEdCACdbE2AfcfKAGJz2qBLdQoAOJpBeCmJ01Qdz5CkFOpGeA5XXEOJm8mExkoYmiQFmxdig0JikYi5SaDqYyGIiNNGz04vA+yrxhvH2As1Ouz5wkJm5FahA5wa48neR83e9R9hbXyoQB4/BlFPH7sXFg/uFWQ3+6G0I/8BoE3/ylau//WS5X/+Jj8//7PvX//1FY///p7H///ZS////FH///+m////8Q"),
  padded 70 2048 2 12 (h6% "AQAAAAGAAAABwAAAAgAAAAIgAAACUAAAAnQAAAKSAAACqwAAAr+AAALNQAAC0yAAAtDwAALF8AACsjAAApXsAAJx2AACRv0AAha0QAHikWABrEhwAXWSYAFAEIQBDTNqAN4nPQCzxxCAjpggwG7MsOBUTW3APseFKC29TzAgl2b8FrRelQ91u9QKSYeFBrBLmGQ/1NnSo1q7IZnSOPjzLcnAjS75J1BDfAwsumk9GHbMZ+0nKghW9qrhu6MrJo3g35+A9gb3/nz01NM/HkARH8IisO/wB64H/CJam/8ghCH/0TJ+//b5AX/+aM4//78ZX//2wQ///tbn///fm////On///+y////8Q"),
  padded 70 2048 2 13 (h6% "AQAAAAIAAAACQAAAAqAAAALQAAADAAAAAygAAANMAAADaAAAA32AAAOJgAADi8AAA4NwAANwOAADUjwAAyoUAAL40QACv+gAAoEogAI+mcAB+lxgAbaGwAF1A/gBN3fuAP8qvwDM/WWAoWf7gHyAwqBeCkiwRYY0gDJKIigjlBHKGJxtYxCkVMQK/5prRxqDKsR72MkyxCm32asng7z8BKaukYd4QFJSDXCtqgS8GN90Xi1S+BenCDS286nfSTHjUH689t8zPX07wWu/NDx/n8iORs/xyh7X/JW42/87/xn/10Ac//gykH/+oqA//8i4n//4Lo///waH///k8////Wn///+6////8Q"),
  padded 70 2048 2 13 (h6% "AgAAAAIAAAACgAAAAwAAAANgAAADoAAAA+AAAAQQAAAEOAAABFcAAARrgAAEdAAABHAgAARe0AAEQBAABBREAAPccgADmigAA09ngAL+kEACqjZAAlT3wAIBVFgBsYZ4AWdk7AEkTm8A6SDuALY8EgCLjcbAaKY4UEzQMag3KrYUJsEKYBqfE5ER4M1zi7x2kseHyJMEuRSSUuVcuhG8jLvFBND5GJXRsOBUVZmOLpKwh5lEP/8tfNBVJxjStOOwLBFt5Zb6EvenImd9fM5XP0g9WR/OWawP811qp/z8Mbv/VDYx/9yK1v/5Qod//tRhv//Q79//+WQv//8uh///6WP///3R////wv////E"),
  padded 70 2048 2 14 (h6% "AgAAAAMAAAADgAAABAAAAASAAAAEwAAABQAAAAU4AAAFZgAABYUAAAWXAAAFmcAABYxAAAVuAAAFP0gABQDoAAS0dgAEXCkAA/q0gAOTK0ADKMggAr68AAJX+6gB9xTsAZ4OrgFOVcgBCLh6gM1u+ICcLwBAdEb8AFS85Ig8bSyMKiagchzBFWQTLdFAjIGSWYf45OCk9/JPwwcq4zHOHh7BDaEE8poUu9NWUZgwL3YVHlml9PwNpQv7tyirszO2Ibo957mMrvhhPAV9uN65P1qP3t/TnZbP9Mj4d/1X1nv/abKB/+Ezav/6MBF//v+Av//YAF//+mxv//9QZ///7Rv///4l////xv////E"),
  padded 70 2048 1 14 (h6% "BAAAAAgAAAAKAAAACoAAAAuAAAAMQAAADPAAAA1oAAANxAAADgAAAA4aAAAOC4AADdRAAA1zoAAM6uAADD0AAAtusAAKhgQACYohAAiC3AAHeDMABnHTAAV2o/AEjGnAA7eEDAL6ztACV6UzAc4C5IFcvMDBAcgtYLqHvrCEFLBAW36Q5D387zwpEV+LGpprApDZmQMKb65N5lJ9leO/XZISLLykzTyLzjSwgmhkYKRCprQHe6lblrRkzm9GUkd3bfOj02rxvfIZlK7735iRftZeX7+wtX0f7Bsu7/tSC7f++SnD/8qGzf/1+zT//kkLf/+8Cb//9pdf//7Zj///4Gf///zb////lf///+D////x"),
  padded 70 2048 2 15 (h6% "BAAAAAUAAAAGgAAABwAAAAeAAAAH8AAACFAAAAiUAAAIxAAACN8AAAjiAAAIy4AACJugAAhSIAAH8JAAB3k4AAbvbgAGV04ABbWDAAUO+AAEaJEgA8bfIAMt3QgCoL44AiHPhgGybWgBUw4FgQNcWYDCX1ygjqfMAGZ+64BIEYywMZPkMCFcQE8V9DAfjiDhNQjkTEgFeS5Dc0vPt4nxWtqRHxb+OqJsKx5aJ85gsShur9peVyXt8A8LJ0XdLtvA+qxF65CWHvmr/Il+Il0hP3pdjB/cpfhP9zFp5/3xbuP/jUsR/+jUlP/7sKx//0SGv//jLp///AnP//+Ex///8sv///6p////zv////A"),
  padded 70 2048 2 16 (h6% "BAAAAAYAAAAHAAAACIAAAAlAAAAJwAAAClAAAAqoAAAK9AAACyQAAAs1AAALKIAACvvAAAqvIAAKQ4AACbs4AAkZxAAIY74AB56VAAbQQoAF/uQABTBjoARqHGADsJOYAwdEwAJwhuIB7YthAX5z7AEiesGA2CbxYJ2FxeBwYt3ATnnMzDWdyZIj1c8KF21JdI76sbMJXkVqBbtVkONuhk1SAvVvxSe1ECSmfU4TXADii7H3GhdatQK6rhLkWudTQbVbxeU/Ye1IwI76Pk13flB4lT+IGU0f4ICPj/g1SGf+MWlz/5vxtf/r7vL//Es/f/9f8D//55Hf//yqD///mNf///Tz///+2f///9D////v"),
  padded 70 2048 3 17 (h6% "AgAAAAQAAAAFAAAABYAAAAYAAAAGYAAABqAAAAbYAAAG/gAABxEAAAcSgAAHAAAABtmAAAafUAAGUnAABfSsAAWIlAAFET8ABJI9gAQPVYADjEigAwyfEAKTc9gCI02IAb4FqgFkvwUBF+t7ANdesgCianNgeACacFbWdYA9hfCMKqnLHhzzMikTODL6jHttoYfuGJZk7cPQAv9cc2HIzOTFCk063JgjOcNVQBFzrufcAFlf1n5thDnXlxoUd7uv+QwZ5UIdGvdxmiF9YtUMPz1lM5/KTXbv8f39F/yPIGv/NSlV/9RwGP/3U1h//mjLP/+7yl//9amv//6ZF///1OP///td////fv///+k"),
  padded 70 2048 3 18 (h6% "AgAAAAUAAAAGgAAAB0AAAAfAAAAIMAAACIgAAAjAAAAI5AAACPIAAAjmAAAIwcAACISgAAgvYAAHw+AAB0TEAAa1mgAGGoYABXgbgATTDkAEL+6gA5LmkAL/gcgCeIUwAf/YMAGWgbwBPLaFgPH1qUC1Lw5AhO5rIF+GHwhDNc4oLknyZB8y6p4Uk1xxjUbCLAhhqTolLXF/oyFYOgnaWN/dEw6+0pxa8e9XNX3Zr8gQjNnAOXBtrAEyNynQTKO17SnV52jFSPgvJ4p9oNpWP1CiMh/P8YpP84ztV/z2lHv/Tjz1/9oXkP/4gTZ//qKiP//F5F//90FP//7SZ///2+v///wd////jv///+k"),
  padded 70 2048 3 19 (h6% "BAAAAAcAAAAIgAAACUAAAAogAAAKkAAACvAAAAswAAALTgAAC04AAAsvgAAK8YAACpSgAAoaoAAJhnAACNvcAAgfsAAHV14ABoixgAW5eEAE7yxgBC6n0AN750AC2eIcAkp5egHOfgIBZcnZgQ9pwEDJz33AkwdwMGjrq5BJUEl0MiYpsiGTA/4V/x/ijhocjAjY04GlbpSq00PULvHsApzBG80WxqCIiJdZIkBzsKKknlodcgwN0iwN9zjKaUu7jIfl6Wy3ZvjfXV592g6av2I9S1/VEM+v9PRe9/1TEmv/ZHw9/98R3P/5iPB//tTIP//OlV//+J1P//8C5///4dv///y5////mv///+k"),
  padded 70 2048 3 20 (h6% "BAAAAAkAAAALAAAADEAAAA0AAAANoAAADggAAA5AAAAOVAAADkAAAA4FAAANooAADRpgAAxvoAALpmAACsP0AAnOzAAIzfIAB8ikAAbF9IAFzGDgBOF6cAQJp2ADR/2wAp47GAIM15EBky4rAS+1gIDgQFigoj8bsHL72+BPzGakNjfSKCQO6v8XeH+kjvOhAwlSfa3FsI4QQ2Z6XSn9ndD9JHJ9+KShzNtbAdBHsXWudZp2vTVN9nFjN0bpT5vAzvGx60uPzvmBoGx+DlKlv3IzVF/ZrGFv9jU4F/2k/3P/eApF/+NpZP/6bTp//v/cv//V/l//+cPP//8rp///5sv///05////ov///+k"),
  padded 70 2048 2 21 (h6% "DAAAABgAAAAcAAAAH4AAACHAAAAjIAAAI+AAACRIAAAkSAAAI+QAACMZAAAh7wAAIGoAAB6SwAAcdWAAGiDgABel+AAVFo4AEoSYABABJQANm2GAC1/loAlYMQAHinBIBfmHmASlWkYDi0JEAqamcIHxnQGBZYkQ4PulphCtdRV4dRB+6E1Xn2YyBJ56H6mk7hOe5pAL545+hxMBpEQei6byWhk0UVFa6Ey5rtOzZIVpXTWZnCWcMkGGLqieIseLhNIT2hWhOfQwAnb8fMVGfwGHcb+7sNRf7qr/r/vcFuf/Eq9z/85y2f/2aFb//ko9f/+4tT//9X0f//6cD///1df///tD////Vf///9D////q"),
  padded 70 2048 2 22 (h6% "FAAAACAAAAAmAAAAKYAAACvAAAAtAAAALeAAAC4YAAAt1AAALRAAACvQAAAqG4AAJ/nAACV4gAAiqJAAH52wABxtkAAZLrgAFfcdABLbBIAP6/CADTfaoArIu7AIpGlgBszGMAVANiQD+kVqAvRq2YIm0DyBiQzpIRLEQpC8H2kAfh8/dFLI6Uw1MnMKIXdYGBSdEuYMbzZAB1kg1vRBnXLSawybqVlDpp69PbCEZg/27DY98Dhcc/aSTsHMvceUwJ3D3VFFWfVEIUT81FcrfxvcUb/DLQMf8KxBb/xdJwf/MQY7/9UVVf/3v+z//oobf//Dhz//9yTf//7Vz///3Kf///vz////Yf///87////p"),
  padded 70 2048 3 23 (h6% "CAAAABAAAAAWAAAAGQAAABsAAAAcQAAAHPAAAB1AAAAdPAAAHOgAABxCAAAbUIAAGheAABieYAAW7pAAFRNgABMZ4AARD/YADwOTAA0CBAALFy9ACU0HgAerJNAGNpMABPHTyAPdEHQC9nE8AjqNbQGk5sSBMGL1YNe4mxCVyDZIZd1e9EPXwsgsPj3iHEAmIZGpt6bK0I25Znxzj3PP3wiiMlOYpT3tCAKwhXhWYFs98TPG+UJbbeUQbllLYAdszqNLzrVc/fAp8077IZ/bfpJQbr+Z6Kkf5PeLz/k8Edf+Z/V7/6XmOf/tcnz//HVOf/9gmz//5mXf//xGb///g0f///E7///+Qf///7T////n"),
  padded 70 2048 3 24 (h6% "DAAAABgAAAAeAAAAIQAAACNAAAAkYAAAJRAAACU4AAAk/AAAJFoAACNWAAAh9IAAID3AAB48AAAb/JAAGY7IABcDhAAUbEYAEdooAA9dCoANArUACtZB4AjfuhAHI/YQBaS8AARhEygDVb+bAn3U3oHTT1CBT6U/QOxELECi8wIobhZRWEjXkcAvM0BvHfNqbJKcylaLVEaaZsGnOwPzFT96Q6lWVUYsghi0T06TYgi+MbR+IB5buP4TLnbbiGd39k5z0rxT+fGNYPD7lmMZfrbHfL+ktOcf5/1lb/oINsf+moTr/7GbLf/v+BL//PX0f/94Kb//6lRf//zeD///l5f///Ob///+ff///7j////m"),
  padded 70 2048 3 25 (h6% "GAAAACIAAAAoAAAAK4AAAC3AAAAu4AAAL2AAAC9QAAAuvAAALawAACwjAAAqKIAAJ8nAACUU4AAiG+AAHvMgABuwOAAYaPAAFTIRABIeUAAPPWjADJt+AApAxoAIMYjYBm5gUAT0vQQDv4veAsfyfwIGCs/BcY3Q4QJhfLCxAy2Qds0LhE4ZTRYySQ2wH7X+uxOWc1qL2oLkRwef+TQWaJtSVOq00U5R6v64BbfWY6pfF7Uu1WTcAOMsrpLw+8eCei+b1oCyPfLXTQr8AfFqftgdAT+ugJ+f6rYfb/q+oJf+x1ur/7vpGf/yLBT//WWCf/+McL//7bBf//1er///qLf///WT///+rf///7r////m"),
  padded 70 2048 3 26 (h6% "JAAAAC4AAAA1AAAAOQAAADsAAAA8IAAAPGAAADv4AAA65AAAOTgAADb3AAA0MYAAMPWAAC1Y4AApc0AAJV8YACE3oAAdF7YAGRg6ABVO6YARzWrADqCrgAvQqiAJYJsYB09hGAWYROQEM9NrAxjJM4I89CBBlflW4RnzUEC/4p2Af/HxkFOSjE41eQ1fIYPm6JSUZa1MYf1Ph02x9FQ5glBSZe3SxVZJ/Ki7oEL/ZTyeVrXXuCGcRRH9Lq1e0KeMTAb72f5k8fQGtuD8ZBrWfvZOJ7+3Ts5f7SOxD/tgJGf+7sNT/8TmDf/0FGL//cVhf/+dvL//8Iif//3Kz///twf///c7///+1f///7z////l"),
  padded 70 2048 4 27 (h6% "GgAAAB8AAAAjAAAAJQAAACYAAAAmgAAAJnAAACXwAAAlDgAAI8sAACIvgAAgRAAAHhUgABuwsAAZJqgAFofkABPleAART7UADtVVAAyCzUAKYc/ACHkHMAbMDTgFW5vsBCXrXgMnMDgCWisQAbi5j0E8XFDg3qfiEJmbPghn2gvwRMw51Cym+fccZHu2EbAUUErMGi8GdcKfw8ojV1IuS7ilO2aGfK8QzkhfkpB/s2Exv9s9Dd6uQxBN12MyiGvKwwwx7p/e9PqPvs1+XyCxP4jped/fovkP96jgF/34CQv/iM7V/+ZlDv/63vR//wwnP//WS1//+Xqv//8TF///4YP///xN////ev///98"),
  padded 70 2048 4 28 (h6% "JAAAACoAAAAuAAAAMAAAADDgAAAxIAAAMMgAAC/kAAAugAAALKgAACpmAAAnx0AAJNxgACG4IAAebzAAGxbwABfEdgAUi1QAEXy7gA6mssAME58gCcoP0AfM1TgGG1kQBLInHAOLldYCoHulgejewEFckX0g87FC8KcDPYBwLooASdc32i+f4cMeGMUkkqM+HktPupmGuuZow+1Yyto/qVgtQ7AN9rLjU/9hRkattBxDiFuKZVdOYc/et27vR7vPDoPl8CDTvPsQd3F+iCVCv5VWud/jNOav+KEgZ/43ldv/mBU1/+nT1v/7lrV//y+zv//cnR//+oDP//85d///5nv///zZ////hv///98"),
  padded 70 2048 4 29 (h6% "MgAAADgAAAA8AAAAPgAAAD7AAAA+sAAAPdgAADxcAAA6RgAAN6UAADSEgAAw+gAALRsgACkBIAAkxogAIIYkABxZoAAYWD4AFJXAgBEhpwAOBrvAC0sBsAjv9xgG8yFsBU7MMgP65JcC7dpvAh1yQ0F/eTshClFLsLVSPDh5ASjYTyQXejK5e0Ef3E7Zk5z4xwvV3s8nANGuxBCtx3pQ9EJ1S+BydLai2Nxi7kHOtNDoD1vUgt1Ofw2yl3oDGhPTFFGN8YarrPuHOLN+rbQkP6Ch3R/mbUsv+X9kx/5wEAP/pY65/+zVXP/8Nm9//05gP//iBx//+1/P//9Zx///6qv///1R////kP///98"),
  padded 70 2048 4 30 (h6% "QgAAAEoAAABOAAAAT8AAAFBAAABPsAAATigAAEvcAABI1AAARSIAAEDdgAA8IIAANwlAADG4cAAsT7gAJvAoACG4ugAcxKUAGCo/ABP6OsAQP0+ADP5XEAo2y5AH45XUBfwOxAR1FpsDQiefglZNHsGk7yHhImo2AMRx6XCCQkKsVKh4bjXtOpshqydolJr+qYxdReuHRtrklDPMiapiAvktU+SHdLpG6thkhvictX24VFwa4EpOmprm94Re2RvW0AUp8tBE5PvzyIx+z8gYv6rNkp/pTjdv+kSbt/6hzfP/sVaR/+9xNP/8wAx//2icP//mn5///Buv//901///7hv///2x////mP///98"),
  padded 70 2048 4 31 (h6% "WgAAAGEAAABlAAAAZsAAAGaAAABlMAAAYrAAAF88AABa5gAAVckAAFACgABJt4AAQw+AADw0gAA1UKgALoycACgNMAAh8cUAHFMjgBdCvAASyoMgDu1Q4AunrzAI8PxkBry8vAT799MDnoLaApQe54HNW9MBPDjm0NSE6MCMBR9gWm7fXDlAwkUjiEdQlZ7bQ0zmuzEHjWlmVFbpE2Jy71ktW8j64r3VpWpmE0v+NiQGwNxeFGputLhtd44ddDPaTFe99AG1IPxXoxp+7uSZv7QFAB/r5RFv+vSxl/7N5DP/u7P9//G4hP/9N15//38xv//qjV///Lsv//+Lp///8QP///4B////nv///98"),
  padded 70 2048 4 32 (h6% "eAAAAH8AAACCgAAAg4AAAIKgAACAEAAAfEAAAHc4AABxIgAAaiQAAGJogABaHsAAUXqAAEixUAA/94AAN34AAC9wBgAn8TAAIRxPgBsC2cAVrQlgERqY0A1D+dgKG98cB5Ds9AWPZr4EArXOgtav+4H4j3ehV5hAUOVwetCWN5XcYGuW5Dys3u0lb3J1FqYr+M1w9RVH09LM5HmvBVqDkW2FY3u7GsFHP7BnkAxytsKXs5ydrGGOzT9SB5cyyDvdheax9RowEvyypoh/Cwo8P7xL3R/uM/Tv+5CDB/70nnP/xL3h//OxgP/9net//5J2v//t4R///UEv//+ep///82P///5B////ov///94"),
  padded 70 2048 4 33 (h6% "ngAAAKYAAACogAAAqIAAAKYgAACh8AAAnDgAAJUMAACMoAAAgygAAHjgAABuBcAAYtvAAFelUABMorAAQg5IADgaFgAu7bwAJqVkgB9RcwAY9xDgE5FiAA8TP2ALaUCECHvbogYxbZ4EcAIJgx7Bp0Im+42hdMlhEPdZLIig7b6cZql2lEA3USYnY6rcF7J+e838vssoGn3fxJxRz7KUAqMdawkoZsShorlo//v8N1qrtNzaNTZO5Gt9F5+3UkPghkwx9h1Pvv0GHLl/JKlJP8PGbN/wRfZP/BtBR/8W2gv/zKxp//VpcP/99p5//6MCv//wt1///bKv//+up///9WP///55////pv///90"),
  padded 70 2048 4 34 (h6% "0AAAANcAAADYgAAA1sAAANKgAADMQAAAw9gAALnMAACuSgAAoZsAAJQMAACF78AAd5rAAGlgUABbjlgATml4AEIqnAA2/NIALPx2gCQ3VkAcrcOAFlRt4BEWwEgM2YFwCX103AbhxkAE5hUQg2wIX8JYYxihk58EAQoffRCsEtY0bRt1LEPYRjopYHGXGMFYzY6IyXyIYMEiBL5/SkKkHOPxcmBoTMfdtMVqYEP6N+swgJ0TTdau+h0PR6ehiXvjSwZJ9wqMUP1R9i5/O8Zcv8p49d/yHSJP/JWzR/802Dv/05KZ//blWv/+Qqp//7EYP//zHR///hHP//+75///9wP///6h////qP///90"),
  padded 70 2048 4 35 (h6% "ARAAAAEVAAABFYAAARHAAAEKwAABATAAAPVAAADnVAAA174AAMbdAAC1FYAAotLAAJB/4AB+gtAAbTiYAFzw7ABN60wAQFUhADRJRoAp0M7AIOTVwBlxKMATV2zYDnJy4AqZayAHorw7BWZTJAO/Vx6CjUAxAbReQ6Ed6bgIt7usoHPMr+RHlZZzK2jPTRnUSZNPFd/ACKcChcTgajLCs/kbyXmNhH7LASgoa7OFtTh1VCHdSXlsTw6K+fevB49z5dyg+fflDcb9l091f1DAyT/QgcPf88KUr/0Cbmf/T0lD/9mcff/4L4D//oRIf/+9KT//9Scf//5iL///xxf///hb///+xf///6r////c"),
  padded 70 2048 3 36 (h6% "AsAAAALKAAACxQAAAreAAAKhwAACheAAAmSAAAI+aAACFJgAAegEAAG5uAABisGAAVwqwAEu6wABA92AANu4EAC3BRwAliCYAHk4YQBgT3IAS0OOADnUkUArrJ+QIGhq0Bee32gQ57SkC+CO7ggwlhiFio4Jw62h7oJlJrRBh6GzePVdpLSWzbdwWvAXsTXRizufRWHc0dk2ZWoDhrPlhua30wEB3N2cCykg2e6CB3HwVl26+M4hHkM3Mw9rxCVn0HKlG/FZA/H7rE0O/sc/iX+ryqS/6nBzH/rERU/+zMkX/72zc//yl83//XjM//+O0H//7b4///1K3///oI////L3///9w////1X///+2////2w"),
  padded 70 2048 5 38 (h6% "5QAAAOWAAADiQAAA3IAAANSAAADKiAAAvvQAALIOAACkIQAAlYAAAIaAAAB3dwAAaLZAAFqH+ABNK+AAQNTYADWnfQArubmAIxNWQBuvXqAVfizwEGfeAAxO7UwJErzCBpHZHwSr19IDQrykQjvkP6GAfPIA/Z/02KQiHzhoM+V4QOaZNyepAAEXyJnvTgAtsSgYA0A0mPgDcpFeVVVpUf7ew6MoMGh4OL23FvptnLpoYe7WSAg3mcCC694iej31NFVQ/LHUT38Ht6u/ulnf3+1eZS/7QsGH/ttx6/+9WtH/8bZQ//0hNX//dlm//+gVH//8Kk///28X///sA////TH///96////1Q"),
  padded 70 2048 4 39 (h6% "Ak4AAAJMAAACQAAAAi4AAAIWgAAB+pAAAdroAAG4SAABk3wAAW1XAAFGtQABIGnAAPs7wADX2cAAttWoAJienAB9fw4AZZzCAFD7WAA/gJnAMPotICUj/BAbrrswFEYDWA6VlooKTYxwByVK7gTdUetDP/yPYiFrbqFe0rRI3WZ3KIkYQTJTThmWMa9hG50YdScQvJF+6XZecnVDCppS4Wlz4Y3PdMLTvAblb1Vz07nqfWwd2bIDj0QnA9fCKr7z7Glz9foKWKL+QzFef4QFc7/fDJyf96wyj/4BSyf/jGsD/+dh+f/7FkL//xXqf//Xlb//+Y7f//8Nb///3mf///sj////Bf///6r////Y"),
  padded 70 2048 4 40 (h6% "AvgAAALvAAAC3AAAAsDAAAKfYAACeMAAAk3QAAIfqAAB70oAAb3LAAGMPQABW6ZAASzzoAEA8YAA2EMoALNekACSiwAAdeK2AF1XJABIt1hAN7egYCn5w0AfFQdYFp1x8BApztYLWESgB9FmZ4VJ3G4DgtkMIkmfqjF2Z/Pg6uLPIJCbgK5XYR6LM9WhzR4yoCeRSRnKKbpKAhVi3iAS79t0AZQnndbWbY2zcHAZO7paORFeBDxyL1O6+ZfHpTHT7kJUXfqi8y7+cjx8f5HYWD/i6Y6f+LJU7/5DAgf/m/Kb/+rUYf/7zWz//zlNf//d6L//+pif//81L///47f///vD////Ef///6j////X"),
  padded 70 2048 5 42 (h6% "AegAAAHegAABz4AAAbvgAAGkcAABiggAAW04AAFOsgABLyEAAQ82AADvm4AA0PCAALPBEACYgkgAf410AGkevgBVVRMARDQQgDWnXoAphySgH50RwBephjARaG/EDJWF5AjvrikGO3C+hER/NkLeZjjB5JCf8TnJeHDHaobkfGAdzkwjH+QtwNpbGv9280+mIYKI6irElP6K+ILA9/QNfu1+hs0g+ltsf/z7uL4C051hroWvFfzhN7EWpgPmWC+59/lF4v2WttV/Tk89v88a61/zK+0P/My91/8+Rbv/1Ll5//bnEP/+NTh//6u1v//xoJ///bvv//+rJ///9BP///4h////jP///9Q"),
  padded 70 2048 5 43 (h6% "AnEAAAJhgAACSoAAAi5gAAIOAAAB6igAAcO4AAGbjgABcooAAUmKAAEhX4AA+sjgANZqAAC0xiAAljxMAHsGTgBjOeIATswXAD2WPoAvW/WgI9GiABqi0sgTeA8YDfu1lgndu9EG1j3+hKbvewMbk4LCCbMkYU/KMHDUIjHMg4qLklASEIEv2uydHBcpidAzdGYJL4VHJR+SHkLQN+pJhb+HxtAUpbBtvCFQOT233N2Tbv2vKKfzR7fTcCPorgPN+L/0oP3V6hN/YYO0v9SrF1/0tEWP/TNFB/9XnQv/2qEN//gx3v/+eO5//7icP//z5t///hov//+5B///9eP///5R////kP///9M"),
  padded 70 2048 5 45 (h6% "Ax4AAAMFAAAC48AAAryAAAKQIAACX/gAAi0YAAH4oAABw6kAAY9JgAFcf4ABLCzgAP8NoADVsZAAsHm4AI+YdABzFEAAWs0UgEaDVwA139OAKHvrkB3pXCgVuQ28D4CZNAreU/wHe+SpBQ+CK0NcF7XCMJN+wWaoAJDhQOkAiuEvZFQRuGwx+evTHS9aWJC//bZpc/uwhT/voVLfDZ8ljFWpWtLpFDhu6QB6ObZgN53CGVxPOgo2J74OABvq0r0p+XUDiv4PGPF/csR0P9mhcB/2D8SP/Y1wN/9tvkP/37/Z//lOvv/+stV//8OQP//10Z///mkP///Eh///92P///59////kv///9I"),
  padded 70 2048 5 46 (h6% "A/oAAAPTgAADpAAAA22gAAMxcAAC8SgAAq4oAAJp6AACJcgAAeMdAAGjGUABZsSAAS7x4AD8OogAzvvgAKdZggCFQmcAaHjGgFCbkkA9MMagLa+U0CGJtPgYM0lsESkAZgv0Vx0ILhNXBX8tmUOgfMpCWX1yEX6Lwnju3FhEkm9fQlgn88k0INfMnkmO8hFMgW+Jt++otV/TmVLtkGhJkrsAZtWjcvdwCPOKuikEh93uHlqPSlH6B8PYpFPszU2J+hr4Uv5DI3l/gluVv94VRJ/3RV5P/d019/+BL0v/5Ddp//pFiv/+5KZ//8zsP//3ch///quP///OJ///+Jv///6d////kv///9A"),
  padded 70 2048 5 48 (h6% "BQ0AAATVgAAEkwAABEhgAAP3gAADolgAA0q8AALyfgACm1gAAkbogAH2mwABq54AAWbZMAEo6OAA8h6UAMKFJgCZ6VwAd+TKgFvqiMBFVDgAM250gCWD1dAa5ed0EvPUnA0evz8I6/PYBfVRdUPoUmrChCZugZdGRWj81+iAmiR8xFxLeug2SrV0n2M1kRHXuZfp+sYkhX73WSr7oXSJmOK7Ktg+sEFxGhU0upT6a94XRndvWW7PR8kvHrPunNsV+rHB/P5yFrN/kFLiv+ILKh/4VtWP/iMuR/+SHmP/6BSN//sZiv//DyZ//9TZv//40F///uMP///WJ///+Zv///61////kv///88"),
  padded 70 2048 5 49 (h6% "BmoAAAYZgAAFvUAABVfgAATr8AAEe7gABAmoAAOYAAADKOcAAr5PAAJZ34AB/O0gAahugAFc+hgBGslwAOHBHgCxfVsAiWD+gGil9oBObYlgOc9WMCnmG+Ad2cGsFOZrEA5gsN0Jt1XzBnLzf8Q0KV4isN0KgbEBenELSadwogv7WGCCL/c4eoPOIH3Rn9JiaDIqPN9P5Z2J8VsJV20NnteLctq/ualyHpsBuvs3sJ49+PfvZ4qIx84huQPwR3vB+zuNyP6csQN/nOhcP+WWVJ/5Sc5v/mDql/+g9NP/63FF//vQvv//M59//9ubv//5+N///xGv///cx///+nP///7J////kv///84"),
  padded 70 2048 5 51 (h6% "CB0AAAesgAAHLkAABqXgAAYW0AAFg+gABPBAAARerAAD0cIAA0vSgALOw8ACXAuAAfSlYAGZFIgBSWoQAQVSnADMJ84AnQRygHbZXMBYgWLgQNMkIC6vpdghDU70Fv8tvg+4z0QKjyv5BvdR54SDfjRC30x1QcuJC5EaEpykqhQ/3mTCc4c6qzQGoZbUyVLrT48KfacnJbtJT2sWliANpI35yN0iIhpzFOhMu1sv1F5iCchPdJjCp9KthTPxzLel+7hjQP7DBBh/qCYRv+i7C1/6H9dv/pbsV/+t2Mv/7lfl//xtuv//Uql//+FSP//68Z///ziP///iR///+xv///7Z////kv///8w"),
  padded 70 2048 6 53 (h6% "BSCAAATSQAAEfIAABCFgAAPDAAADY0wAAwQYAAKnLAACThaAAfowwAGsjCABZe+AASbT2ADvZvwAv5IUAJcDmQB1O1qAWZeegENiMwAx3IbAJEoH+Bn4WtASRTbSDKH8UAiVQOgFurK0g8HAXeJrc+bRh+LaAPOD5yyUpJASWSRodjSJFL+eb+E/kVffvAm5l6UVXr4PCuwxrdmRubyq1QgiaG+1Slo5/4clHdri6Y9B63lnwF+DO+twdTH5mO3U/hUQLX9y2GA/2R/Jn/XEhC/9br6n/2M5K//cjlX/+G46//56hn//tp4///MWn//94e///6yH///zY////dX///9w////yA"),
  padded 70 2048 5 54 (h6% "DOsAAAwUgAALLgAACjxgAAlFEAAITQAAB1jUAAZsxgAFjI8ABLtFgAP7QsADThvgArSiMAIu7vABvHhAAVwtbAEMlygAy/kHgJhxuwBwF9ggURGqgDmnSDAoTrncG7Kc2BK0B6IMaLapiBaZ/0UtzsljQemjQgNEdPE4zAtwupc9jm1nczY/ExpAI8YNhxP41Pnq+9JcpfSa95sv1fTFr1RIsuGVQEd027L5vAqHuV6jPjpvi/RNp9q6Bqv0drnN/JDdiP8Eyy5/uz64P+4EMJ/7hBpv/u/pZ//C37P/8wct//1ouP//g8x//+pFv//8c9///3QP///qh////Bv///7p////jv///8k"),
  padded 70 2048 6 56 (h6% "CCCAAAePAAAG9MAABlVQAAW0AAAFE+QABHfWAAPiYwADVbeAAtOOAAJdJ0AB80SgAZYuIAFFvIABAWkAAMhg5ACZmngAc+onAFYWCEA+5rzQLTTiuB/yzGQWMo2iDyi+GwoshF+GtZaBRFjfYcLEZ6+RuwWosRA1REikWPWUYYWLJDjkGTigpBmtEm2dx6o+frGlnIMwYwgOYQGd6Vgs2jHk6nHTRYe61mFjXi0i8u9gSl4nyy0Js+8iwQX6z/RE/ncZGn+QbTA/4acQX/gcqO/+C6pn/4omo//lsPn/+nO0//7mF3//y4g///bfX//+g+///8VX///20////jn///92////xQ"),
  padded 70 2048 6 58 (h6% "CjIAAAluQAAIoaAAB9CgAAb/cAAGMeAABWtkAASvCgAD/00AA14UAALMo+ACS6LgAdsh0AF6rOgBKWKkAOYNqACvP8eAg2wOAGD+GuBGbZUgMk0LcCNUGGwYZRF6EI7aRwsLqW+HPZyFBKnxW6LznuJx1eC38R8eB7isa9YwZcigcTsVMbohvQAuUvZrAgp/QgTFukq1kxVYZamjqWsE3Jr16HLNmqI7OI/3XlJS1O9t4EmHz/UIc/DBJfn7Vrf0/qEg2H+c+by/5TuK3/kV8m/+TCqn/5n8K//pXlX/+0HY//8Qf3//07E///hVX//+wc///863///4E////ln///94////xA"),
  padded 70 2048 6 60 (h6% "DMcAAAvAwAAKsmAACaGAAAiTKAAHjBgABpBuAAWjuwAEyMgABAGZQANPZIACspjgAirwiAG3ingBVwmEAQe2iQDHomeAlMXEAG0cf2BOu8UwN+IgKCcBqYgaxOFYEg8VQAv5ZbsHzYG7xP8ZPmMk3WBh8bBZSS5yjGy0qf5Uahqn1j1J8Tmi1bm6U34qb2q/ETPl12zh0yJBI9GpNVMi3un5RnO7rzg7lUj9XnUyky96hybX1GD5y/I9uNH70aEK/scykX+oQ4y/6G5O3/nzIu/+hQI3/6fYK//skMH/+/Pa//803n//2qS///mR3//+9c///9aH///5G////nX///94////ww"),
  padded 70 2048 6 62 (h6% "D/cAAA6awAANOCAAC9XgAAp6YAAJK1wAB+3AAAbFlgAFtfAABMDXQAPnUkADKXNQAoZ1KAH833gBirDMAS2KYwDi2laAqAGoAHp0C+BX0GqQPfHD4Cr43UQdT6aoE6eW8Az0YSGIZFn9RVe89WNXwwiiDjsB+T4RtIy9ARWybnHYFz99UNCj68oKlAOtiIr9YhlV8607Qy6vSjGugvZ24RscKXScJjU77BhrXpWe4a+GNX4X2G7UO/OYQNH8QMZu/uljBH+yVRa/60Oen/q1v6/+tq6n/7Pf0//vUlX//IxK//9Tz3//4IQ///qbX///IS///9z3///58////on///92////wQ"),
  padded 70 2048 6 64 (h6% "E+yAABIgQAAQUKAADoZwAAzJOAALH+AACZAqAAgemwAGzm+ABaGVgASYtSADs0/QAu/pYAJMOywBxWrsAVhCIAEBYaiAvW6qwIk2u6Bhyn+QRI7BQC9E2/ggC92mFVwQfw3+qwIJA0YFBbR31oOMoiDiK6uvKU4RtejFfHrQctP3q0GyOkGlAKaAFIetkAs6j5HmDzeqEzq3rPWzm/884zK9rHVw63I8Pc+2HrPt9m+RDYcX3Cupy/TViY38pdfa/whDfX+7XQ4/7cnJX/th88/+4lb3/75gS//xtjH//Q+Y//9uR3//5YI///t7n///RW///+JH///6o////pn///92////vw"),
  padded 70 2048 6 66 (h6% "GMsAABZuwAAUFGAAEcbAAA+PIAANdZgAC4C+AAm1gQAIFyWABqdEgAVl6YAEUcAAA2hOiAKmO0QCB5MWAYgOcAEjTzcA1RTrgJllCIBspxvwS7Uu0DPh6wQi9nYqFyo1zw8WppCJqTM2BhSbfqPDEH9iScRDKV5PlPzOCTNkdzcbS0PjryymEeOcVQkJ3Wt2GHuWKdTVw0ZDoo24d5iy5S2cEXY43ly8ihJkXtAFDs+bCKO335ZOG/X1lNX9APiS/yPqDn/DZWm/8ASg3/v5Do//CGQX/8d34//zxF3//X/E//+Evn//6bc///w3H///Y4///+an///7K////qX///90////vQ"),
  padded 70 2048 6 68 (h6% "HtAAABu5wAAYrgAAFbmwABLoMAAQQtAADdDoAAuXrwAJmjKAB9lqwAZUboAFCLVAA/JrGAMMylACUnWGAb3L3wFJMnIA70/KwKs38wB4iQ9AU3ncSDjcOPQmFmwMGRXzUxA+fV0KV000RnjHgEP7YeqSaLAyOW7howDWsp4Oe6EDiEYUk4MnIPJHlYh4i0uwVZRWQ69Jy1FnKZG9HvCm5w/RoHb1xqy80Z/rHuox3c+kRTl34roxw/b8hTX9U5dQ/zzQS3/KlKi/8f/D3/x+Ze//Kb6n/89ig//1i3n//eAk//+X6n//7Ug///zVH///fK///+pH///7m////q3///9w////uw"),
  padded 70 2048 6 70 (h6% "JjAAACIsAAAeP8AAGnqAABbpiAATl5AAEIyYAA3N1wALXcWACTxQQAdnI8AF2gyQBI9n+AOAl/QCpnM2AfmqtwFzHzIBDCPFgL6spWCFas+wW9b2yD4uv1QpZ9sOGxx8qxF0SR6LDFmUxuA5MsQ1Ip7CiC06KX+jVqzfZU+sgAe97Ug//qWoK32d1gTpDIvoz28WXJTtc1wONKHBimdY6NaiKHemudA9FDAzHwJgxI+svvUH5ZbRU/fqhcn9nd6W/1MMTX/Q9AG/876QH/zzFw//Rr1H/9Y4k//3Ed3//jJE//+oJX//8Eg///1Y3///kY///+03///78////rH///9u////uQ"),
  padded 70 2048 7 73 (h6% "F6HAABUH4AASgyAAEBz4AA3c+AALySAACeWgAAg034AGt49ABWzVYARSg1ADZVtIAqFZNAIB/JIBgo08AR5XvIDQ3jNAlfzRoGoBw3BJuZAwMnGrRCHzVwAWeRxoDqD6mYldJWkF5Mato6XJz6I4U8ORVDOPMMhVhiJ0FlAlQjiBH6U0ZqOUmXiiSz+G78YP7jVTOldncbMl7w7i4VRedULw5LwmrcEeqTiVT4xrrNfaSFWD9BsQAfxhkNL+8IIAf7OBmL/rUX+f+qUzD/6s5Gf/sAsj/+4UNf/8MVT//zxTf//a+z//+Wif//7jz///0Xf///fT///+Hf///1j///+1")]
def p540x112 : Grid := ⟨131, 55, 80, 84, 8, 125, 540, 15800, 10000⟩
theorem ok540x112 : p540x112.block v540 540 70 112 33 g540x112 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x145 : List ℕ := [
  padded 70 4096 7 75 (h6% "HSsAABnQYAAWmLAAE46YABC66AAOJA4AC842AAm7QoAH6v9ABltc4AUIxCAD7m/QAwbM5AJL1hwBt2dAAUODdoDqjEBAp2hGoHWaq1BRTJQQN0tt4CT+vuYYWFm2D8GCr4oHJ4EGRsLdo90AKsJWufihZIwBHNDpg5x4enP+RGl44CZFHIRVGooOy3r0MUYqh6JzRegMDbgHTyLk4JsGdg2mtrx0eFfexhYLT5bD7ifd2+sL9UwLqfzDT6j/Dpq4f7xlGD/t1Pof+1MY7/7ZtXf/uwhD//Ciwf/8wW7//1o+f//g0L//+njf//8R7///2Jf///jT///+Nf///1j///+z"),
  padded 70 4096 6 77 (h6% "R+eAAD9JAAA3FiAAL2ggAChSWAAh4kAAHB9YABcLhAASo48ADt/kgAu1dUAJFqjwBvRO0AU+gIwD5Wg6Atnh1wIN8+6BdR+IQQSKLeCzB61weQpiSFCBVtg0qzKaIeQCVRVyqyGNWX+KSCwlFkTr3ZiS6mvU8bMxoJT5yXJMjTM4q06nFe4rM0u312om/myIu7yGoiA6e3lonh3NjjUc7Zpya3l6+Za9wf39H0CwOu/CS/6X7MVQu/o4Ay3+U3ai/4i04H/gIpA/99l5X/4CFi//iTon/+Wzc//6et3//uei///Lin//9r0///5xH///vQ////M3///8k////q3///9i////sg"),
  padded 70 4096 7 80 (h6% "LDFAACauIAAheyAAHKaAABg6rAAUPjgAELP/AA2bYYAK8LJACK3BAAbKbdAFPUdQA/whhAL8ntgCNKP4AZqyrQEmKl7Az280AI/6jpBiWOTwQhmKyCu0/nYcbe+PEjCALYtybh5HFffwJFCMT8KVr+Ehhgzg/OJQJZaBS0f7SMQTDShdZalWFb+QC+1vLEZdP3tTW7vGOcElXcrokhiwd4C8870BciTe+d9X76kjt7fkJgCz918PSf1r0iD/Qfr/f8trgT/yChof/HNd7/8jSMf/zOZL//TA1f/9p0b//4mBf//p8b///B7f//9Yj///42f///pD///+Wf///1T///+v"),
  padded 70 4096 7 82 (h6% "Nj9AAC83oAAopDAAIpSIAB0TeAAYJtYAE8/NABALUYAM0sJAChyg4AfdWcAGCAxYBI9EtANlnwYCfkzjAc15T4FIi1UA5kmPYJ7jD/Br4yO4SBXkAC9jQaYepYS7E39AWgwzpJUHgwzwBIzBW+K2KFbplybi6OsaqDqFs71SSuusCylkEYSWj4Z3LCRcI1Z1VOhbZf3ifcVjEYTqRWPGeCnVQL1BBy8fEP2GT7FCHzfm5jBz+ETxuf20CBT/V8YLf9G6ob/zydWf/On87/9BQbf/1Brr//Zlsf/+AiD//5wAf//tez///MCf//9zT///52f///rD///+Yf///1L///+t"),
  padded 70 4096 7 85 (h6% "QmgAADl7QAAxMtAAKZ/AACLMaAAcvOwAF2/BABLeS4AO/cwAC8BWgAkV1mAG7QcQBTRWtAPapQ4Cz9oNAgVQ9YFuGeBA/xXrgK70mQB2GbSATnNDjDNGY2Yg+OAvFNv+agz7j11H8yXbJMo0XKLXElohqF5lePPk3VCKFFiETQuyGiplXiTXBf/yzFluzdaMce5Tb8UdTclm+F7r3rpaeMfGVb18BH/fJktvr7iwrofpZoCr+RSWof300v7/azLqf9dQyz/1U7Ff/VGnT/9bR4f/2lIb//fOWf/+T3z//6ulf//wc7///Udf//+Jb///6rf///sr///+af///07///+q"),
  padded 70 4096 8 88 (h6% "KJbgACLwUAAdvHgAGQPYABTK+gAREnUADddlgAsT8cAIv+ZABtFaMAU9VIAD+GZEAvcxNgIu1hYBlUepASGCJoDLqSWgjQ97kGAtkPhAivrkKqABmBuzLU4RtiyciySHB4bltIUkM3NX8oSc87F8TJXI3OSwJH5c7ihHOVV2J5N15BWxVUfrvOuuhkZ8xltRXrX9vJGzyOacktV2sNK2PK4IRl7ZhA/PnQPu19/DurP11+lZ/OiSXv8Xotl/vk2rv+4lBB/7WAWv/tZfV/+4/6P/79sZ//yClP//SNx//9x6P//5e1///txP///N5///9rP///29////NP///6U"),
  padded 70 4096 7 90 (h6% "YvdAAFS3YABHsmAAO/jAADGQZAAodboAIJzJABnyy4AUX8BAD8gggAwOeLAJFN/QBr4z5ATvEzYDjo5jAoaV0IHEKXuBN1WkgNMIXLCMzDVwXHNnMDu9C3Ql++HdF8Pcso6hoGbI3WQfpUlM5/MadCdRy0GLQQWGKzKSxSSnUTjSYKxZ5pwX6iVFTL6bGha4EEpLggnNFdDUMDTuzE+PeeYhb73l6V1fTCmMT8XFPdftwnbD+nr1Jf5jkLD/jBRaf+CuVz/34aXf/fwjr/+Fq3f/5Fmb//oO3f/+yfj//8Qvf//1Eb///hbf//+rD///75f///u7///+af///0b///+l"),
  padded 70 4096 7 93 (h6% "eHuAAGaPQABWTxAAR8iAADr8MAAv3yQAJlyUAB5X/YAXr0CAEjzJYA3ZjLAKXsZwB6doLAWRK+ID/UzeAtDr9YH1KsHBVwx7QOcsNNCZV7sQZByrfEBS0Eooq/qzGU7OBQ9/dbDJV0PqxYrCXhM8zpKh3NzMAQ5UzzyXEUkZU0Qiiy1MapFYV5CXzO6jDJbMj7o7iolIldQ/pTjwIfxOemdXIT4VNjOfXOgYz8t/CcfvphEL+xSz+f6Smab/mefcf+SUeb/47zKf/kG3D/+WzHf/6Fzb//rzPf/++gT//823f//217///mXf//+3r///8Vf///vr///+af///0L///+i"),
  padded 70 4096 8 96 (h6% "SSOAAD3pkAAzz0gAKtiEACMBZAAcPwQAFoDigBGyMoANu0RACoLcUAfvabgF6AxkBFVj9gMiI+QCO26gAZD92wEVIDrAvJZs4H5ZonBTVMxMNhiQqCKQN8UVu/1GDXN/68gxmL+E6cTyYuaHTKmvrtks9zpCeouJQgBNpuixqqJG/1ccJPmMYKL35o5dOVtwDMxNyUqPrOu7heZ4sJq3vW+hOF8gaQpPth8JB+haWpv4rZid/c9h1P9eR+d/0xSIP/QBt5/87YQP/z8ZN//Sy/P/9ec1//3a/v//kVx//+reP//8Kd///1OP///g9///+WP///4F////MP///54"),
  padded 70 4096 8 99 (h6% "WKvgAEqkYAA+HBgAMxJQACl8iAAhSD4AGlyAgBSbyIAP5cIgDBjxwAkUKUgGt7bQBOZJnAOFi58CfnU/Ab1kVwEyAqigzwiSoInoqjBab3MgOmBqeiUXTggXMkKgjkdxaQinDCplKW57IwhDYwHBJlv1AA8/6I/lG/NPwBgsq55i+FeParFsk/OmRqSW7Nt5aKbFzR6mSO1AtJx5RnzTvaeQKR80nd8PvS40t+q8PMP5dC/1/g2yVv9xGPN/2Io7v/WGyh/9VTzP/1mHR//ZOGv/92ON//4uev//orN//+5DP//8yV///27P///lN///+fP///4R////Lv///5w"),
  padded 70 4096 8 102 (h6% "azZAAFm/QABKQkgAPLcUADEJyAAnHTEAHs0QABfwbkASW9zgDeN3UApcmFgHnzFkBYbA+gPy6kwCx7h5ge2a7oFRKzTA4szPQJY2ivhh8oqQPt98mie6d64YtinGDyGjVAkfJ3elahkGQypM9QnSp8wdCNoZoJQ0h3pRz78TrJReb5f/I05sxVrgdrnYOzuCTLV10LuRNu6tjcB50hKpvdtPmx9HMDnPw6BQN+zle4P6JyoJ/kV+CP+B1jN/3V2eP/bceF/9r73v/3Bxd//ewSP/+Kkh//51fP//sVp///EdP//9Tl///4Vv///ot///+mP///4V////Kv///5k"),
  padded 70 4096 8 105 (h6% "gXGAAGvAUABYpzgASBJcADnggAAt5csAI+7jABvD4UAVKxogD+uFwAvOuOAIomDwBjlD5ARryykDGCn9giIyg8Fy7waA+BQ18KNfAthp7Xc4Q54rFCp+NIMaShM4EANTCQmajmdlrBhZI0zOlNHkSK4JEaWh+Jh87gNT2I0rLYWLc1hr8tRs9Sbvxs5FyKOKybwd1CjK0PAFT756VLnOPgtuGh9YWE9vyYrBZ+7d8Xv6yU1Z/ne2Tv+QzmJ/4adMP/gKH5/9/yKP/4Rqx//jjDP/+cFV//6yOP//vc5///OFP//9vh///5gv///rh///+rv///4Z////Jv///5Y"),
  padded 70 4096 9 109 (h6% "Te7AAECC4AA0x1QAKqnyACIQwgAa3AQAFOghQBAPjEAMLG+QCRoY0Aa2FsQE4QXkA38OmQJ4HMaBt9xoQS2IiGDLmkaAh2TFmFipCAQ5KnkwJEp2/hau2vAN9YZACHVhfeUMIYaS93BS0be+7fD68V4EjS9pS05alsmq6yPbFzgDfCxqhQhmkYFM63DfCwnJaZuy67D1O3ijRCc9ZwHbnxvni0+0CFH353axa/hTGMn9rX/S/1JGS3/PCvA/8rdon/yJKC//Ihz3/8rYM//z1Un//VhM//9y4H//5Cc///rEn///DW///9PH///26////YH///8M////kA"),
  padded 70 4096 9 112 (h6% "XbQgAE0h4AA+v5wAMm9KACgKLgAfY2QAGEphgBKNROAN+tiACmQ36AeeDEAFgWBgA+wUJQLA+40B57oCwUxrasDfLFegk5DSEGAWl6Q9nJMgJuY+ABguzfEOzcDdSOyaHCVMdQuTGWLkgclCoRkDxa6UkYgzfVBxT6+r5cmpV6qNzgydhB4Wp5yZU3oyBN3NPHiS7Tbyk3k6GQw9n5aU3zB4+y+7RV+n6e1l0/kiet3970xi/2Zk4H/U9qI/9GQKX/z9dM//QFXX/9JaK//1nLX//b7+//+I2n//6Jo///ud3///NC///9on///30////Zn///8K////jg"),
  padded 70 4096 8 115 (h6% "4LtAALf1EACUz7gAdu50AF3hgABJLJAAOE04gCrAecAgB4jgF6uDYBFAGQgMZS6QCMeT6gYg9eQENzbDgttbeMHoODHBQQEaEM/coXiEjKPoUzweWjN4epUfWDOcEszGYwsbd12GdzcKY7WZQCIZHHSJK6fJIqT8gu5ZtHaGsDMMeNmdMnSteX+LhwYazBuhsG1N3UknXvONLQZ7p+U8vobEDZ+DxCSv2FOhB/O6+kv8VIGx/vCciv+0Zth/67mcv/rGEp/+tSIP/7Gnp//uRhv//Czt//826P//2LB///imv//+qJ///77P///xJ///+1P///4R////Fv///4w"),
  padded 70 4096 9 119 (h6% "hovgAG2E6ABYGIAARgHiADbyNQAqlMiAIJLzwBiXdcASUTGgDXU+8AnASVwG908CBOfSCgNnmFUCVBcoAZGnUqEKm8gwrlAq2HA/v+BHMCLcLHZpOxtZhjEQkcuGieNegKXQR/+TXkQXUexyEGEVVaHOmhfMq1SED0ktycSVGIWN5Kz+EVRW0Q7jq4uBttHURDpC7/0QBXpKGJG+BKSS31TbPY/H9Bj37jP3e/qG/FX+X1jK/4hVin/e26M/9ym03/28Oc//cXQX/95xG//4c2H//mFc//+rSH//74I///zrn///bw///+O3///5K////bX///8E////hw"),
  padded 70 4096 9 123 (h6% "oK3wAIIP8ABoCHAAUjR+AEAnJgAxbqSAJZkjgBw4sIAU5legD0RZKAr/g8AHz8loBXgvBAPGO8cCkQ5Wwbg7VcEilCRgvO59OHj++hhMUimyL2pVZR0DpMQRfRHiCmKMMgYTjgTTgRKG2f4NBVEeCR64nkrwO1Z+kweusoyyGO3aKq0rmR825Gkz45OCuEnXfDEA8T77snrEMkQ+MZA3X2TfM4/Ne1P38AxyO/sfYZX+jsfK/5aQLn/i91Y/+E2F3/4J6u//hUP3/+NFg//5kun//qD+//+4pX//8ik///1qn///hS///+cn///5o////b3///8A////hA"),
  padded 70 4096 9 126 (h6% "v5pgAJo6GAB6qsgAYGFmAErJgwA5S/QAK1RxgCBWKQAXzy+AEUrIgAxinmwIvw9ABha6NQQtgDeC0ybVweHJNwE8OxAQzHlj0II8RixRtSA4Mn5vtR69AHYSbypxyuSOvWZX4FIDpDCWKg+yhc0mszrqonKPcVhwZPUvldhCmVMHfe1Xeq429vETw5sf/eXahvxS8m1LfHs2Hzg+WzUdH3Ofzq/Sip/n8boiU/upGG3+uV+U/6NCdn/mm9u/+U6mn/5N8m//loFn/+dyw//6igX//tdW///D/H//9GY///3U3///l2///+oH///5+////b3///76////gQ"),
  padded 70 4096 9 130 (h6% "4+DwALZnqACQRAgAcLYkAFb2tgBCPxgAMc/kwCT2KYAbDxMQE4ooWA3qOsAJxUDUBsNZhASdN8wDGjIxwg4p3wFXctlw3NvWWIvph3RXT/nyNa0lMSCCSgwTZi9oS2hYygacrmnTx1NCyiE85G0vQakCpoYTFFpVoNYwcfR1mbRfbY2BbKRXCIpcg6JPSWXdYRxu84bk73ufj/M+gYDtX4EaqC/XIqvH8z3KW/wkjbH+31EG/65/vH/p0DE/+i9vH/6JDG//pWPX/+sIM//7XL3//wVk///NiX//9kW///4tH///po///+xX///6O////b3///70////fQ"),
  padded 70 4096 9 134 (h6% "AQ6dsADXZ5gAqWiMAIObbABk928ATHmsADksxcAqLqMAHrQ3MBYLgNgPm/usCuXR1geAH/MFFpuXA2blhoI9xCDhdHTSsO41OuiWF6jUXSuxPjj7KUwiVfCEFGNgTwvujRFm4kq4g+qkHmIywQHxN77X+qqKqM9cMNJuMUgdwVoSeTwtqbX1JxlVn0upHzHt4BDu/PSOeyR8AaDXvqTlCR+Ne3vP21PEd/SdR2v8k8nh/wFJ4v+4f8R/7KWHv/r085/+vKjv/7JO1//uH4P//BFd//8sov//1Z9///fYv//+dp///7Lv///uJ///+nP///25///+7v///3k"),
  padded 70 4096 9 138 (h6% "AUCIMAD9t9AAxmycAJlIHAB07kgAWBC4gEF3SoAwBkIAIsHzMBjQQegReE10DCCyfghMzX4FmWJZg7j/2YJwZQqhkxwTUQBsWoCgtj5QYz4DdDxiT3kkNF2qlWS5Zsx2Ez7HKCG81A3YBuJEGdXZQBkg6K54L9Bd/l1wMhbI1xpsspBN0BbVByk6/7uvh0n54pOtmPWDOSt8XBq6vsVW7N+YwiVv3x8lZ/XZcxP89zgp/x93PP/BU6d/7yHZv/uhJ9/+6WEP/71ul//wxLv//KsB//9NzP//3Gp///kov//+s5///70v///vp///+pP///2x///+6P///3U"),
  padded 70 4096 9 142 (h6% "AXsU8AEqZBAA6A2kALJAEACHNYwAZUEGAErXq4A2lyxAJ0j5IBvi4vgThaEYDXnGtgkrsGoGJuNlhBFFKEKmenchs6UagROh98ir1r9saZAflD/nXPUmIAWYFmt7Ngz/je6HboWYBDEYTnJVXBNhSFrTXLJTwGNfwL9kMt8pAVrDnQKt9NLghzhZLqO1lSeJ5O8yoPZnkh98r/wxPuM6tJ+jFLmP4pLNt/b3REP9UIsN/zpoHv/JKKx/8VLqP/w4Dt//EFNv/8cPh//zC1v//S5h//9p/P//4iZ///pDP//+5l///8WP///w1///+qv///2p///+4P///3E"),
  padded 70 4096 9 146 (h6% "Ab8rcAFeCCgBDrHQAM7EUgCb9TcAdCInAFVbEoA96DPALExq4B9EglgVxBOADvC9rgocWHIGvrQrBG9ew0LfxATB1eMS0Se4ZtC3Zl2ccBaNdEODkeAoFRFSF3WIjw2J3KEntOFZRFQagfJmY7ctUHMXYLYVvvFhdKgyM5/a/xsWqd7OF7Nbt0acQXO7QfwV5yFYZPc662N8/SG5vv6L5t+sdLPv5bBQt/f3nFP9oChd/1JFNP/QDbF/8z3Gv/y7RJ//Mftv/89Up//0/Lv//Z3V//+Bvv//5vR///stv///EB///8xP///xt///+rP///2d///+2P///20"),
  padded 70 4096 10 151 (h6% "AQdXoADM/ZAAnaRKAHe8qgBZziyAQn7uADCY0MAjDBpgGO/bqBGAkeAMHXe6CET3uAWQp+WDsSTrgmoPe4GOWw/Q/Qqs8J5ozLRhu4KOO21SkSOd4AwVCvv1zEIREicK0MRT/cNcijuD0zE7op+QrDYMDFzhlZ6xjkKmGi0D+Y2zMk4HHHwt+6oQfLHgTS0y9Je753v/vSo+ojbfX4vRKi/agYLn9EHPg/xvVDX+87xM/7PBxH/rE58/+naxn/6W94//p5un/+s8M//7U73//v5w///K8n//9YA///343///mW///+jX///5M////Vn///7I////aA"),
  padded 70 4096 10 155 (h6% "ATVgQADvfYwAtyX6AIpVbgBnLByAS/b0ADc0icAnlugAHALD8BOMskgNdPGkCSJbXgYc9U6ECIkoAp+LF0GugLuBEANHgKllnWxn+b7WPufgUiWETyqWD1TETMqLRgdQ24HUIPB5gkzLX8FD7wKisBr3lF6qfSiyWqqnWoY6Ms3ZKLLnLDnLy7BrfwHizHBo9Yv6HHxaajO+wuYkH5c/Au/eYSK39Yc9a/zWo1X/E2zk/70jjH/twQi/+zL73/7Ir0//tDTX/+5LE//8CW3//yaq///Tan//9zC///5KH///p4///+sX///5c////VX///7C////ZA"),
  padded 70 4096 10 160 (h6% "AWrmiAEXXagA1HPUAJ+R/wB2WBMAVqV2QD6dOqAspoxAH2oiEBXNdxAO7I5cChLw/wa0d2KEZk/cwtiSGmHQkDuhI/xLmLTkHmhudwhYQn+rIyd3gz8XGM80DVTS/UeXX02URCCeel34O7FMISS6s+1O02BoB/mzILnT2twfLC39epIHOzC5+7Zsi3nlJI/K9m/UInyuef6+4QKx36G1wU/h52F39q2Be/0zemX/L7qS/8V3h3/wHby/+9gW3/70BE//vx63//DtK//8pO3//0jg///ak3//+Jw///6N3///sy///+zX///5m////VH///66////Xw"),
  padded 70 4096 11 165 (h6% "1E2kAKKIEgB66r0AW87WgEO1jkAxTA/gI2zfwBkfAhARk3IYDCFo7ghB7dYFixh9g6taLgJlDIQhim9d0Pos4dica0IAYGhhEDqTyJsjFuhLlLnM1gwSpc8G7+Qik+7kLZozhSW5N3OBJqoUREtb0tK8MQt+aVnvi53tlxRIRw/5dlOkptn13gaGuPOpvDx7oVqJvn3lVt9+RERP1ZuEB/KK8TP72sJR/sMhfP+kZ+l/5mayv/kXj5/+M+CP/4y/J//kQEP/+ZaV//6Ufv//suF///BKP//85Z///2Lv///eV///9xv///zd///+ov///1k"),
  padded 70 4096 10 169 (h6% "AfAKYAF5pmwBHAS4ANL0qQCattoAcAOuQFALlIA4cjIgJ0XVSBr0dJASP2TwDC695wgFLFqFNLuHg1TnHGIaHTcxTrP4kM09aYx8FKF+SfcWDit7AXKZNgX7DmwKtCgkZwCUidXNon+r07lcDyo4u0jj5mO5vcA0luaW23zfWK5A0L5XVq0FA8FZaZXpXnL6+AbNRn1DPYq/Fc9z37Pj92/n+Lvn+KOJ0/3QcEH/XyZk/9NLmH/0AN6//OVi3/86EY//0Jun//Ub2//9mbn//35C///lpX//+si///70X///xI///+9H///5y////Tn///6o////Vg"),
  padded 70 4096 10 174 (h6% "AkIJqAG1p6wBR1QoAPHHZwCwVkWAfvYbgFo5L0A/RXRQK8dI6B3h0jwUHlo8DVvPeQi/O3eFpb09g5hWBIJBohOxZXDD+NoUIcSDMUPQTdQUxC2Jol2aSMxGjvh2KuhqqA+UrDtLgpAkuhVjxYMevtAvRGVNX+o1RvZWG8fLyI5f51SHYz7pU8ZMcRHrQ/Lq+Lu3FH2EwAo/LNfqH7u/Su/qkb/X+Xh2k/4SY93/cuP0/9j/mn/1l36//VJo3/9WKs//147n//bBc//9+T3//5Lk///p4X//+5s///8aX///ys////AX///50////S3///6g////UQ"),
  padded 70 4096 10 179 (h6% "AqCMcAH6aBwBeKfkARSsVADIquqAj62SgGWJfmBGz75AMLm4ICETgWQWJbymDqBC1wmGfd0GHgHmw9+nNoJrKpBhfS/T2OdnHMyKhtk+UcmYDy+h69gbXtm8D4Wphiiw21hEzmK3oqBlmDVrVWXKwkBUWGbUM5e18F84nA9wYs59cgn3bx26k8rxifXtCMRI+WNohn3BGU6/Qe54n8LlgC/s6y9X+jfbu/5NUDH/hGui/94ITX/2/D+//bF83/9uho//3YwX//gqm//+So3//6Ra///tcX///Eq///86H///z8////C3///5y////R3///6W////TA"),
  padded 70 4096 11 185 (h6% "AYZIqAEkQmoA2C6gAJ3sKIBx6HPAURvWQDkBBVAniTiIGw5PDBJEKCgMKiQUB/2BXoUtD5ZDTnklghU6Y/FLOoL4yuQ/WHqPBuZJA6syKufhsBjfzPROOvfp6Ak/0hR7N+6ieANK8VgnGPa5WC55YsmIbDQlzmybSQr8TimzefdMpeLLvR5pgeeiXU73VeWXfP7RBj78IUkfqotjr+StAGf3g3Wj/XFJwf9AxsD/ye8kf/E4jj/8GW7f/wHjb//Bvaf/8VWr//yuzf//R6L//9mCf//4NT///m4f//+p7///6ef///iT///84f///ob///9G"),
  padded 70 4096 11 190 (h6% "AcRD6AFQ0IwA98TMALP/6YCBHdWAW25+YD/n1OAsFGFYHgAZqBQk3yQNV7l4CLeSioWd6v9Dkb7zYjyft9Fh4tC41680kIGlsSBM3hYXLPWyNhnyjYxOx6RLyE/LPXSd2mkyiKc37V/5EXy88AWmZGaJHLTa7ByblpO4DkoVlBdZ1hELwlpK5emoNtr4GK2ffUYRPD8VdVhfs0mSj+eakkf4dswr/b3Kcf9YC4r/0MYPf/MpV7/8oVIf/yWsT//KzMf/84kb//0x8f//ZM7//9+yf//5dD///qqf//+0b///64f///i7///81f///n7///9B"),
  padded 70 4096 12 196 (h6% "AQVmhADBnAIAjaT+AGZWuIBJAdOAM2p0UCO9k7AYhKlwEJi0yAsVcosHTVs7BL7Ov8MKpdPh7DtrITLj4oC8tFSocnEK2ER1I0soZZRzl4UOpE2DgqtHqifKpEryxPpgBzqxTH3y5rPMyd1gNcgSsvosl5rEJemN8Cs8NzRZxDuzHTg9457GHvXEbBN8Zi0+PsOyDl+WROjP3ZpYB/Ueq+v8qEPl/wDqbP+2TtR/62RZv/ptpd/+i6hP/6JH5//pSVv/+rTd//7Qkv//vrN///Jwv//9Pp///24v///eh///9mP///xl///+ZP///zo"),
  padded 70 4096 11 201 (h6% "AltlqAG8eKoBQ2UvAOhf8ICk3Y6Ac3kKgE/Uj0A2d1z4JKtAYBhbbjgP9g9bClFIMwaUGQ1EIx3IwpD1BVGR7u7w8o76LJBmEfpUz6AWMSeJfRweaqRP4ZYDqNvdKoTh+1LCqRTchW8SRHrDz4P5Z3U9yDYvAP6cJtNKToXHmbdx7OQ7y9NkUe1I+8T5ctxrfcOPLb9BqvffwmlD7+yfpjf6FEcD/j6igf9+437/3BdRf/ZYMz/9fkWf/19ar//ZRqf/9wW7//3/5f//kjr//+k9f//7Wr///wWf///D7///7bf///jT///8vf///mr///82"),
  padded 70 4096 12 207 (h6% "AVtclAD+ezcAuCbigIOaAcBc3GOgQK/moCx6aageLr+gFDYJuA1afZYItETShZjUEgOM170COKOXcV7xNnjVpa2YgE5v+kwFYGgsccQYmaTXWA6bQFXINyqT5JCRosqBrnJBXGlTxrsqi0Rjiui7tHNZDNtnBSjONNQFB1CXH4u+cKv96AwFqPdzyvR9BfxnPv1GkJ+qbnJv5HVu5/dhtov9YXVJ/zpHWP/Hf6F/8F7zP/vSAl/+67cv/7s1x//vgZv//DIh//8oBP//0d5///ZxP//+CR///5Ov///kx///9zP///xp///+VP///y8"),
  padded 70 4096 12 213 (h6% "AY9P6gEi80QA0WV0AJTT5gBoceygSFyfsDF8bKAhZmY0Fj7l7g6emYMJeqhBhhA+N0PTgLRiYbpG8XZqGvDi0LcQh48HfE/w1KEuhc83mrl5B08oPjMofZQoNLMC2KKSLQD1ZCRELr61v6RlIYfLtSVz3duzN7uuVKcCJ12PBGPDl9/l6grgKvg0dTZ9TLSsvxaFuZ+zMNZv52jwp/hYsav9r7ql/1JNZv/OofR/8msdP/xjO9//EoIP/8Uv5//x+Rv//Mf5//9KFP//2UN///f4v//+VZ///6GP///nB///93P///xh///+TP///yo"),
  padded 70 4096 12 219 (h6% "AcntYAFL2uEA7YsXgKfriwB1NRAgUMQoADbv3PAk4X8YGG79KA/4/5sKTWUzBo5QwUQdpTBijJOmwY699PjwYRoIjvurJFPtw/Mwn8l9G893d8+1Dmoow3gZRNT81dqiWNrZa6yG1sIkS/9mqOUPNc/TZlv7qYoucrmAR2m9DtPIZ1gV6+TdiPjmI6p9jYhKPy2Gql+7H79v6hEaB/k1t8P99Vt9/2eL7v/U53F/9DUuv/zhZl//NAMv/83A5//0FCP//Ucl//9mzv//33d///k+P//+lN///6zP///ox///95v///xZ///+Qv///yQ"),
  padded 70 4096 12 225 (h6% "AgxTbgF56yABDQ1pgL0qcACDUvTAWgHCcDzk54AoqXjEGsu21BFsuvULLisPBxP2tARrw0HiuXJhYagPkvj+aM/4lp2OClgA254ywhCgHOgEHhBCSqVJCSOFBPamK4qyRS8pcwuTnMV6z9hoIzqNNnOFtFxA2BvOj0Sdt3U6o3PM6hdl7Z6kTvmKv3N9yTqFP0KVDx/CV53P7HhGR/n8b3P+M5Z9/3pr7P/acXp/9cdkv/1PiJ//URav/9Uk9//14oP//bOR//9/KP//5LB///pOv//+yR///7YP///qJ///97P///xN///+Nv///x4"),
  padded 70 4096 13 232 (h6% "ASt2LADWrruAmASPAGpOkgBJZ9awMgq7wCGs/TAWXjFuDqmonQl8NBWGDfuxA9A/gYJes58hdAbxWOEZgxCGZw+GTzMLgi4RCRuadCyNDwByNWhnabgEpwTuAoveF8lg6a1SvRnlFGRZuDU0xw3Y24fJ/I5BMs1nVRM/E7/+JcnojkZs95udW30RCci+/+Pfn6rawQ/kbhT391A50/1W37X/NWTG/8WIYn/vpkg/+5L13/7Xek//tREn/+28o//7thX//wes///J03//9Ic///2Yn///eg///963///1k///++H///4c////Fg"),
  padded 70 4096 12 238 (h6% "AqsQQAHnDU8BVwfLAO6YfUCj3qcgbx3rEEphBrgxJJDgIAujzhSfRwwNGJFViDTe4MUTE1KjGKpe8d1LocEboya0pl6AgmBWFE03FP7FHxtIXRFbQYEpknefdThlC0rRFkZZgS5zJMvSrlBq668Wt6UAmhzAyOEuw5SZt4oZg7PVCMc18LLSTPqt01R+Mdt3v2cpl5/OxbVP8JJfF/tMscv+m/p9/5nPkv/jk2t/+FjZv/4CBh//f8+P/+Drl//4vPP//l1p//+k+P//7Ll///vtv///F5///8Nv///r9///97v///wp///+IP///xE"),
  padded 70 4096 13 245 (h6% "AYSYfgETmpCAwRIxgIWTP6BbQMSAPYyYwCj7hega74umEXklBwsvx9AHEV2FRGgh0WK2INHRpXrvsPyUb+iVZgkSVzunFzJKQimcoc8G0Bp5s2jzPMRk6vJgiqwwsQFv+K6Qw/eLIGdppK+2HOoGnBl8BE592dF3bbnKW8nEtNHsVhZu+QhkD32W8vC/L70fH7t780/qDCO3+Sf90/3tDcX/Y75U/9NjaH/zqEQ//LHOH/8k5q//yTd3//LJQ//87Xn//0+o///ZwX//9+O///5E3///mi///+QX///2O///+9n///4K////CQ"),
  padded 70 4096 13 252 (h6% "Ablz/wE3a0YA2P8oAJVUFKBleSyQRBS0oC0X4RQde5VeEwbDVAweWVuHniiBhLnVo2Lku9+hv5rjgQr3N+SdLYrsW1zduzRxBfqdu0gekKeJ6Qk4iZTFDE6HYrvrcmF3O5tCxz9i9mjcz7S2vU3q3F04FS6Zyt83ePqWo84wyU3uB+8Y+apu4n3R5ga/RJzYH8Kscc/sdERH+fBOO/4sQC3/dxLk/9kdh3/1TJO//SZF3/9EDy//0UEH//TIS//9Z33//2uc///f4n//+Su///6Fn///pg///+X3///2a///+83///3+////Aw"),
  padded 70 4096 13 259 (h6% "AfRVlwFfFRMA81ZNwKaRuoBwl62ASyUNODGDMPwgNFoIFK0crg0aO+yIMepqRQ8P1oMVDpcx2odrERmztrilGTp2X4rGQDabB7Me1LLxUTO4qQl8/RdFLQ8hwstFAa1+RrpgymkdXmpAhN23VhdeHJ1bLa60F4Gng4Hio9JNqU3vmQdu+j9a0H4HwSq/V5IM38kqKa/unUi3+qMMy/5kUFX/iB9U/94jGX/2uv+//Ys5H/9e6S//2CP3//Z7o//9ztX//4Mk///lAn//+jw///663///r6///+dn///2g///+73///3y///+/A"),
  padded 70 4096 13 266 (h6% "AjYuhwGLLcMBEHMbwLmDHwB8vLUgUtB1ADZIMzgjH+CEFm+EsA4lPisIzZrWRWhTFUNHXRNh9mOkqSjb4BitMjV4Y8n8YTjKmesf7zqYEb+cIYnA4oClTVmvKtpP8UmFIyh0zXkks2uW37m36ENq3NpZoy7M9AyHjWar49YlLvXxDXxi+sjTn345LVK/aN2Qn88NPm/wj+h3+0NGU/6WRsH/lzpU/+KPkX/3++w//eMh3/92KO//3hG3//fwQ//+Jsn//5cM///pUn//+x8///7m3///t2///+iH///2k///+63///3m///+9Q"),
  padded 70 4096 14 274 (h6% "AT+cooDd52EAmC7iwGcUKgBE8pIgLYmKuB2xuJQTHbdPDCYAkoefAxNEuCwWIuKI/QG9qOORCX66VJwpnsZatGS1NAkLcR19rbDQhFPTiSUOrFUB2lEitnhANXR4SOrF4m/8aDU3ajZu69mcOYRbLon0omdyI1r7y1BQ5ezaeVr5Ml2lfaNiuz8zGEUfvEM0r+os7Hf5JxEL/ejqMf9hPGD/0kGcf/M257/8iXef/xePr//FEif/8ZFb//yWdf//OIr//9Pif//2dT///e2f//+Fb///3sf///Sr///7Rf///cr///7s"),
  padded 70 4096 13 281 (h6% "AtCPYgHxpJoBU35HwOS++uCYNOUQZAGC6EDgg4gpjXHsGkYTxxBmdjWKGyHshiXSIKOxMcjSMHg/uUgrz2C9xhIIbGetrz0vm+EiIiN30tPRZ6pFvf5li/icuvc5JAWSNMco00FDWW4XcxO491fiXUp3fg76QCNXn0Thc90F4+HzonLW+7qqXX6PXjA/hsRjH9kkeu/z30Rn/FE9C/7pvmX/sD/i/+nTq3/6BqA//nEdn/+bZW//53xX//o7O//+sCH//7Xg///v7n///He///8oX///wo///+nn///2e///+33///3K///+5g"),
  padded 70 4096 13 289 (h6% "AypnawIsw10BedfbQP1DLgCnpfZAbZXwwEa6r9gtEmjeHFtM3BGc8gEKzPKNxonzj8PonmySTp2zuVhHUxTGOa50cMIiwT9i8xMjOX0Zk1upYWqGf4slqjg+ewUQNgGYaAi61fkvzW9B8Nm5dIer3X3Hzc8OzBcHp007i+AWYAX0xlKy/CSC1X60wbk/k5+Z391xV2/1RTD3/MJEk/8MYiX/uor2/+zKLH/62ek//qoCH/+qL+//6zF3//sgS//+5UX//8Gw///ycH///Pi///9AX///xk///+pH///2Y///+2X///26///+3g"),
  padded 70 4096 14 297 (h6% "AccDbAE29/OA0e/NYIv8t7BcL+DQO/NV/CZ/L+oYaJARD0errolxtmNFw2gBg3j/D+IQ7rmhNsitJLRb5IxnZloZOpMEdKDL1sZSJ+36qfEck9VjIX364+nwJYlD1NjPM6aIbEsqjDgvoB7c9b3JztcgPleRC7/712Z5ofF3Ocj66dCZfkLNVz9rbWkfz6Phb/Co3jf7Qv8L/pN/Ff+Viar/4c42f/exTb/9yPif/22kD//bdmf/9y8j//3xrf//iR7//+XQf//6RD///rGf//+p7///5Kf///U7///7Hf///aT///7W"),
  padded 70 4096 13 305 (h6% "A/ub0QK1NeQB0ZHPATTYsKDKWLOAguuRaFOlY4w0xTckIN9D3hQ4BBaMR4/zx10/bYRch3ySjRkL8XldZ5jXbj6QeYqlQUPJaEslYxuKlGZ8essEkHgl5JYB4x+IYdmkKO+U2xTT03Ft46C6W6e5XduxOo80Eu2ntb+i0+WNG632ykFS/N4BJX71uGs/qcVy3+TJvC/3o2Z3/YAXq/9GEg3/y4qk//GkY3/8MRG//wWlX//B0I//8RFH//yIM///OAn//9Ps///2RH///bq///9jX///y4///+qH///2E///+y3///2c///+zg"),
  padded 70 4096 15 314 (h6% "AR0mwADA3PPggNxHQFULGXg3bupEI68lahavOfsOPXQhCNO4TUVnLkxDRA9VsfMQOSEmOKswq1YW9mKSiWo4CdZ7n30hKZF+mxZJnRhG1TpBdfLQbDBpgCieYMsI9M1qbVS7t14omtyb7GHOsXh594GeQivROebt7w2vvvn+Yvp960Xhv0u14d/EchhP7NBL1/n59hP+KJzp/3PQwv/Xeux/9KCMP/znRp//LtKv/8qPR//yysP//NfV//9FDP//1ft///a4v//97V///4CP///b9///80v///qd///9eP///sM"),
  padded 70 4096 14 322 (h6% "AnySSAGsVKRBHLhNwLrygnB5PV/YTaduFDEei5wersuEEu1b7AuHsIyG78R0ZB8fJ/JrP8kRZwjkKM2ugMh0c2XxQS1z9iQTNBqTwM0S6rRu/tW+mgVTDeQmZZwin2bXgf7qb982zLmxtWDdlNxdLxc5IxeqRRer4RetRfUZn8T8PhacfrwblD+Vjcvf3eHIj/VX8if8wlor/wqL9f+5a1r/7ErRf/qpZb/+mT4f/6TO7//pkmf/+qnb//7FHf//uVT///BWf//8cz///x5f//+8z///5yf///Uj///62f///Xb///69"),
  padded 70 4096 15 331 (h6% "AWK3yoDtc9nAnQgssGaVOhhCMQskKi76KhqM9CMQgP48iiGtMkYkggrDraBRwizwhdFFaR4Iu9o2Jmsp+I08bWVsIbCVWFKT6EKKIvpftXmlcqrt2H51jYqkuND/ZzptB0FZuHp/b50Ssu6u4fz2N5T9J+PYyA+d8e5K+PsQJzl+ToL+v27Go5/Qg/2v8NuyN/tLfUv+k5M1/5S9nv/hURl/93oRP/20BR//Zm8v/9kpV//2fmv//b95//97iv//4kp///lhP//+eN///5sP///gV///87v///qB///9Xv///rM"),
  padded 70 4096 15 340 (h6% "AYp1jAEGtV7ArNov8HBZJwBIIT6YLb1wzByl2sQRuKZvitO0i8aIjnZD5Oy/Ykr9zxFVdq1AxEdQ2m+COX0+oJXlIsiIi5MceJtqZFTqJZhRPAL79Nwxk+c/GNPOooVuPkRAuP4gud1JM4tO+A5XB5246lPcKHX58zSdRPuIYAx+ebYyP33oWp/VrclP8pLHx/vZYzv+wCd1/6JYSv/lWKB/+KJWv/4GdR//fKIv/97wx//38kP//hmR//+QjP//5v1///phv//+rJ///6Sv///hx///89P///pt///9Tv///qo"),
  padded 70 4096 14 349 (h6% "A2vyQIJEZ+jBe/N2YPW2muCc90WIYwuvjD27Mi4mAJQTFxuKtI3hBWfIPBeIxNO0UBLLtEWhmak6KOfI74KBqwM+R79mxadHtqEVSXxWy2y9MqYTZ2UDNCDiEa0GOTLez/BdcvbKG7r5iaYeGaFDT0vH4ae+mIGr6MShGfftx7z9QmTPfxdRmr+0sG/f6Dqeb/iwVYf9z4S7/1y6Bf/RxaD/80pRf/ycJb//H5/f/8fPr//yX+f//Mw7//9Elf//1d7///Zvf//9rr///1if///Fz///56f///Sr///6ff///UT///6i"),
  padded 70 4096 15 359 (h6% "AeU+LoE/5iZA0F0GQIYTdahVOgSENYPS4iExRhMUVgxyDE65tMdbr2HEWJfd0olMfLl2dEkQ1XGAJnhIGnhDB9OcJPP2NBQpDTjK474bZdOXloMW/YENn/xUMtkYz/BwgstoOfG2tZ2tMfmPIDJ8R615E6PiMibB9Xcw3vxbu7p+xQWEP5gQwl/eh6wv9X04l/zInYP/CrC5/7jndP/r+Sd/+oWiv/6L15//oEMP/+gj9//6PWP//qap//+xKv//7jh///vov//++d///7Jv///jp///88P///o5///9LP///pg"),
  padded 70 4096 14 368 (h6% "BDGRtILAL77ByF35ASQzAtC40vI4c3zjFEdJRp4rd80hGi8vOQ+VNjCJKatCJVLvEpMOrUq5vE2WwPljIKiKc4uTTAzdwilZOq5WQzfYC+A+xEZHxvuLS2Zw+bcnYTrjIS3XdMPc+7u1uJReZL0xL2kVPbfJw5yL7Oy4/flwSRD9y1P4f0acfb/Emewf7XD2T/pZkzf+U0Sr/4RhHf/dWwb/9pJjf/2Ctj//XN5f/9eJr//2Rff//bq7//97Yf//4e7///j2f//+LL///25f///IT///51f///Q7///6Nf///R7///6P")]
def p540x145 : Grid := ⟨131, 55, 88, 100, 8, 160, 540, 17987, 10000⟩
theorem ok540x145 : p540x145.block v540 540 70 145 28 g540x145 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x173 : List ℕ := [
  padded 70 2048 15 378 (h6% "AlCLTsGCuQ3g+WF58J7ifAhkAie8PjBj9iY0QKUXL7PqDecUmEg8hMmk0leD4soe3UGYYMR05uOJBIEYOE9HZxI+pxUOZlUtlNOrXedSpgvEb9MwUH2VqyxhzN3wRnRykAjPOsuSKt4Fmj7vQ0gCR7sVCcPnWn0h91/M6v0MNBF/AzCOP61qUh/lrEkv99DcV/2FYQv/RNkh/8pPiv/xB69/+/JWv/7vYx//uo7v/+7bB//75TP//wtZ///IKP//8z9///zzP///LR///7rP///kd///84P///n9///9CP///oU"),
  padded 70 2048 15 388 (h6% "Ao0XRQGoHGDBECKrwKyHyZhsEdDsQuEBrCjj/CkYs3e+jr45+4ix8+eFEWI1MutlJBmppBo877B/MIWAetRJke9kqCDwhVWsgUrLmOaKtiapRas8VUbVsG/ZVOAyWtlzguF+Oy9tA54txgQPUxXRt8Eo4LvpowiN+DZCEP1Y/kF/HgJ7P7aMCd/os7uP+MtLl/3UEZP/XOLt/9Fxvv/zFbp//IVJP/8XKF//xPmv//F+R//8ijv//zI5///Q8v//9SV///1Wv///P5///72v///kl///81P///nZ///89P///ns"),
  padded 70 2048 16 399 (h6% "AWcpbuDoFNzglC+nqF19q8g6R2TKI+T6iBXX7EcNImJZx83MucSVC11SqMB70YaFkDzdf6YcfD5GYkTw45Kl2xkCFJQN/MsUPR5V6RjcSyBQdgWj74J+2rsCQHErfXm6NATPXcaOq88pn+8nsN9jk+Nh9m313ZL8/HzrZn7PUKi/mxj5H99eKa/1s5u3/NSvi/8Muv3/uPvO/+vVOn/6bv4//oIFX/+co0//5u53//ndm//+ir3//6lm///sI3//+1u///7Tn///py///9/X///yQ///+Y3///za///+cA"),
  padded 70 2048 15 409 (h6% "AxTdVUH7OljhQkilYMpX65B9h2lwTPLSkC6bypsb5aWdkIA+bAmldQ9lkvhl0y8zXpnMg7jxAVBr1I5Afx1N1gy5qiuqGFaiC59MCg30NlnNJGtS/f8xukaeCuRhwgd1QSe7u+VgiJ52WtLvb2ZxN8v1C5PtqOT5+azzpv3eC9l/TBjPP8YcGp/t0nYv+m8lZ/5W6xP/hIjl/90dkP/2a3N//XHcP/9WrF//1Xqv//Wjd//9i3v//25F///eaP//+AR///3pv///Wd///8EP///kV///8tv///mN///8zP///mY"),
  padded 70 2048 15 420 (h6% "A2CN+gIpLJNBXcWJQNqL+QCG8AuwUlQwfDGjRH8dk2TeEWqYTIojLfYl1U2Vo1Gcd4HeD3thChsAipKUOgxP7XnFKym70pcYXOzMQBxMNnIFnpNdoa0RvtsfjOZQOO52DVlfvDfqd56W/4LPfAagV9C7EpPvbE9t+k/Kwv4XYRJ/X8mcP8yz3t/v+QhP+x4ER/6M9Yv/lMWh/+Ha6P/3wz9//dBVP/9v0x//2/Wv//dAl//97rv//4U5///jfv//+RZ///4fP///Yt///8Hv///kB///8pP///ll///8tv///ls"),
  padded 70 2048 15 431 (h6% "A7IRPMJaX+kBewoS8OuzgOCQ14lcV/XUoDTKTBAfUBJREluzioqjyS+GGMTrk3RozrHvs9qtEuT4epbhUuFR/qeIrCNnqVeL+CWsdKCA9olrORtn2cbBwzrt7Oglycx2zioxPIVqbN61edoPh79zF9UjRLvxCrwd+uR0Zv5Lbed/cZCOP9KfMd/x5J+v+7lLt/68rrv/owhZ/+X+vv/47el//iH0v/+FcB//4X+P//ift//+QqP//5iF///nvP//+fh///5KP///aZ///8JP///jt///8kv///k5///8oP///lA"),
  padded 70 2048 16 443 (h6% "AgSWU4FHU84QzPs/gH7clFxNmBHYLueb+hwF4VEQjFkwSajv3SWTLDYzLm9BEcuqwxkAp2PAjc62rk2Pz7sqAt+wlot2Pkv+CvsWU6Joo0/tIom4y/2o47BC53TwNzS7wXNeXmbTdc9o3L2HyUaaE+yWo835QjkW/bWY5n89K++/wL/gH+vy+g/5zDWn/iEZG/9zQ4X/17v4//TK+X/898S//zP+H//L8K//8xln//zkA///RIH//9RK///1n3///Vi///82X///t0///+En///xm///+P3///yG///+RA"),
  padded 70 2048 17 455 (h6% "ARmmVJCxmj+AbrBdDEQugKIpgkeJGPoRjA7a7nSIu9XrJROKXmLq2MUxqHecWO6hNPaEvFwxSRM/9qfU3M7VgTq0q4FXXJYaT4KzNhLbDa1cp7DeutkhctS75Lrg11JeCz/FT0RQRqe7ANbT5yMtBfc5Nrr894dXfvl0jj+pM3If4/XY7/cnxSf9RxiL/y7Z9f/C1/r/7pcGf/stpr/+s67f/6kUz//p69f/+o0T//6wzf//sRT//+2Cf//7ij///tIf//+h7///3If///CD///4rf///Gr///44"),
  padded 70 2048 17 467 (h6% "ATKB/nDAWq9wd1D4SEknJ7wsVKI0Go3V24+5IUQJNDEsxVOw9LMMe+wxudBLZPdsx8SJHn9uSzjLZijdPchV/iKoy7tGkYY0rsNzQdn0wbKFRwjg8fLhc8NluLtDPWqeMvo3j1QD0+fBEzer6W8MjfgSj+r9Rgu2fxUn2j+yvVuf5yomj/g0bhf9nNQj/0l9mf/K5d7/8PUtf/vax7/+468f/7X9D//tSJf/+2YL//7lpf//vXz///BOf//8Iz///vCf//+nT///3Rf///Bj///4if///FT///4s"),
  padded 70 2048 17 479 (h6% "AU0PZgDQBd2YgG2qVE5fvO4vRv6kHDEcmpCejz7Jr8M8RZUut7MuoUahy1KdcQBAm4yNfmEuTVoia6niHYlWeLCma/PMhpZORHrzTTaZfbd4HeLjDudOdKXIczugDiOeWD4QL2KpLKfGtQ5b641WpfjZ8wr9ja1jfy5Jtz+7WLtf6gpGb/kkNLf96O2b/2ECKf/R+FL/8waKf/xxKb//DSef/8EUb//wKFf//B6D//8SUf//x+j///Kif//8ob///wlf//+rT///3Xf///Az///4Yf///Dz///4g"),
  padded 70 2048 16 491 (h6% "AtJpimHBE+zRE/VqEKehowRkqaMAO8JolyMTVsKUW1tai68UlmaiEJtjubpDGhIXl30jp2EinuaQblXDPzat4BjUWFUTzqzNz9fWsC/lo3hc7gHKHkxE6vXqgHft72+89eMW3uByY2+Xybd32vv2I/MfGFn7nR6C/ona33+GHXC/2TRXX/PxYG/8V//3/us/o/+wRan/6aM2//nlv3/+YXe//5UW3//lMW//+XRX//5vk///oTH//+kg///6En///jo///9cn///uw///9/3///wa///+En///wo///+FA"),
  padded 70 2048 17 504 (h6% "AYcmE0DyAsuolAbKWFmCEFQ1gg/FH6Ai4hJ7fI0KrnU1phsGdTNz0oyh7oCv9RHWzgKWIqznUYZd2Kvc1EfXZL0trF/BSjZ+uYPzYo2VQcCvsOjm9hwhdkR737xIrLkem2K5D3zVQFfQsI4T70ancfo1nV7+CZFyf1lns7/J/nwf7uT/z/q1xEf+Z1yr/4fFsf/diOr/9mFlf/1jPD//T2Of/9Knz//0rPf//T4j//9XYf//197///Ypf//9Xb///yzf//+wj///3Xf//++z///4Cf///Az///4H"),
  padded 70 2048 17 517 (h6% "AabC21EEWrjwnoQTSF9q7zI4yZ6pIWrxwRNyVlcLMS40hl8k6ZOWvgRiABupBRqQ70aaY0ESU4+UASzR/DSX1fuBbJMcZ1aVlR1zbIjhpcT2G6bowawddwGd97yU7t6euX9H74h46VfVF43D8OeScfrMZVj+PtpWf2vLt7/QMJ/f8O5T7/tc1af+m4gT/5eivf/iOpL/97sjf/3D4z//aZ4f/9mO7//2b3f//a0z//9xzf//3ej///d6f//9oj///zkf//+x7///3Tf//+9r///32f//+/L///36"),
  padded 70 2048 14 530 (h6% "DkIMEYi9dH7FTA0fYyyZ2IHhe+opGh1HgKN5/Chdsud3NSFA1p3PYItQjfZraRoUykT0zS3qrIg8IW4RJd7CImRyZibjWbVc0cmbsMbKTkhF9KdTqIzLvZ6FNebjF0T2rHMWfJoRyr7JMfsfky3KL9quzcfzeVAj++MJRf6t+Yj/lfr8f9+IhL/2TJDf/Sx7j/8yndf/xzsz//C7Cf/8ATz//vupf/+/cz//8Fjf//xAD///F5f//8SL///u0f//+hT///2Wf//+5r///3if//+9T///3sf//+9r///3tf//+9r///3t"),
  padded 70 2048 17 544 (h6% "Aet6OXEr5JbQtO92zGvxS1w/rgSbJScQz5Vwb45MPQrC5umOHwPdGfdCI0iu6SvbeJyivhYmV4ce+S6rrqTYrvqV7PS0NvbAqTIjfzD5Sczi2/bsDpdPeFqAKz0e2zMe74PiL50u5Yfc3Lrb88GEYfvSRID+mqf+f4s6dr/ashMf9FtM7/xzqRf+8eqD/7Gypf/p4WD/+epaf/5fAL//k2Lf/+R3D//5MZf//lnj//+ahf//5x7///l0f//+Bj///0mf//+zL///3Gf//+6z///3df//+77///3f"),
  padded 70 2048 18 558 (h6% "AQhSv8CgjTjwYG51njlGgj0hpJyeE4uY1ks7dj3mYt2rA5fMhcIANHGhGmT7hpox9WpTamHLrLn5GNfH0d8si0QkRpFxqENqcD5Bw+/QVuhFjtd2yKKlvHuDPR6ud1sPg9AaZ9Ms5vPwIvl1+n+nHv4hqvt/YPvhv8xJ8d/vj3Qv+uTVt/5zmLP/irV9/94pKP/2fK5//WVPP/9OWl//0e6v//Rd1//9Icv//04l///VAv//9Up///0Xv///FN///6dP///Zh///7ev///cp///7nv///dE"),
  padded 70 2048 19 573 (h6% "jeTmIFXMh7IzTfCbHlbovxG+u6fKRCYtJeA1baNT2+HR3XEw/Qjlhq6RiHHETzMJ0aq1kveW1Qkk7BshyPZelINDU8lriboJMhjkBpGfdP9ouTu+8KMeYj0nj2WfcEfHdwwb67CUHfjYn9T9h+f0fypXZL+5UAzf6R+pb/jDMkf9w0+z/1MsCf/NHDb/8WOTf/vpiD/+4uAf/7Rfr//seOf/+xYb//7Kjf//tPb//+26f//7W7///rGf//+RT///1If//+yr///2yf//+3r///3B"),
  padded 70 2048 18 587 (h6% "ATA/YYi3JPMEbQfIhkAyjH0lY5VzlYqmhwxHmA3m7VUhw94pf2IjYU6pK7BY1KKOPz5XY2varpTj8dihry4s7WvT1rzceAt9Sa8ty/dM3uugWWN4KHEMvQjEmV7mCNvPmTjhx9tAJePzHf1l+5MfZv6C5qp/goXCv9eWh5/zRscv/BYYV/7TG6v/p9Sp/+bOzP/4/FR//hkLP/9/bF//3u/P//e1N//99pv//4FF///g1P//9+V///2gP///LV///6ov///Y9///7Tv///bB///7Zv///bQ"),
  padded 70 2048 17 602 (h6% "Aosu4FGGP12o50/gZIedknJOp0YPLSGoHRmgB77OZmaoaAK+5vRprHBCaGbA1U1F2XSyn3bjXvHBoTIS0DSaN4ezTaJh4pcMFQfDn1PjbdpRMqLxj5uFepB0er39ll5fRV20T72UW9fo01Uj+BPG4f1Y9cL/IX65f7iu07/pp3zf+SjiL/30pCf/Z2Fr/9SaDf/z+Ur//MD5f/8lir//yAtf//IB7//8kMf//yl7///Kjf//8bb///uif//+ar///1Uf//+w7///2bf//+0T///2kf//+0r///2l"),
  padded 70 2048 19 618 (h6% "rffk3GfMUYQ9QhmTI8NBtZSn0SsLzeu3xq0YBFO8ybjKElJ1zSMdGcaeURvuVVQefq2ZEfWYK4cM7Lb3RLakN6M7clcAHccxcQLplcWfd01AtjyuovsewbZ3j4rh96fVtO7L8QTjgfrMOxT+Ot3Df2kEVz/Ow3gf8Etsb/saTVf+ghQz/45nsf/fCIb/9qupf/1tSL//TwKf/9Gsb//0Laf//Q0b//9Grf//0ob///R7f//80r///vwf//+dj///1Uf//+vz///2Of//+yb///2V"),
  padded 70 2048 17 633 (h6% "AuZQC2G4+MXpAyKCwJamop5WqBCaMVOPwZvKNxQPf+M1aI9vvxSu2f5iidsDNV0uHGq6DtiWYlwC1TOdUAMa5ly17e50h1cskixzrPEiMd/pt5zz0PAIe3SDnL5V2y+fZtOjT8n/YeftVeer+a3y5f3nbn7/UdtFf8i3tr/u2C0f+syCz/5133f/jipz/9/wJf/3Msb//aVOf/9i5z//2Ayf//YNz//9jhf//2Ur///YAf//9JD///wtf//+fj///1Rf//+ub///1/f//+wj///2Gf//+wz///2G"),
  padded 70 2048 18 649 (h6% "AYteepDp2nXIiNb9hE85LeAtYtVIGbumfg5xR1poBo6I9Gq40TJofu8BTR1uWrJzeIte0Z2Asf67gRosEa6NnD1SNwjyR5udym5d2ZcZxvE6Y916apdrve09Md8+f97vusWjl+e1I7P3pMIl/S8ATP8SC1d/syPbP+e3pN/4gCZv/by95/9VW6v/zvL9//I/9v/8PiZ//v/cv/+9gN//7yRv//vO5//+94P//73l///ugv//+s1///4uP///QZ///6lv///Wd///64v///XV///67P///XY"),
  padded 70 2048 20 666 (h6% "aRuVUj3nUAskEkRAlMxO4EveE9Ums96BY79rkOITOZq1I1m1Up5UNKNVSNiUrY20cRgjcIzssf11ZqFoxvtw2UQ9xnAoguk3vWZ3IRZFvJqL4x641+qPhxOzp9QeNgPwX5V5+orK3v4hoOZ/X4hwv8tKe9/vDkpv+qwZN/5cyJP/gh3x/9sXzP/1cPp//Q3Rv/8y29//yZtv//Hut//8cYP//x21///H+v//8c9///wkP//+zd///5AP///Qp///6hv///Vl///6xP///WU"),
  padded 70 2048 20 683 (h6% "b52RlkF1F2wl+9e0Fc/cdUxlnQhG+ZCDE+K0H1IkzmiNK/iRDKJ8ub9XQd/UrnlJ11iPdugs4qrztrb1fBt6N+fZynAkMOrkzx930X+3vOGxMZ7U+lsPkfuAJ9hCiiPx6gXx+xpzLv5U1RF/cWLOv9Fglt/xFWnv+1UL9/6Sdsv/ksJt/+Af4P/27IB//Xq5v/9RRZ//0d2P//QcZ//9AEP//0ER///QcP//879///yPv//+4t///5NP///Qt///6cv///Ut///6pP///VQ"),
  padded 70 2048 20 700 (h6% "dlNF1kUaBqwn7yetltcjmwzuWRVnP36T5AXp4mo2QXkRNHsALKaR1p1ZLwKIr14UWxj3zrvtEW69VsuM0sODH4UZzjgU5Ox4OAd4dnj5PSPeiF7vAg6vnAS5x9wNJuPzUSzd+5yQbv6C9uF/gWLVP9bNqR/y4cxv++oY5/7Bk4P/oUox/+R+qv/4NHB//dhXv/9rR9//2OQv//X0V//9eFv//16p///XeP//9Vh///zmv//+81///5Vv///Qh///6Wv///Tx///6gv///UM"),
  padded 70 2048 20 717 (h6% "fURq9kjaBc4p7iuMF+Mg9E14xqQnheg3RCksu4pHotBtPOkOaqqXlCNbEkShsD0UEJlc9gGNPoYY1t9MM2uLngI10c5wJu306qN5EVO6PWGoAR8HLp7vpUoaB9+JB7v0mXOB/BLdwP6ssCZ/j8gIv9uo4Z/0e7Jv/G4c9/7rFnv/rgbV/+hOTv/5UPN//ikkv/+BnN//3uSP//eFV//93dv//3eF///dVP//9qp///0tP///AB///5bP///QJ///6QP///Sx///6YP///TI"),
  padded 70 2048 20 735 (h6% "hGWi9kyuqtor9VuwmPHvJE4D5ycHzEsNREw7dipY0phpRTOQsK6G5ktc6HWhsRThbFm+UvINabFK9vIaGzuTqY4Z1S+a9u9Zpy95oamxvZrww58deciPrctIh+K23aP1w2zt/H2vRv7SKhh/nKTOP9/57d/15iWP/OI+J/8PalP/uR2R/+ubVv/6Rht//m5pv/+UqJ//4/wP//jXx//+Mwv//4w9///iLP//971///1lv///CZ///5dv///Pl///6JP///Rt///6Pv///SA"),
  padded 70 2048 19 753 (h6% "ARd9VgChN7eIXA1aKjQJEpAdIHD5kCXMeojea5Yk08GDgprFDx1kx5yyvWcnwmPM8Oy0OMF32yZXj04IJaQHNp7Kc7DDVyXhUlnS9FFkGnugf2U+ZDmSn2tAEm/LQJ2n7aXau/m9AhX95+k2/1Bcqn/Hp/e/7k/JX/qRmS/+Xqn3/4Wdq//c9Fn/9jRo//1UEX//Se+//9Ck3//z7Q///PWX//87K///zGX///E+///7JX///iE///8vH///ne///9A3///oU///9DX///oc///9Dg"),
  padded 70 2048 20 772 (h6% "k0Mj4FSavdUwHmrXGxj6So8cuDEIWTeQ5JHbqaJ6roeFVWeILLYnto5gcLG7srCVG5p2l3Wtur5r1xUgyzuih3cx22HFavHiiXZ6piSMPgGDA59FFS7vvMk5t+hGYov3yJpN/TWoLv8SNvR/snVvv+c92l/4Q5BP/aLA9/9LLuP/yzjx//D03v/70HV//t0Av/+y1t//6/3P//rnx//+ttP//6v9///pgv//+VZ///21v///FV///5cv///OJ///55P///Ph///59P///Ps"),
  padded 70 2048 20 791 (h6% "mvrILFivMqEyPobwHDA7r0+p42QIn33cdLRMpTKLS8adXUqGLLnWlr5iIcaXM3QuelrNbwVN4KKYlyVfEHupXkql3jWbRvMIR9d7Gx3uvi80s19WliCPw1vWJ+qxg9v4p8C5/YRoZP8taj5/u6ZYv+pHTJ/5PqMv/fH2l/9jlQv/0o5x//MbPv/8bbN//wjAv/++rx//7xvP//uzl//+6Tv//7gB///sPv//+ep///3Qv///GF///5Zv///NR///5wv///OZ///50P///Og"),
  padded 70 2048 21 811 (h6% "UWwmsC5o/wmaMZRlzqQnEMgbW1JUcpxEUmslQBVNzYvksn76vF61LRIx4hVHmhgSHC2QOHqnAlSqw5pd4B3X5rIA8G17+XoM2+89w7dtHyyl5i+zUApX5KzMI/Zxd+n8uIbG/uWKN3+i2XW/4egUH/Z7Ie/9Da1X/xuew/+8aA3/7HPq//p6pX/+eji//5cG3//kXY//+N6H//4vQ///iZ3//+D4///3PH///TA///7yX///jO///8qX///mI///8z3///mm///81A"),
  padded 70 2048 22 831 (h6% "KrjZj5hBvvhNo4/IJ5iKZhQw65niSqmH7T39Kmqq6xB7WyJudzA5uy9ZVnMeDTlZ5dbcBFibicJsxdDUIsTteCKCeNXJ9z1GTAAe+waCj6ANdkfdWBvL87U5jfu4fFr+idUIf4Kvhr/W3Y2f8sXZ7/vV57f+t4i7/50EOf/i1vj/95sgf/2jzb//Whff/9N+z//0Ukf//P3T//87pf//zZj///KLf//8Ez///q+f//987///xof//+Tz///y0f//+Xj///y/"),
  padded 70 2048 19 851 (h6% "AWYb8mjKjUFYcXewcz73lHyin5JZ0t6SIEoyHq91dsb7aufCfNWIjYRGzcCW8Wsl9vk3d9UpXI84s+6iHczHdyVQw8tRDMHsDG8g+JIIp31H4YK/BbOPn6egFy/hX8MH9ZaBG/yHZwX+3ap8/6MSz3/i4Pe/9xG/H/1SOW//Nub3/8ZgG//v3p3/+5bi//7SQH//sQq//+ut3//6ze///qcn//+h4///443///YM///7+3///jI///8kH///lE///8qX///lW///8rH///lY///8rA"),
  padded 70 2048 22 872 (h6% "LtfrbJplMGVOu3fmaCWJqNR24LSybNfoBU5udNCytB3dXsMUvTHjbeKaFmMBDY5yk2cBGxgjmaV0JdeDxMjwO6+gefT+BL24vDZfJ8XI77E3i7fjzQbr9hbDPfyUwZD+185uf522qj/gCQMf9dEI7/zS0qf/B8b7/7Xjaf/qXfz/+dRBf/5Hu7//iBwf/+AS7//3qpf//dsD//9zBf//2vj///Wif//8vb///s/f//+A7///xdf//+QL///yPf//+Sr///yX"),
  padded 70 2048 22 894 (h6% "MPJvQht6ZhEPSBVqiGvPEnSZd6lqfZwkmVZu1PC2dk+aYH/a7DKts0UacN0ErbY+RCcSUDVToPVwedqRYQbxfDxTenYUt73rxDBfO5HQb7jATBfmnN8b9x4i9fzzMBz++Pk/f6ke3b/j4Asf9xTLr/07GVf/KJrj/7/8If/tZjT/+re8f/6Iv7//mjgf/+T8T//49jf//i/z//+IEf//3/7///bFf//8+r///tpf//+Br///xTf//+OD///x7f//+QD///yB"),
  padded 70 2048 22 915 (h6% "MxTwXBySPM1P1Ui/aLIAIpS71f+6ji56WV5MvWS6I1dYYjCPybNxc3Bax/bw7dxak2citMGDp+N91d1yPhLyqN0Geu6E1j4bIZyfTdlx77+sDqfpLrlz+A2YPf1Imwr/FtJef7NVdj/nS7tf+DO+T/2XDVf/RWhT/8jMhf/wCG7/+3xXf/7AqL//qbaf/+kqj//6Dwf//ndz//+Zrf//5Cj///e0f//9Kr///uHf//+Br///xGf//+Lz///xnf//+Nb///xs"),
  padded 70 2048 23 938 (h6% "Gp3Nvg7VXODIMQi3JHvPAIpu3zU1Tzj9GrL9bTNe2pyEMelKw5oWyOiNjZ3I1wBMb+uZG3Q11zSOIvASEJF54G8Eva8OqR8jZWtPr052d+L+Qav1wesp/HLqiv7KrGp/mMA2v941Vt/1KUev/JguF/7zzFP/r0FB/+g4mP/5JxZ//hKQP/94NV//23DP//ZZp//9fZP//1mZ///UJP//88p///w6P//+qB///3Nv///Al///4bv///Ep///4pP///FU"),
  padded 70 2048 22 960 (h6% "N2hTxZ7EzwFQ7uj4aTzlwcT/T6DarnYR7W2A5SLBL8ysZWfR3TTi+6gbax1Y7iMvlUdA8CL7tJIEVeKsVjL0xpile8Xjnb5vL0YfbgrAD8vEqZfto86D+anSQf3ajHr/SXA9f8SGRz/tArkf+g+Xz/4uajf/dHiD/9cYdf/0Rgz//LaXf/8ZXr//wh2f/++zT//7wnf//uVb//+0df//6mb///kPf//9bT///unf//+AL///wnf//+Gz///w8f//+H7///w/"),
  padded 70 2048 23 984 (h6% "HMuXhI/vPxYovWielMCt2vKQJ2mdXw+5zLppQAZiRs7Is3b2sdrIW6et25vWtyH71DunaPjp3SyPDPKEmht63MjGvhLdrt9KJjPPvhK1R+iDZ/v3yAGB/S0hMP8MRBB/r2KOP+XbU9/3sOpv/WnF5/82ImP/w8cl/+5spv/6+8x//pmQP/+eIJ//5dGP//kdZ//+NMP//4eN///fQP//9ll///zFv//+wR///3Wv//+/Z///4KP///CF///4TP///Cc"),
  padded 70 2048 23 1007 (h6% "HeUGltB8W/6pAyGapOKeW2KgbUxRZr668L37qS9j6TsOtDNiDtsb1cTt//x1NzGSihOt+jUV3+SwFvOf0MB7TfdSvj9IdV9bQuJPxIr9t+rpxXP4p4CR/XzW/P8oIHp/uOzTv+kORN/4vbfv/cAZl/9RP4P/zBo1//Dr4v/7twd//s8UP/+tCt//6d5v//ovV//+ewv//5kB///jav//90l///z2P//+yJ///3WP//++h///4Av///At///4Hv///BA"),
  padded 70 2048 24 1032 (h6% "D38+FciEYBaUpBF5woIEYc1YLspYtx2oTmC5AY6yvls+2nQRMo21wCCXEUMH66Al8ZHaEwJM8Te7QXpTnDQ921jB3zQWFE+1d45n5TghG/aLYhX8uI1I/uIwcX+ggME/4LNhX/XxH+/81RU3/wXUK/+0bkn/6ah8//mJjH/+K9a//35iH//c20//9qVX//2Ky///WuH//9O8///zan///AU///6N3///Zs///7p3///eu///763///fm///79w"),
  padded 70 2048 23 1056 (h6% "IBjmyBGU42/pjKjsNSULY9rAB3s5dY0XRsTQFdhnAx3ItZYf4Zu3yr0uQ22LJ05Aigu597Zx5NH54PWdER18F/ECPo3y2R95Vwmvz9SCh+8Rkyv6J53B/gTRXP9XTb1/yPXVv+5kpx/6eu0v/k4Jh/99gQv/2Zdl//TwNP/84gt//yPsv//EhF//8DHv//vX1//+5wP//7OF///pov//+KZ///04v//+0J///3PP//+8V///3qv//+9x///3vP//+98"),
  padded 70 2048 24 1082 (h6% "EJkltykP5duk6B13QqK2tKlnqG1CvlQpUGQIX9+0PSE0mx46FQ4ALLGXMUfYg62xzlXftW0G84VpHHtAe+G+OND/X1hObU/DPwN36l0ks/ht0Bn9Zd7q/x88y3+1k9S/59QA3/hNci/9mQMn/0P8A//Htx3/74HK//tFPH/+rDe//6KhX//m1a//+VIn//49S///h/3//964///19n///JC///6m3///aM///7kX///di///7vn///eG///7xQ"),
  padded 70 2048 24 1107 (h6% "ESXLuilU+C7FCYqE6rKmgk1vJGlQwcpF02Wb3Q+08ftXG24ASY4iy8nXQA9ya7PmLmniRP3U9I9Y+nuqfNk+YlLGX2hEWE/JRXuX7Jig6/k9jMX9r+7U/zkgJ3++ckG/6s4In/lH60/96ZrX/11bo//Ph0H/8dvY//v2S3/+3w+//7DgH//qua//+lsH//6Bu///mRn//+LW///25H///ME///6uX///aK///7gn///c4///7pn///dU///7rA"),
  padded 70 2048 24 1134 (h6% "EbFqxWmZLwQlKmHhgsI6VmF2a5VSxSOJrGcgN3q1nyidG7n/0Y5DnEDHTf9HC7m4WrnkqOcm9YZRRXwMbt4+iHs333bdrC/OwUP37p4fa/n4uFX98lRo/1A4BX/GUYO/7W8SX/okDK/+MBXX/3NwW//WS03/8+Kk//yOHX//CnE//7z4X//uAu//+zmH//662///p0n//+Yy///3o3///OY///6y3///Z8///7b3///cI///7jX///cg///7kQ"),
  padded 70 2048 22 1160 (h6% "SPHkLSdzF2EVKwXoK0YE1TX2FcR7IY6y3aJdCm7ZFi/zcAqVpbmLRardbLy67vzM3EebmC372bHibfGc/xL6rrw1fhEQ3z9PDXPfwdGWb+qH2sf4uEZr/ZOS2f81UyL/vw67f+uY47/5t8yf/hrm7/9wsxf/1o2D//RDLf/8vmT//x0bf//DMT//79Rf//uq7//+zEf//6Pj///g9f//9Aj///rWf//9mb///tbf//9tj///tzf//9uz///t3f//9u7///t3")]
def p540x173 : Grid := ⟨127, 53, 84, 120, 8, 184, 540, 19659, 10000⟩
theorem ok540x173 : p540x173.block v540 540 70 173 23 g540x173 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x196 : List ℕ := [
  padded 70 5120 24 1188 (h6% "EsYBgUofR5mFanKlIuBiMsmEZucsy4Xh0Gn++Os25FI73Eed0q6AS8l3Z5PUW8RS8iHo+0BA90GCbHy645q+y/Eq35B8HK/YToPH8hzqo/s5+13+Y3Y0/3dHyH/TiYo/8dERn/uQYC/+o+V3/5d2K//hQMX/9yT4//2AiH//TzY//9AAX//zJO///JI3//8Si///vMn//+s2///4tn///Ra///62H///ZI///7RX///am///7WH///a2///7Ww"),
  padded 70 5120 25 1216 (h6% "Cac8/SUwd8tKxMmX1Xd2HFzFi7DzZ0boZjWskWIbviuMrkSor6dOHhADuaHRUeSQ1jr1doG+fAOxsT6EGBRfdM2IL83VCefuOL2b+c6/Gf3hgeb/Sa1Hf8PYjD/shk+f+dC07/4TA0f/aY4z/9ME2f/y08D//DjGf/7wOD//tRtf/+u1T//6kEf//osb//+Z4f//4mb///aFf//8ir///pJf//9ar///sTf//9lz///s5f//9nr///s/"),
  padded 70 5120 25 1245 (h6% "Cep60HVQpztK0/f6cX6ELOTIxm5saLubxTZR/zYcBnOSjmO9lbdbRJcbvxrwoebOULb2XUjcfF76QL6nkyXfglnOr9Lpp1fwF5lb+nvKCf4e3Kr/XwOof8sfLT/u9Nff+pyP7/5UZDf/fhUD/9lTQf/0uNz//MdEf/8ZHD//wI+f/+7WT//7ZWf//sIj//+nof//5a7///dAf//8rr///paf//9Zr///r/f//9ij///sdf//9kL///si"),
  padded 70 5120 26 1274 (h6% "BRZ6fXq4J9URcWmlsMKxVwNl86mstRFqgxt4UcTuJbV5l0Cfqvuz2D394h/fiPRzSsF7mgFDvlm+b99kITMPx2Jxp+vF9MP45Rj1/YwIBP8q/8Z/uQwrv+jMVR/4jg4P/agZ9/9G3Lv/x/9p/+9mqv/7Lg9//qDpP/+eDZ//5Shv//i+h//+DHv//3gd///Zhv//9DB///vqv//+ZN///0xv//+sB///10v//+vp///2BP//+wQ"),
  padded 70 5120 25 1304 (h6% "Cm46V/WPPMFa8UPmeYwHNX7O6egBa3q3hLeHvfocjMbObp0SCBdzV+RryQ0B2erYs1D3+ncCfQE0wb7mKwHfmhOQD9u+tffzUgQz+6RDNf6HOJD/gwvNf9dR9z/zARXf++15T/6/rMf/n4bb/+OHFf/3xCD//aqLf/9Z3L//0pGf//O4L//8ryf//xaL//+8bf//6o7///hKf//83L///pjf//9V7///rRf//9b7///rkf//9c7///rn"),
  padded 70 5120 25 1334 (h6% "Cq6FfVWti+wi/1h/RZJ5DprR0cJBbMUBVbgYJIVcyuxTbrdkxbd+UGCbzYxsmeyo84j4soJBfUjsbL8BoXxfpGhn79+P6af0tIJb/CJ7/f6zUdD/kiiUf9xl+z/0rUUf/HeoL/7rWef/rQq7/+eeuf/4+mL//gRcf/9zQj//2ZOf//War//9LUf//zZz///ELf//7FL///imf//86b///pef//9Tj///q3f//9YT///rHf//9ZL///rJ"),
  padded 70 5120 27 1366 (h6% "Arta5A1ywyLuwz7fvmYruIM1Jrz6W4AF+k4oTVY3QWeQs7QIYF3iJKCI9G7umHuVsHo+VwN2n2KqjA/Gq5Yn63JCY/jAogn9fMfq/yTYJX+2pHA/5+LPH/g39o/9iTcH/zwSE//EUtn/7i5+//rJB3/+gQM//5Q43//iMq//9983//3L0///ZZn//9Q0///yoH//+26///46n///PE///6U3///UK///6m3///VI///6qA"),
  padded 70 5120 26 1397 (h6% "BZWTeHrz7e3VjR24iM9X7kZrpH60t5bVrNyR3u7unp5k93O6RSPJGS096tHsoPfzAqZ8/GMPPuORHR+YzfXP2ynCl/MRPiv7iT59/nxZ3v9+0Ch/1biCv/JquN/7t77v/qz6t/+ZMCP/4W69//cXPv/9dC1//0krv//Njt//8j8P//xCB//+9yv//7Nd///n1v//921///yOv//+eh///0iP//+m1///0/v//+oZ///1Ev//+oo"),
  padded 70 5120 27 1430 (h6% "AtnU+SmA809cycE3oWkc7pG2dh2gHBMX8Y5nziJnXGW9q79TPpXmyqOW9lDUNXxVnRE+oiuSn3+YuQ/RnTj374N4w/o8sTX+BP5e/1TDS3/HLwI/7XytX/oUDi/+JCqn/218Q//Twh3/8ubE//wylX/+6tK//7J83//qpu//+izX//5oM///jdH//94s///093//++4///5QH///PM///6MX///Sk///6YX///TM///6aQ"),
  padded 70 5120 24 1462 (h6% "F0RZACw9+1RGZsw781QDA4W4mYws4ruql3Qo0o+7Rg8uniOobG9HG1JHuUSUY+VXKq32GooA/GIWo36y9FO/iiQu39b7G0/x9vp3+0fKO/5w3wn/foSO/9bDqn/zHPW//AyVH/7P5I//plYn/+YSy//4pK3//fK+//9vgH//2IE///UfX//86C///w73//+ue///4Mn///Ks///53n///Q2///6Nn///SE///6Rn///SQ///6SX///SS///6SQ"),
  padded 70 5120 28 1497 (h6% "AXtqmazHKJZRZ+m7wjXqP7Mb1GB+jkwdTudQXIjjui0UjeSfuZT1awG9e/f+a758qzIfcNQPb8vl6hftVvSr+WzIPf24ttj/OUmOf714br/qHi3f+O6eL/3CR2f/TXpr/8mA6f/vruz/+zVtf/6erL//nBJf/+Qxr//4Wof//edL//9q0f//1Mb///Jxf//7PT///hyf//8sL///nQf//9AT///oYf//9EL///ol"),
  padded 70 5120 28 1531 (h6% "AYJgzprKV96uaVlGPzaNgMEcG88r7mrlsAddbGVDv6HoVebeBF72U1f9fFR2cL6g3VAffsKCT9ErTWfvTLNz+iQUNf36e+r/UHWof8V8AT/s1mvf+dZnL/4N8jf/ZbE7/9EYof/yA+L/++jrf/7Tez//q0Of/+h27//5hnf//jdr//9/lf//2fb///Orf//7gL///igf//8sj///m/f//887///n5f//9AD///oD"),
  padded 70 5120 27 1566 (h6% "AxI7bd2a0hIu1XL6HW5SWoy4vy2YXQ/soC7TZEfXiXe7m9Hoo+HuVORW+VNPJH2EGVa/FvDU36vo8W/iJBxX9ZHMK/xqrc3+yjFE/5ksq3/eeSA/9UPDX/ygHS/+9X7n/69Vm//oDCX/+QWS//4BEX//cFK//9gkn//1BM///PSn//8hm///vG3//+lQ///3aX///F8///5X3///NS///5yn///Ow///53n///PA///54Q"),
  padded 70 5120 28 1602 (h6% "AY+odMDQX5qnbAwYLDe+GXgcoBxVTqN+gnd1Q5rLyYTdpernDcb38kAUfPhnJj7gk16flxsgT9pQmvfyrRKT+12bvf5qL/r/d4mwf9LngT/xXCmf+1UiL/6KBUf/jR8T/91fyf/1woj//Qcpf/8nG7//wybf/+8hL//7Vtf//rJj//+fHf//4bT///Vzf//73L///jRf//8qj///mQf//81b///m2f//83b///m9"),
  padded 70 5120 28 1639 (h6% "AZX3nvLTN5Z9bU9zeDhLngtc3R+o7r1m0ieAGLaDzfpb9ey1hyT4qqDVfUC4FL78eQwfobAp795Czef0H0rD++LqQf6ZVcj/h+luf9h8iT/zOj3f+/IIr/68hEf/nQ1j/+JMjf/3QEj//XhQf/9H7D//zHRf//G0b//8CLf//uED//+q5f//5Ir///YTf//7+b///jYf//8oj///l0f//8xT///mTf//8y7///mY"),
  padded 70 5120 29 1676 (h6% "zgkfD2r6N4y3Qp05XGlDr86LgIsHau34A8Ui7znpEsDE9zHkO3yqqlS+wayJn4sGrM/VrBWX8OwYQ/q28Zn+LWjW/2HFL3/LP/k/7rfTn/pwEw/+PexH/3RUm//VdPn/80g0//xEqX/+7LG//7H4H//qLc//+fDX//5PE///g/H//9pS///zbH//+0i///4G3///Gw///5L3///Ku///5aH///Le///5cg"),
  padded 70 5120 28 1714 (h6% "AaHv+cLYkq0Kb6wH7TlSStDdTY0WDuzLvdeTxS0z1gSc/e/xcpj58ldkfcBWYj8tWpnftBlFT+UT5+f2mlZb/MX5Yf7pFEj/o2nMf+HMBr/2Uhxf/PQfT/8PAdf/tuXz/+o79f/5oyL//iwhf/97s7//2wcf//W1T//9Gsf//ygT//+8mf//6LD///bxf//8Gr///jPf//8iz///k2f//8oj///lKf//8pj///lN"),
  padded 70 5120 26 1752 (h6% "Bp5e5hNsVrB9wxXjcOcur9N2BHupPAmAkN5ypkLvZoBYF8WIwSvqDO0l9+Fk+v0KmsJ+8D8qv6AE2J/epCAP9Jg8N/wqUmP+u4ih/5ab0P/eXo5/9XXTv/zBup//BS7v/7WdN//qVWP/+cuh//4/uv//grR//9z8v//2DJ///Qsv//8Mh///qKv//9zl///whv//+MB///x9P//+RR///yQP//+SR///yTP//+Sd///yTv//+Sc"),
  padded 70 5120 26 1792 (h6% "BrQIxqt16dQdx0GMCOj46V92xjkgvFoupx6Tu+9vc9u558rXi3vsIEcd+K3RwP1X9k5/DQhgP6qMsd/ibWiv9e6pV/yhJmv+5AbN/6Qnlv/i0QF/9uR7v/01iR//KQoP/8B+B//tkNP/+rxB//6EKP//lbd//+IiP//3Zx///WLv//8hp///rUP//92t///wiv//+Kx///xtv//+PB///x8v//+P1///x/v//+P9///x/v//+P8"),
  padded 70 5120 26 1832 (h6% "BsjYg6t/ESLZyzlLNuqqv6d3fMQ4vKXVTh6ym3dPgEM5x8+/YBPuCQTZ+Wj0MP2ecI9/JyJMP7QNiN/l0/6P9yDFF/0K4DP/B+K5/7AYJv/mt8V/+CSnv/2aMB//SA7P/8nb5//wVev/+4l9//6+Pv//pcR//+Z0P//4h5///atv//8yt///sNv//945///wgP//+JR///xdP//+Mt///xpP//+NV///xrv//+Nd///xrv//+Nc"),
  padded 70 5120 29 1874 (h6% "25afvHD4VFg53yoiHYhZ308E9GTXnYnPW9nnWFXxdqOY+ogRMH349US/QmUGX7vHkS/n1MXn95JfW/0bnh3/BhVw/60LE3/k7hI/91Gm3/1Dzs//J08H/74j0//sVyX/+jvy//5WOX//hu0//93m3//2Zy///UG3//8uw///vMn//+gI///2cX//+9C///4M3///Du///4ln///FI///4qn///FY///4rQ"),
  padded 70 5120 30 1916 (h6% "bvuGsLkArb+dKHheTtw9WQeMgW1j0uKnGe6dmT75ZNFDfYZtiz8WEqifqud0T+GCzVf1Pnfz/EPXwf65Sgz/ki/ef9u0Jj/0NMpf/Dvdz/7RgVf/osW7/+PHWf/3m57//YwSf/9LXT//zLUf//GKT//76Lf//tD7//+juf//4Wj///Sxf//7WD///eqf//8EL///hYf//8OL///h8f//8QL///iD"),
  padded 70 5120 30 1959 (h6% "cBzYeLl+GUhdXg3irvLMLReV3HXb1rUGjfAnLFr6ALItfcMykT8tYzYfs7Roj+THUDf2b+dr/LF8if7f+Yz/n5laf+BFez/1u99f/LxF7/764cf/r9pL/+fVdf/41xj//eoBf/9mwD//1ISf//O3b//8gAf//vjb//+t1f//49T///U2f//7bb///enf//8BD///g1f//8JT///hTf//8Kz///hY"),
  padded 70 5120 29 2002 (h6% "4mG0W3PqWTO7IV5NHhAFIi89O81XtIiYE+MoBp31IQRw+/X+836FY6o/d2tWn895PK/vBj63+iekU/4FBDn/Vwge/8ifQn/uKEe/+lmS3/498K//dmrH/9atI//zzO3//HTa//78K3//tke//+san//5/a///jQX//9sU///y5H//+s4///29n//+86///37X///Ai///4IX///BS///4LH///Ba///4LQ"),
  padded 70 5120 29 2047 (h6% "5GziV3TK+ys7gGy1njen+I9NhBTXux8wq+XIFBH2KKzO/FvQhX6sFdM/heOIX9TLta/w8xP3+tboe/5CR+X/bBMi/8+47X/wgpY/+x2DH/58fy//igLX/9yx4//1nNX//P2w//8jrX//wW8//+4tX//60K///mq3//950///zqX//+vO///3A3//+8Y///3zH//+/U///393//+/6///3/3///AA///4AA"),
  padded 70 5120 28 2092 (h6% "Acy8iDDrPwoSd7Pe3Ly5mupeuWgKz4J50gfQagor7jZEHflyAxj9nqwyfyYEVb+zMp7f5VuNr/bnOif88ZtL/v1uVf+r91T/5SZ1f/eRZD/9Zcyf/zXyL//Dwxf/7lVr//rk/f/+inr//5W5f//hhT//9wFf//0vz///CZf//6Ij///Ycf//7gr///d1f//71L///fBf//75j///fQf//76T///fTf//76b///fT")]
def p540x196 : Grid := ⟨125, 52, 78, 135, 8, 203, 540, 21092, 10000⟩
theorem ok540x196 : p540x196.block v540 540 70 196 13 g540x196 = true := by
  apply Grid.verify_ok 32
  decide +kernel
def g540x209 : List ℕ := [
  padded 70 5120 30 2139 (h6% "dBoG/TszqB6eFtb0Dz+yF3e1Y5N743CLdfU3iCb7/FXxfobg/L93n1ofz2oT7+7z/Ef6HHbr/f9rlf9UgqT/x4/yf+28BD/6MCgf/i6oz/9w9Tf/1MhD//MpLf/8Puj//urJf/+wyD//6WMf//l1D//+CSf//15j///Gyf//6XT///Y+f//7fr///dYf//7wb///eWf//7zz///eif//70j///ek"),
  padded 70 5120 31 2186 (h6% "OnxJNB3I7TPvHxFb56fsusPd9zKh8wZWkPsfAkp+MO87P1bFG1/DDh7P6mDOd/hx/9v9ZrJ1/x68Vv+081R/52d5v/gSqh/9fPQv/zeyV//Cq9v/7Yo1//qIyP/+Z/V//4p5v//eY1//9lwv//0t5///IsP//7bB///lJv//9RN///spP//9u5///ucP//91p///u1P//93F///u6P//93U"),
  padded 70 5120 32 2235 (h6% "HXKDhc76hotnmLG5e9e11CHwflr0+hy7xX3LjWs/L5YQn7Qlos/ky7oH9mN3i/yn273+2rWy/50b03/fMLm/9UrB3/yQKW/+6lc3/6nbu//lui3/+B7S//2spH//Usi//84mn//xt2//++Bn//7G2///nc3//95u///zQ3//+qk///2WH//+2u///3E3//+5e///3PH//+6C///3RA"),
  padded 70 5120 25 2283 (h6% "DtH7FheHoROL0KGNGe2Zg5T48lt5fVUtxr8BVihfolrLr94OyBfz4Iuz+7wSIf6FpIL/fuzBf9So6T/xrj1f+1iUT/6DLDf/iE6b/9sDef/0wx7//KQxf/8C+j//toaf/+rbj//57Ef//jsL//93Xf//1AT///B0f//55b///V9f//7Kb///a7f//7dj///cDf//7hr///cRf//7ib///cUf//7ij///cUf//7ij///cUf//7ij///cU"),
  padded 70 5120 31 2334 (h6% "O6SzEx5FO+xPUnMAB7zaduPmXUtp9lhHpvxp5mt+r8YWv4aiDJ/U1LTP8N+8h/rHzMP+Ogyh/2g01v/ODj5/79WSv/ralp/+Y5rv/4EQB//Zkvv/9I3J//yj+P//Bp1//7guP//rQt//+eVP//4fV///YLP//8W9///oYv//9ZV///siv//9pp///tgv//9tR///tuP//9t9///twv//9uE"),
  padded 70 5120 32 2385 (h6% "Hf4ABC80v3MnsKWxW+Fr0830X1nc+6NxBn5i89u/aVpV38nYNk/s0Rt3+U5iU/2zIcH/OMV4/72oO3/qQvM/+P4iH/3HRI//Tq03/8mg4//vmZn/+yFO//6S8H//ljq//+F73//3Ic///VrH//8q6///tyX//+Rs///0fH//+tC///2MH//+zq///2lX//+1I///2qn//+1a///2rg"),
  padded 70 5120 31 2437 (h6% "PE2fhd6LPaYPbwuNl8hdMWvq7fGJ+CDUmP0Zjpt+8lHdv59zax/d8L0v9CoCd/vzEJP+oqBB/4wjYP/aMQl/89y/v/wq1J/+z0iv/6Lq1//kBSv/97ct//2UIv//TGt//8wHv//wxV//+2IP//6Cd///eTP//8s9///pXv//9Z5///sKP//9kx///szP//9nJ///s7v//9nl///s9P//9no"),
  padded 70 5120 33 2490 (h6% "DyaK1Leqr1gT3vSJZfNeG0z7PC8Hfjoh1j9ZdoAfw8FUj+qFG7f4dCGb/WNuKf8cJJT/s4t2f+a/7j/3y0Lf/WBVr/8swaf/vqZD/+wcOf/6Cnz//j19f/98gr//2eBf//Tqz//8t8f//vxb//+pyf//4H7///NFf//6Z7///WTf//6+b///Ygf//7Gr///Y/f//7Ib///ZF"),
  padded 70 5120 33 2545 (h6% "Dzhf2Bex/SUb4ednVfSKbWL7see4fmeWrj9qv+2fyjp9b+zoAYf5Uchb/bKQyf838Az/vSV4f+oC1j/44ghf/bvOz/9KPnf/x/wr/+8DCf/67Qr//oFDf/+QYL//35Pf//aD7//9J3f//xnb//+xNf//4jj///Oaf//6bz///V+f//65j///Xxf//7AT///YKf//7Br///YO"),
  padded 70 5120 32 2599 (h6% "HpIVD+9xkVdHyUTee+s+gUn4O9Xu/SI1pX707oA/oCxj394crk/0MRrH+/JrW/6hRpn/i0fm/9nEOX/zrN6//BdJX/7Huq//oB63/+MFS//3Xnn//XYq//9Cfn//yMm//++3H//7CS///mRn//9ue///xyX//+eu///04H//+rG///1on//+uA///1zn//+uo///113//+uw///12A"),
  padded 70 5120 33 2656 (h6% "D1iFJKe/EMZD5yWt5fac0Mz8gGaIfrbI6j+IqiZf1Vrx7/D7CAf6ybIj/jfiDf9mc8r/zRu9f+9lqD/6q2Mf/lDkz/95/Sf/1wBj//Ol/f/8VKb//uwaf/+vej//6G8f//j6D//90Zf//0YL//+8Df//5Jj///P8f//6az///VBf//6uj///WMf//6y7///Wcf//6z7///Wf"),
  padded 70 5120 34 2713 (h6% "B7N4NcvicfB99LuxjPvC49V+bTwRP2yLVV/KxCTv7Q3aZ/lav2P9tAft/zfUiv+8475/6dj3P/jNXB/9ssRP/0aUF//Gk+v/7n6B//q99P/+cQN//4rmP//dwp//9erP//z0x///CLP//6sl///f8P//8q5///oIv//9MN///qNP//9UR///qrv//9WB///qyP//9WY"),
  padded 70 5120 34 2772 (h6% "B7oko9PlIOb59cv3xPwtPVZ+lioNP3wP2l/Qj4ZP7y9K1/ogMjP9+mIV/1B/UP/FZgF/7LwBP/nD6l/+A6BP/2Cjp//O1FP/8Q9Z//uGcP/+rQt//5yEv//i0p//91aP//1YF///Itv//7Gx///hbP//8vJ///oLP//9Kd///p3P//9RB///qQP//9Sd///qVP//9Ss"),
  padded 70 5120 35 2831 (h6% "A+ArZjnzzeR6+2M5+H5HUQq/Xb0I38USc0/q5c0H+Izog/1oe7H/HIrc/7MxGH/mdQi/96LxX/1N4W//JQy3/7ugM//q+oX/+aIY//4ZCX//cBk//9W63//zi+///EO3//7VW///nDH//9t8///xSX//+ZA///0D3//+kM///0v3//+m2///053//+na///07w"),
  padded 70 5120 35 2892 (h6% "A+MHGi308W7E+9W6GX5zonY/bqPp38tsFy/tP10n+Wgdg/23H9n/OE/s/7zXc3/pwZa/+L7vn/2ryM//Q5K3/8VgQ//uCdH/+pN6//5iCn//hcC//9wFn//1Va///MKH//73Y///pO3//92Q///xtn//+Zy///z/H//+i6///0jH//+lE///0rH//+li///0sw"),
  padded 70 5120 34 2953 (h6% "B8tYYqPr+/mp+H1xsP04LfF++/+jP6JVXd/eujcP9FlHZ/v6oDP+ofkh/4rBWv/ZUrF/82/aP/v7f9/+vDIv/5ufh//hWPv/9sTl//1Asv//MEt//8Kuv//trN//+ljP//4nB///WBP//75p///kCP//80J///nxP//9DB///orP//9Gh///o4P//9HR///o7P//9HY"),
  padded 70 5120 35 3017 (h6% "A+ga1l3289RM/J5nGH7Ayik/i960H9ZUzk/xQfmn+tu+w/47kqn/ZsbA/8zh3n/vNFc/+pDl3/5E2+//dQIH/9UQo//y7gH//BLQ//7VMn//p6w//+XOH//4F0///YPn//8qe///sbn//+B0///yN3//+Z4///zvn//+f8///0HX//+hY///0Mn//+hq///0Ng"),
  padded 70 5120 34 3080 (h6% "B9SyO0vvqxnp+eu2sv3EXeh/MN5nv7X6IV/l6ofP9vB+B/zl8Pv+9Cg1/6cAZv/i39x/9p0gv/0Ffd//EbeP/7ak9//pu/v/+VMt//4EVv//aaJ//9MhP//yR1//+5kP//56l///bIP//8LR///krP//8yt///nLP//88p///nxv//8+5///n6P//8/Z///n7v//8/c"),
  padded 70 5120 35 3146 (h6% "A+xnfvn4o4Oa/UVMJn8AYZu/o77d398pnI/0eabH/ANDc/6j9iH/ixKo/9lNX3/zYsA/+/Na3/64R4//mfQ3/+Cv2//2hVH//Smw//8oMH//v9+//+y1H//6Ao///ggn//9Me///uc3//+IU///yYX//+Yg///zZ3//+ci///zpX//+dc///zsn//+do///ztQ"),
  padded 70 5120 35 3212 (h6% "A+5LZpn5YAIM/Y2sq38bxWi/rfWQH+LqL0/11T5H/H8g0/7Pa23/mhTi/95nPn/1F2y//IL7n/7mu6//qLk3/+VNG//3783//Zbe//9IcX//yTQ//+9YH//6u+///jk3//9Yw///vI3//+KK///yX3//+Xa///zNH//+as///zZn//+bc///zcX//+bm///zcw"),
  padded 70 5120 36 3281 (h6% "AfgCwRT9Bbmkfuea6D+aOxNf25ALL/MiNTf7hTa7/nZo+f963iz/06DMf/FuQT/7SbDf/n+0L/+HZlf/2rPz//Sfef/8kiL//vmsf/+xz7//6ILf//jEz//9qmf//zCT//+xPf//30z///Fnf//5Jz///LCf//5fj///MXf//5kj///Mqf//5lr///Mu"),
  padded 70 5120 35 3349 (h6% "A/GanrX6p9hs/gq6WH9KyPq/v2BFn+lFhe/4Hkhn/U5By/8XnyX/sttI/+bFAX/33wS//WuJH/8xdy//wFSn/+yg8//6K53//kHq//96mX//15g///Nen//700///oGn//9qK///wBn//+Lu///yNH//+Um///ywX//+Ww///y4n//+XO///y6X//+XU///y6g"),
  padded 70 5120 35 3420 (h6% "A/MLjD37NaNo/kBy/H9e2GY/xsHsn+vykU/5EugX/aRIg/81aIX/vQJQ/+oszX/4/rw//cju3/9PRw//ya83/++DE//7CwX//oRA//+N5H//3RO///Tin//8Oq///pun//9wC///wRn//+Lq///yD3//+S6///ygn//+Uo///ynX//+VC///yon//+VG///yow"),
  padded 70 5120 35 3491 (h6% "A/RcgrH7tpJW/nEVDH9w7Oc/zWGM3+5Wkq/57H2n/fB3S/9Pq+X/xevs/+0mzH/5+R6//hnb3/9o/w//0bfX//H6O//7ySn//rxw//+eJX//4aq///Ykn//8j2///rB3//90g///wbn//+LO///x5X//+RG///yQn//+Sg///yV3//+S0///yXH//+S4///yXA"),
  padded 70 5120 37 3565 (h6% "/WOZLn8Kxhy/pzXM3+BHya/00nWH/B2A2/6rNqn/jOGO/9msD3/zbLS/++80X/60bW//l+OX/9/DI//2JN3//QSi//8afn//uu0//+rvX//5Xo///ctX//808///sDH//93u///wgH//+KW///xsn//+PK///x/X//+QS///yDn//+Qi///yEg"),
  padded 70 5120 37 3639 (h6% "/ak4CH8lLa4/sRUSn+PrGo/2JKgn/JaBE/7V26X/m66y/967AH/1IFg//H9v3/7jaQ//pvFH/+SBI//3nLn//Xbu//88mX//xOa//+3JH//6KY///gHH//9Cy///s13//958///wgX//+JO///xe3//+NI///xuH//+OC///xxn//+OQ///xyA")]
def p540x209 : Grid := ⟨125, 52, 80, 142, 8, 219, 540, 22379, 10000⟩
theorem ok540x209 : p540x209.block v540 540 70 209 13 g540x209 = true := by
  apply Grid.verify_ok 32
  decide +kernel
end GF
end ShrincsGolfCandidate.Match.Pair
