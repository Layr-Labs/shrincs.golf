import ShrincsGolfCandidate.S2795.PairKPrg2
import ShrincsGolfCandidate.S2795.PairLinkA
set_option debug.skipKernelTC true
namespace P512K
open P512S Finset
open P512G hiding cond_ble an_eq
open ShrincsGolfCandidate.M167_2832.SplitFast (nth cond_ble)
set_option exponentiation.threshold 100000
theorem pE (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem dE (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mE (a b : ℕ) : Nat.mod a b = a % b := rfl
macro "nrm" : tactic => `(tactic| simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, pE, dE, mE, Nat.succ_eq_add_one])
theorem mn_eq (a b : ℕ) : mn a b = min a b := by unfold mn; rw [cond_ble, min_def]
theorem cl_le {n d : ℕ} (hd : 0 < d) : (n : ℚ) / d ≤ cl n d := by
  have h : n ≤ cl n d * d := by
    change n ≤ (n + (d - 1)) / d * d
    have := Nat.div_add_mod (n + (d - 1)) d; have := Nat.mod_lt (n + (d - 1)) hd
    rw [mul_comm]; omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]; exact_mod_cast h
theorem cl_ge {n d : ℕ} (hd : 0 < d) {v : ℚ} (h : v * d ≤ n) : v ≤ cl n d := le_trans (by rwa [le_div_iff₀ (by exact_mod_cast hd)]) (cl_le hd)
theorem get_bd {m : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a ≤ m) (i : ℕ) : get 0 l i ≤ m := by rw [get_eq]; exact mem_bd h i
theorem get_mem {α : Type} (d : α) (l : List α) (i : ℕ) : get d l i ∈ l ∨ get d l i = d := by
  rw [get_eq, List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h]; exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact Or.inr rfl
theorem bd2_ok {m : ℕ} {T : T2} (h : bd2 m T = true) (i j : ℕ) : get 0 (get [] T i) j ≤ m := by
  rcases get_mem [] T i with h' | h'
  · exact get_bd (bd_ok (al_ok h _ h')) j
  · rw [h', get_eq]; simp
theorem bd3_ok {m : ℕ} {T : P512K.T3} (h : bd3 m T = true) (i j k : ℕ) : g3 T i j k ≤ m := by
  unfold g3
  rcases get_mem [] T i with h' | h'
  · exact bd2_ok (al_ok h _ h') j k
  · rw [h', show get ([] : List ℕ) [] j = [] from rfl, get_eq]; simp
def rw3 (T : P512K.T3) (a b : ℕ) : List ℕ := get [] (get [] T (min a 8)) (a + b - min a 8)
theorem rd3_eq (T : P512K.T3) (a b h : ℕ) : rd3 T a b h = get 0 (rw3 T a b) h := by unfold rd3 g3 rw3; rw [mn_eq]; rfl
theorem tabQ_rd (T : P512K.T3) (e a b h : ℕ) : tabQ T e a b h = (rd3 T a b h : ℚ) / 2 ^ e := by rw [rd3_eq]; rfl
theorem tq_nn (T : P512K.T3) (e a b h : ℕ) : 0 ≤ tabQ T e a b h := by rw [tabQ_rd]; positivity
theorem t3b_rd {q : ℕ} (f : ℕ → ℕ → ℕ → ℕ) {a b h : ℕ} (hq : a + b + h ≤ q) : rd3 (t3b q f) a b h = f (min a 8) (a + b - min a 8) h := by
  have e : min a 8 < Nat.succ (mn q 8) := by rw [mn_eq]; omega
  rw [rd3_eq, rw3, t3b, get_tab _ _ e]
  nrm
  rw [get_tab _ _ (by omega), get_tab _ _ (by omega)]
theorem pv_nest (B k n : ℕ) (k0 : 0 < k) (f : ℕ → ℕ → ℕ) : pv (B ^ k) n (fun j => pv B k (f j)) = pv B (k * n) fun i => f (i / k) (i % k) := by
  induction n with
  | zero => simp [pv]
  | succ n ih =>
    have a : pv (B ^ k) (n + 1) (fun j => pv B k (f j)) = pv (B ^ k) n (fun j => pv B k (f j)) + pv B k (f n) * (B ^ k) ^ n := sum_range_succ _ _
    rw [a, ih, Nat.mul_succ, pv_split, ← pow_mul, mul_comm (pv B k (f n))]
    congr 2
    exact pv_congr fun i hi => by rw [Nat.mul_add_div k0, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]; rfl
theorem pk0_ok {w B q m x e : ℕ} {T : P512K.T3} (hw : B = 2 ^ w) (hm : bd3 m T = true) (hB : m < B) (hq : q ≤ 28) (hx : x ≤ q) : ∃ v, SP B (29 * (q - x + 1)) m (pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x) v ∧
    ∀ j k, j + k ≤ q - x → tabQ T e x j k * 2 ^ e ≤ v (29 * j + k) := by
  have row : ∀ j, get 0 (get [] (mp (fun R => mp (fun r => pkn B 29 r) R) T) (min x 8)) (x + j - min x 8) = pv B 29 fun i => get 0 (rw3 T x j) i := fun j => by
    have z : pkn B 29 [] = 0 := rfl
    have g : ∀ {α β : Type} (f : α → β) (d : α) (l : List α) (i : ℕ), get (f d) (mp f l) i = f (get d l i) := fun f d l i => by
      rw [get_eq, get_eq, mp_eq, List.getD_map]
    rw [show ([] : List ℕ) = mp (fun r => pkn B 29 r) [] from rfl, g (fun R => mp (fun r => pkn B 29 r) R), ← z, g (fun r => pkn B 29 r), pkn_eq]; rfl
  have lt : ∀ j i, get 0 (rw3 T x j) i ≤ m := fun j i => bd3_ok hm _ _ _
  refine ⟨fun i => if i < 29 * (q - x + 1) then get 0 (rw3 T x (i / 29)) (i % 29) else 0, ⟨?_, fun i => ⟨?_, fun hi => if_neg (by omega)⟩⟩, fun j k h => ?_⟩
  · have e : pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x = pv (B ^ 29) (q - x + 1) fun j => pv B 29 fun i => get 0 (rw3 T x j) i := by
      have p : 2 ^. (29 *. w) = B ^ 29 := by rw [hw, ← pow_mul, mul_comm w]; rfl
      unfold pk0; rw [p]
      rw [pk_eq, tab, mp_eq, List.length_map, List.length_range]
      refine pv_congr fun j hj => ?_
      rw [← row, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, mn_eq]; rfl
    rw [e, pv_nest _ _ _ (by norm_num)]
    exact pv_congr fun i hi => (if_pos hi).symm
  · dsimp only; split_ifs
    · exact lt _ _
    · exact Nat.zero_le _
  · dsimp only
    rw [if_pos (by omega), Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt (show k < 29 by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt (show k < 29 by omega), tabQ_rd, rd3_eq, div_mul_cancel₀ _ (by positivity)]; rfl
theorem tri0 (n : ℕ) (β γ : ℚ) (F : ℕ → ℕ → ℚ) : tri n 0 β γ F = bin n β γ (F 0) := by
  unfold tri
  rw [sum_eq_single_of_mem 0 (by simp) fun j _ hj => by rw [zero_pow hj]; ring]
  simp
end P512K
