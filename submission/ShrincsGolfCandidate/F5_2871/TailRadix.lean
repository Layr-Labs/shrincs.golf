import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S 2843 tail arithmetic (mixed radix), standalone and pure `Nat`

The 1,144-bit tail is `x + 35^177 * (r01 + D01 * (r23 + D23 * (j + NA * top)))` with
`x < 35^177` (the 177 quints, `pack5Nat 177 q` in `Wire`), `r01 = q0 + M0 * q1 < D01 = M0 * M1`,
`r23 = q2 + M2 * q3 < D23 = M2 * M3`, `j < NA = 15290`, `top < 2^179`.

The constants are plain `def`s; nothing here normalises a 1,143-bit number (the only closed
computation is `limit_lt`, one `decide +kernel`). Correspondence with the S 2843 tree:
`P177 = 35 ^ N_QUINTS`, `D01 = LABEL_D01`, `D23 = LABEL_D23`, `NA = JOINT_NA`, `LIMIT = TAIL_LIMIT`
(same association; prove with `unfold` on both sides and `rfl`), `mid = tailMidNat`.

1. `tail_lt`, `r01_lt`, `r23_lt`, `limit_lt`: an in-range tail is `< LIMIT < 2^1144`.
2. `quint_tail`, `div_div_pow`, `div_174_3`, `qPart_tail`, `midPart_tail`, `r01Dec_tail`, `r23Dec_tail`,
   `jDec_tail`, `topDec_tail`, `q0Dec_r01`, ..: the machine's division steps recover every digit.
3. `lt_limit_iff`: for every `n`, `n < LIMIT ↔ topDec n < 2^179`; `*_lt` range lemmas: decode is total.
4. `tail_decode`, `r01_decode`, `r23_decode`: encode ∘ decode = id; `tail_injective`.
-/

namespace ShrincsGolfCandidate.F5_2871.TailRadix

/-! ### Constants -/

def M0 : Nat := 1275
def M1 : Nat := 1371
def M2 : Nat := 1273
def M3 : Nat := 1553
def D01 : Nat := M0 * M1
def D23 : Nat := M2 * M3
def NA : Nat := 15290
/-- `35 ^ 177`, kept folded. -/
def P177 : Nat := 35 ^ 177
/-- Same association as `Spec.TAIL_LIMIT`. -/
def LIMIT : Nat := P177 * D01 * D23 * NA * 2 ^ 179

theorem P177_eq : P177 = 35 ^ 177 := rfl
theorem D01_eq : D01 = 1275 * 1371 := rfl
theorem D23_eq : D23 = 1273 * 1553 := rfl

theorem M0_pos : 0 < M0 := by unfold M0; decide
theorem M1_pos : 0 < M1 := by unfold M1; decide
theorem M2_pos : 0 < M2 := by unfold M2; decide
theorem M3_pos : 0 < M3 := by unfold M3; decide
theorem D01_pos : 0 < D01 := Nat.mul_pos M0_pos M1_pos
theorem D23_pos : 0 < D23 := Nat.mul_pos M2_pos M3_pos
theorem NA_pos : 0 < NA := by unfold NA; decide
theorem P177_pos : 0 < P177 := by unfold P177; positivity

/-- The single closed computation: `LIMIT < 2^1144`. -/
theorem limit_lt : LIMIT < 2 ^ 1144 := by
  unfold LIMIT P177 D01 D23 M0 M1 M2 M3 NA
  decide +kernel

/-! ### Generic mixed-radix steps -/

theorem mr_mod (a b m : Nat) (ha : a < m) : (a + m * b) % m = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem mr_div (a b m : Nat) (ha : a < m) : (a + m * b) / m = b := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le a) ha
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem mr_lt (a b m B : Nat) (ha : a < m) (hb : b < B) : a + m * b < m * B := by
  have h1 : m * b + m ≤ m * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hb
  omega

/-! ### Encode -/

def r01Of (q0 q1 : Nat) : Nat := q0 + M0 * q1
def r23Of (q2 q3 : Nat) : Nat := q2 + M2 * q3
/-- The tail's middle number (`Wire.tailMidNat`). -/
def mid (r01 r23 j top : Nat) : Nat := r01 + D01 * (r23 + D23 * (j + NA * top))
/-- The whole tail number. -/
def tail (x r01 r23 j top : Nat) : Nat := x + P177 * mid r01 r23 j top

/-- Horner order of `mid` (the machine's multiply-add encode). -/
theorem mid_horner (r01 r23 j top : Nat) :
    mid r01 r23 j top = ((top * NA + j) * D23 + r23) * D01 + r01 := by
  unfold mid; ring

theorem tail_horner (x r01 r23 j top : Nat) :
    tail x r01 r23 j top = (((top * NA + j) * D23 + r23) * D01 + r01) * P177 + x := by
  unfold tail; rw [mid_horner]; ring

/-! ### Decode (the division steps, in the machine's order) -/

def qPart (n : Nat) : Nat := n % P177
def midPart (n : Nat) : Nat := n / P177
def r01Dec (n : Nat) : Nat := midPart n % D01
def r23Dec (n : Nat) : Nat := midPart n / D01 % D23
def jDec (n : Nat) : Nat := midPart n / D01 / D23 % NA
def topDec (n : Nat) : Nat := midPart n / D01 / D23 / NA
def q0Dec (r01 : Nat) : Nat := r01 % M0
def q1Dec (r01 : Nat) : Nat := r01 / M0
def q2Dec (r23 : Nat) : Nat := r23 % M2
def q3Dec (r23 : Nat) : Nat := r23 / M2

/-! ### (1) In-range tails are below `LIMIT < 2^1144` -/

theorem r01_lt {q0 q1 : Nat} (h0 : q0 < M0) (h1 : q1 < M1) : r01Of q0 q1 < D01 :=
  mr_lt q0 q1 M0 M1 h0 h1

theorem r23_lt {q2 q3 : Nat} (h2 : q2 < M2) (h3 : q3 < M3) : r23Of q2 q3 < D23 :=
  mr_lt q2 q3 M2 M3 h2 h3

theorem mid_lt {r01 r23 j top : Nat} (h01 : r01 < D01) (h23 : r23 < D23) (hj : j < NA)
    (htop : top < 2 ^ 179) : mid r01 r23 j top < D01 * (D23 * (NA * 2 ^ 179)) :=
  mr_lt _ _ _ _ h01 (mr_lt _ _ _ _ h23 (mr_lt _ _ _ _ hj htop))

theorem limit_assoc : LIMIT = P177 * (D01 * (D23 * (NA * 2 ^ 179))) := by
  unfold LIMIT; simp only [Nat.mul_assoc]

theorem tail_lt {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23)
    (hj : j < NA) (htop : top < 2 ^ 179) : tail x r01 r23 j top < LIMIT := by
  rw [limit_assoc]
  exact mr_lt _ _ _ _ hx (mid_lt h01 h23 hj htop)

theorem tail_lt_pow {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23)
    (hj : j < NA) (htop : top < 2 ^ 179) : tail x r01 r23 j top < 2 ^ 1144 :=
  lt_trans (tail_lt hx h01 h23 hj htop) limit_lt

/-! ### (2) The division steps recover every digit -/

/-- Successive base-`35^a` passes compose. -/
theorem div_div_pow (n a b : Nat) : n / 35 ^ a / 35 ^ b = n / 35 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- 29 passes by `35^6` and one by `35^3` give the quotient by `35^177`. -/
theorem div_174_3 (n : Nat) : n / 35 ^ (6 * 29) / 35 ^ 3 = n / P177 := by
  rw [div_div_pow]; rfl

/-- Quint `k < 177` of the tail is quint `k` of `x`. -/
theorem quint_tail (x m k : Nat) (hk : k < 177) :
    (x + P177 * m) / 35 ^ k % 35 = x / 35 ^ k % 35 := by
  obtain ⟨d, hd⟩ : ∃ d, 177 = k + 1 + d := ⟨177 - k - 1, by omega⟩
  have hP : P177 * m = 35 ^ k * (35 * (35 ^ d * m)) := by
    rw [P177_eq, hd, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ring
  rw [hP, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem qPart_tail {x r01 r23 j top : Nat} (hx : x < P177) : qPart (tail x r01 r23 j top) = x :=
  mr_mod _ _ _ hx

theorem midPart_tail {x r01 r23 j top : Nat} (hx : x < P177) :
    midPart (tail x r01 r23 j top) = mid r01 r23 j top :=
  mr_div _ _ _ hx

theorem r01Dec_tail {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) :
    r01Dec (tail x r01 r23 j top) = r01 := by
  unfold r01Dec; rw [midPart_tail hx]; exact mr_mod _ _ _ h01

theorem r23Dec_tail {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23) :
    r23Dec (tail x r01 r23 j top) = r23 := by
  unfold r23Dec; rw [midPart_tail hx]; unfold mid
  rw [mr_div _ _ _ h01]; exact mr_mod _ _ _ h23

theorem jDec_tail {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23)
    (hj : j < NA) : jDec (tail x r01 r23 j top) = j := by
  unfold jDec; rw [midPart_tail hx]; unfold mid
  rw [mr_div _ _ _ h01, mr_div _ _ _ h23]; exact mr_mod _ _ _ hj

theorem topDec_tail {x r01 r23 j top : Nat} (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23)
    (hj : j < NA) : topDec (tail x r01 r23 j top) = top := by
  unfold topDec; rw [midPart_tail hx]; unfold mid
  rw [mr_div _ _ _ h01, mr_div _ _ _ h23]; exact mr_div _ _ _ hj

theorem q0Dec_r01 {q0 q1 : Nat} (h0 : q0 < M0) : q0Dec (r01Of q0 q1) = q0 := mr_mod _ _ _ h0
theorem q1Dec_r01 {q0 q1 : Nat} (h0 : q0 < M0) : q1Dec (r01Of q0 q1) = q1 := mr_div _ _ _ h0
theorem q2Dec_r23 {q2 q3 : Nat} (h2 : q2 < M2) : q2Dec (r23Of q2 q3) = q2 := mr_mod _ _ _ h2
theorem q3Dec_r23 {q2 q3 : Nat} (h2 : q2 < M2) : q3Dec (r23Of q2 q3) = q3 := mr_div _ _ _ h2

/-! ### (3) Validity test and totality of decode -/

theorem topDec_eq (n : Nat) : topDec n = n / (P177 * D01 * D23 * NA) := by
  unfold topDec midPart
  simp only [Nat.div_div_eq_div_mul]

/-- For every `n`: `n < LIMIT` iff the quotient left after the five division steps is `< 2^179`. -/
theorem lt_limit_iff (n : Nat) : n < LIMIT ↔ topDec n < 2 ^ 179 := by
  have hK : 0 < P177 * D01 * D23 * NA :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos P177_pos D01_pos) D23_pos) NA_pos
  rw [topDec_eq, Nat.div_lt_iff_lt_mul hK, Nat.mul_comm (2 ^ 179)]
  unfold LIMIT
  exact Iff.rfl

theorem qPart_lt (n : Nat) : qPart n < P177 := Nat.mod_lt _ P177_pos
theorem quint_lt (n k : Nat) : n / 35 ^ k % 35 < 35 := Nat.mod_lt _ (by decide)
theorem r01Dec_lt (n : Nat) : r01Dec n < D01 := Nat.mod_lt _ D01_pos
theorem r23Dec_lt (n : Nat) : r23Dec n < D23 := Nat.mod_lt _ D23_pos
theorem jDec_lt (n : Nat) : jDec n < NA := Nat.mod_lt _ NA_pos
theorem q0Dec_lt (r : Nat) : q0Dec r < M0 := Nat.mod_lt _ M0_pos
theorem q2Dec_lt (r : Nat) : q2Dec r < M2 := Nat.mod_lt _ M2_pos

theorem q1Dec_lt {r : Nat} (hr : r < D01) : q1Dec r < M1 := by
  unfold q1Dec
  rw [Nat.div_lt_iff_lt_mul M0_pos, Nat.mul_comm]; exact hr

theorem q3Dec_lt {r : Nat} (hr : r < D23) : q3Dec r < M3 := by
  unfold q3Dec
  rw [Nat.div_lt_iff_lt_mul M2_pos, Nat.mul_comm]; exact hr

theorem topDec_lt {n : Nat} (hn : n < LIMIT) : topDec n < 2 ^ 179 := (lt_limit_iff n).mp hn

/-! ### (4) encode ∘ decode = id, injectivity -/

/-- Holds for every `n` (no range hypothesis). -/
theorem tail_decode (n : Nat) :
    tail (qPart n) (r01Dec n) (r23Dec n) (jDec n) (topDec n) = n := by
  unfold tail mid qPart r01Dec r23Dec jDec topDec
  rw [Nat.mod_add_div (midPart n / D01 / D23) NA, Nat.mod_add_div (midPart n / D01) D23,
    Nat.mod_add_div (midPart n) D01]
  unfold midPart
  exact Nat.mod_add_div n P177

theorem r01_decode (r : Nat) : r01Of (q0Dec r) (q1Dec r) = r := Nat.mod_add_div r M0
theorem r23_decode (r : Nat) : r23Of (q2Dec r) (q3Dec r) = r := Nat.mod_add_div r M2

theorem tail_injective {x r01 r23 j top x' r01' r23' j' top' : Nat}
    (hx : x < P177) (h01 : r01 < D01) (h23 : r23 < D23) (hj : j < NA)
    (hx' : x' < P177) (h01' : r01' < D01) (h23' : r23' < D23) (hj' : j' < NA)
    (he : tail x r01 r23 j top = tail x' r01' r23' j' top') :
    x = x' ∧ r01 = r01' ∧ r23 = r23' ∧ j = j' ∧ top = top' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← qPart_tail (r01 := r01) (r23 := r23) (j := j) (top := top) hx, he, qPart_tail hx']
  · rw [← r01Dec_tail (r23 := r23) (j := j) (top := top) hx h01, he, r01Dec_tail hx' h01']
  · rw [← r23Dec_tail (j := j) (top := top) hx h01 h23, he, r23Dec_tail hx' h01' h23']
  · rw [← jDec_tail (top := top) hx h01 h23 hj, he, jDec_tail hx' h01' h23' hj']
  · rw [← topDec_tail (top := top) hx h01 h23 hj, he, topDec_tail hx' h01' h23' hj']

/-! ### Plain forms (literal constants; for the unpack proofs) -/

theorem LIMIT_eq : LIMIT = 35 ^ 177 * (1275 * 1371) * (1273 * 1553) * 15290 * 2 ^ 179 := rfl

/-- `n < LIMIT` iff the quotient after dividing by `35^177`, `D01`, `D23`, `NA` is `< 2^179` (any `n`). -/
theorem tail_valid_iff (n : Nat) :
    n < LIMIT ↔ n / 35 ^ 177 / (1275 * 1371) / (1273 * 1553) / 15290 < 2 ^ 179 :=
  lt_limit_iff n

theorem qPart_plain (n : Nat) : qPart n = n % 35 ^ 177 := rfl
theorem r01Dec_plain (n : Nat) : r01Dec n = n / 35 ^ 177 % (1275 * 1371) := rfl
theorem r23Dec_plain (n : Nat) : r23Dec n = n / 35 ^ 177 / (1275 * 1371) % (1273 * 1553) := rfl
theorem jDec_plain (n : Nat) : jDec n = n / 35 ^ 177 / (1275 * 1371) / (1273 * 1553) % 15290 := rfl
theorem topDec_plain (n : Nat) : topDec n = n / 35 ^ 177 / (1275 * 1371) / (1273 * 1553) / 15290 := rfl
theorem q0Dec_plain (r : Nat) : q0Dec r = r % 1275 := rfl
theorem q1Dec_plain (r : Nat) : q1Dec r = r / 1275 := rfl
theorem q2Dec_plain (r : Nat) : q2Dec r = r % 1273 := rfl
theorem q3Dec_plain (r : Nat) : q3Dec r = r / 1273 := rfl

/-- Quint `i` of the tail (`i < 177`) is the plain digit `n / 35^i % 35` of `qPart n`. -/
theorem quint_qPart (n i : Nat) (hi : i < 177) : qPart n / 35 ^ i % 35 = n / 35 ^ i % 35 := by
  have h := quint_tail (qPart n) (midPart n) i hi
  have hd : qPart n + P177 * midPart n = n := Nat.mod_add_div n P177
  rw [hd] at h
  exact h.symm

end ShrincsGolfCandidate.F5_2871.TailRadix
