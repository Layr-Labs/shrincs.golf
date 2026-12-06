import ShrincsGolfCandidate.F5_2871.Digits

/-!
# a2: mixed-radix packing of the four hypertree counters (exact caps `htCtrCap`)

The counters `c l < htCtrCap l` are packed as one number
`ctrPack c = c 0 + cap 0 * (c 1 + cap 1 * (c 2 + cap 2 * c 3)) < CTR_PROD`, and unpacked by `ctrUnpack`.
The generic lemmas (`mix_*`) hold for any positive radices; the instances use `htCtrCap`.
-/

namespace ShrincsGolfCandidate.F5_2871.CtrMix

open ShrincsGolfCandidate.F5_2871.Digits

/-! ### Generic two-digit mixed radix -/

theorem mix_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a + A * b < A * B := by
  have h1 : a + A * b < A * (b + 1) := by rw [Nat.mul_succ]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ hb)

theorem mix_mod {a b A : Nat} (ha : a < A) : (a + A * b) % A = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem mix_div {a b A : Nat} (ha : a < A) : (a + A * b) / A = b := by
  rw [Nat.add_mul_div_left _ _ (lt_of_le_of_lt (Nat.zero_le _) ha), Nat.div_eq_of_lt ha, Nat.zero_add]

/-! ### Counter packing -/

/-- Product of the four counter caps (the counter field's radix in the wire tail). -/
abbrev CTR_PROD : Nat :=
  htCtrCap ⟨0, by decide⟩ * (htCtrCap ⟨1, by decide⟩ * (htCtrCap ⟨2, by decide⟩ * htCtrCap ⟨3, by decide⟩))

def ctrPack (c : Fin 4 → Nat) : Nat :=
  c ⟨0, by decide⟩ + htCtrCap ⟨0, by decide⟩ *
    (c ⟨1, by decide⟩ + htCtrCap ⟨1, by decide⟩ *
      (c ⟨2, by decide⟩ + htCtrCap ⟨2, by decide⟩ * c ⟨3, by decide⟩))

def ctrUnpack (n : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => n % htCtrCap ⟨0, by decide⟩
  | ⟨1, _⟩ => n / htCtrCap ⟨0, by decide⟩ % htCtrCap ⟨1, by decide⟩
  | ⟨2, _⟩ => n / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ % htCtrCap ⟨2, by decide⟩
  | ⟨3, _⟩ => n / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ / htCtrCap ⟨2, by decide⟩ %
      htCtrCap ⟨3, by decide⟩

theorem ctrUnpack_lt (n : Nat) (l : Fin 4) : ctrUnpack n l < htCtrCap l :=
  match l with
  | ⟨0, _⟩ => Nat.mod_lt _ (htCtrCap_pos _)
  | ⟨1, _⟩ => Nat.mod_lt _ (htCtrCap_pos _)
  | ⟨2, _⟩ => Nat.mod_lt _ (htCtrCap_pos _)
  | ⟨3, _⟩ => Nat.mod_lt _ (htCtrCap_pos _)

theorem ctrPack_lt (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) : ctrPack c < CTR_PROD := by
  unfold ctrPack CTR_PROD
  exact mix_lt (hc _) (mix_lt (hc _) (mix_lt (hc _) (hc _)))

theorem ctrUnpack_ctrPack (c : Fin 4 → Nat) (hc : ∀ l, c l < htCtrCap l) :
    ctrUnpack (ctrPack c) = c := by
  funext l
  have h0 := hc ⟨0, by decide⟩
  have h1 := hc ⟨1, by decide⟩
  have h2 := hc ⟨2, by decide⟩
  have h3 := hc ⟨3, by decide⟩
  match l with
  | ⟨0, _⟩ => exact mix_mod h0
  | ⟨1, _⟩ =>
    show ctrPack c / htCtrCap ⟨0, by decide⟩ % htCtrCap ⟨1, by decide⟩ = c ⟨1, by decide⟩
    unfold ctrPack; rw [mix_div h0, mix_mod h1]
  | ⟨2, _⟩ =>
    show ctrPack c / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ % htCtrCap ⟨2, by decide⟩ =
      c ⟨2, by decide⟩
    unfold ctrPack; rw [mix_div h0, mix_div h1, mix_mod h2]
  | ⟨3, _⟩ =>
    show ctrPack c / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ / htCtrCap ⟨2, by decide⟩ %
      htCtrCap ⟨3, by decide⟩ = c ⟨3, by decide⟩
    unfold ctrPack; rw [mix_div h0, mix_div h1, mix_div h2, Nat.mod_eq_of_lt h3]

theorem ctrPack_ctrUnpack (n : Nat) (hn : n < CTR_PROD) : ctrPack (ctrUnpack n) = n := by
  have p0 := htCtrCap_pos ⟨0, by decide⟩
  have p1 := htCtrCap_pos ⟨1, by decide⟩
  have p2 := htCtrCap_pos ⟨2, by decide⟩
  have h3 : n / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ / htCtrCap ⟨2, by decide⟩ <
      htCtrCap ⟨3, by decide⟩ := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact hn
  unfold ctrPack
  change n % _ + _ * (n / _ % _ + _ * (n / _ / _ % _ + _ * (n / _ / _ / _ % _))) = n
  rw [Nat.mod_eq_of_lt h3, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]

/-! ### Chain form (what the machine's `divmod_u32` loop computes) -/

/-- `htCtrCap` on naturals (`1` past the last layer). -/
def capN (k : Nat) : Nat := if h : k < 4 then htCtrCap ⟨k, h⟩ else 1

/-- Product of the first `k` caps: the running divisor after `k` steps of the chain. -/
def capProd : Nat → Nat
  | 0 => 1
  | k + 1 => capProd k * capN k

theorem capN_fin (l : Fin 4) : capN l.val = htCtrCap l := by
  unfold capN; rw [dif_pos l.isLt]

theorem capN_pos (k : Nat) : 0 < capN k := by
  unfold capN; split
  · exact htCtrCap_pos _
  · exact Nat.one_pos

/-- One chain step: dividing the running quotient by the next cap. -/
theorem div_capProd_succ (n k : Nat) : n / capProd k / capN k = n / capProd (k + 1) := by
  rw [Nat.div_div_eq_div_mul]; rfl

theorem capProd_four : capProd 4 = CTR_PROD := by
  show 1 * capN 0 * capN 1 * capN 2 * capN 3 = CTR_PROD
  rw [capN_fin ⟨0, by decide⟩, capN_fin ⟨1, by decide⟩, capN_fin ⟨2, by decide⟩, capN_fin ⟨3, by decide⟩]
  unfold CTR_PROD; ring

/-- Digit `l` of the chain is `ctrUnpack n l`. -/
theorem chainDigit_eq (n : Nat) (l : Fin 4) : n / capProd l.val % capN l.val = ctrUnpack n l := by
  rw [capN_fin]
  match l with
  | ⟨0, _⟩ => show n / 1 % _ = _; rw [Nat.div_one]; rfl
  | ⟨1, _⟩ =>
    show n / (1 * capN 0) % _ = _
    rw [Nat.one_mul, capN_fin ⟨0, by decide⟩]; rfl
  | ⟨2, _⟩ =>
    show n / (1 * capN 0 * capN 1) % _ = _
    rw [Nat.one_mul, capN_fin ⟨0, by decide⟩, capN_fin ⟨1, by decide⟩, ← Nat.div_div_eq_div_mul]; rfl
  | ⟨3, _⟩ =>
    show n / (1 * capN 0 * capN 1 * capN 2) % _ = _
    rw [Nat.one_mul, capN_fin ⟨0, by decide⟩, capN_fin ⟨1, by decide⟩, capN_fin ⟨2, by decide⟩,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; rfl

/-- The chain digits of `n` equal those of `n % CTR_PROD` (the wire decodes `ctrUnpack (top % CTR_PROD)`). -/
theorem ctrUnpack_mod (n : Nat) : ctrUnpack (n % CTR_PROD) = ctrUnpack n := by
  funext l
  have hA : CTR_PROD = htCtrCap ⟨0, by decide⟩ *
      (htCtrCap ⟨1, by decide⟩ * (htCtrCap ⟨2, by decide⟩ * htCtrCap ⟨3, by decide⟩)) := rfl
  match l with
  | ⟨0, _⟩ =>
    show n % CTR_PROD % htCtrCap ⟨0, by decide⟩ = n % htCtrCap ⟨0, by decide⟩
    rw [hA, Nat.mod_mul_right_mod]
  | ⟨1, _⟩ =>
    show n % CTR_PROD / htCtrCap ⟨0, by decide⟩ % htCtrCap ⟨1, by decide⟩ =
      n / htCtrCap ⟨0, by decide⟩ % htCtrCap ⟨1, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  | ⟨2, _⟩ =>
    show n % CTR_PROD / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ % htCtrCap ⟨2, by decide⟩ =
      n / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ % htCtrCap ⟨2, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  | ⟨3, _⟩ =>
    show n % CTR_PROD / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ / htCtrCap ⟨2, by decide⟩ %
        htCtrCap ⟨3, by decide⟩ =
      n / htCtrCap ⟨0, by decide⟩ / htCtrCap ⟨1, by decide⟩ / htCtrCap ⟨2, by decide⟩ % htCtrCap ⟨3, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-! ### n2852: rank / rational-split digits `d_l < M_l` above the counters

`M_l = ⌈2^27 / T_l⌉` (n2850 Radix-19 nodes, rank form on all four layers: 27-bit field `hi59 >>> 32`,
`T = 46,611 / 46,611 / 40,393 / 33,093`):
the four cleared `auth[l][0]` carry fields
`X_l = T_l · d_l` ride in the tail as one mixed-radix number `rankPack d < RANK_PROD`, packed like the counters. -/

abbrev RANK_M0 : Nat := 2880
abbrev RANK_M1 : Nat := 2880
abbrev RANK_M2 : Nat := 3323
abbrev RANK_M3 : Nat := 4056

/-- The four rank radices `M_l`. -/
def rankM : Fin 4 → Nat
  | ⟨0, _⟩ => RANK_M0
  | ⟨1, _⟩ => RANK_M1
  | ⟨2, _⟩ => RANK_M2
  | ⟨3, _⟩ => RANK_M3

theorem rankM_pos (l : Fin 4) : 0 < rankM l := by fin_cases l <;> decide

/-- Product of the four rank radices. -/
abbrev RANK_PROD : Nat :=
  rankM ⟨0, by decide⟩ * (rankM ⟨1, by decide⟩ * (rankM ⟨2, by decide⟩ * rankM ⟨3, by decide⟩))

def rankPack (d : Fin 4 → Nat) : Nat :=
  d ⟨0, by decide⟩ + rankM ⟨0, by decide⟩ *
    (d ⟨1, by decide⟩ + rankM ⟨1, by decide⟩ *
      (d ⟨2, by decide⟩ + rankM ⟨2, by decide⟩ * d ⟨3, by decide⟩))

def rankUnpack (n : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => n % rankM ⟨0, by decide⟩
  | ⟨1, _⟩ => n / rankM ⟨0, by decide⟩ % rankM ⟨1, by decide⟩
  | ⟨2, _⟩ => n / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ % rankM ⟨2, by decide⟩
  | ⟨3, _⟩ => n / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ / rankM ⟨2, by decide⟩ %
      rankM ⟨3, by decide⟩

theorem rankUnpack_lt (n : Nat) (l : Fin 4) : rankUnpack n l < rankM l :=
  match l with
  | ⟨0, _⟩ => Nat.mod_lt _ (rankM_pos _)
  | ⟨1, _⟩ => Nat.mod_lt _ (rankM_pos _)
  | ⟨2, _⟩ => Nat.mod_lt _ (rankM_pos _)
  | ⟨3, _⟩ => Nat.mod_lt _ (rankM_pos _)

theorem rankPack_lt (d : Fin 4 → Nat) (hd : ∀ l, d l < rankM l) : rankPack d < RANK_PROD := by
  unfold rankPack RANK_PROD
  exact mix_lt (hd _) (mix_lt (hd _) (mix_lt (hd _) (hd _)))

theorem rankUnpack_rankPack (d : Fin 4 → Nat) (hd : ∀ l, d l < rankM l) :
    rankUnpack (rankPack d) = d := by
  funext l
  have h0 := hd ⟨0, by decide⟩
  have h1 := hd ⟨1, by decide⟩
  have h2 := hd ⟨2, by decide⟩
  have h3 := hd ⟨3, by decide⟩
  match l with
  | ⟨0, _⟩ => exact mix_mod h0
  | ⟨1, _⟩ =>
    show rankPack d / rankM ⟨0, by decide⟩ % rankM ⟨1, by decide⟩ = d ⟨1, by decide⟩
    unfold rankPack; rw [mix_div h0, mix_mod h1]
  | ⟨2, _⟩ =>
    show rankPack d / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ % rankM ⟨2, by decide⟩ =
      d ⟨2, by decide⟩
    unfold rankPack; rw [mix_div h0, mix_div h1, mix_mod h2]
  | ⟨3, _⟩ =>
    show rankPack d / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ / rankM ⟨2, by decide⟩ %
      rankM ⟨3, by decide⟩ = d ⟨3, by decide⟩
    unfold rankPack; rw [mix_div h0, mix_div h1, mix_div h2, Nat.mod_eq_of_lt h3]

theorem rankPack_rankUnpack (n : Nat) (hn : n < RANK_PROD) : rankPack (rankUnpack n) = n := by
  have h3 : n / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ / rankM ⟨2, by decide⟩ <
      rankM ⟨3, by decide⟩ := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact hn
  unfold rankPack
  change n % _ + _ * (n / _ % _ + _ * (n / _ / _ % _ + _ * (n / _ / _ / _ % _))) = n
  rw [Nat.mod_eq_of_lt h3, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]

/-- The rank digits of `n` equal those of `n % RANK_PROD`. -/
theorem rankUnpack_mod (n : Nat) : rankUnpack (n % RANK_PROD) = rankUnpack n := by
  funext l
  have hA : RANK_PROD = rankM ⟨0, by decide⟩ *
      (rankM ⟨1, by decide⟩ * (rankM ⟨2, by decide⟩ * rankM ⟨3, by decide⟩)) := rfl
  match l with
  | ⟨0, _⟩ =>
    show n % RANK_PROD % rankM ⟨0, by decide⟩ = n % rankM ⟨0, by decide⟩
    rw [hA, Nat.mod_mul_right_mod]
  | ⟨1, _⟩ =>
    show n % RANK_PROD / rankM ⟨0, by decide⟩ % rankM ⟨1, by decide⟩ =
      n / rankM ⟨0, by decide⟩ % rankM ⟨1, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  | ⟨2, _⟩ =>
    show n % RANK_PROD / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ % rankM ⟨2, by decide⟩ =
      n / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ % rankM ⟨2, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  | ⟨3, _⟩ =>
    show n % RANK_PROD / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ / rankM ⟨2, by decide⟩ %
        rankM ⟨3, by decide⟩ =
      n / rankM ⟨0, by decide⟩ / rankM ⟨1, by decide⟩ / rankM ⟨2, by decide⟩ % rankM ⟨3, by decide⟩
    rw [hA, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod]

/-- The tail's top part above the counters as the machine's `muladd` chain builds it:
`d0 + M0·(d1 + M1·(d2 + M2·(d3 + M3·S)))` (`S` = the salt). -/
def digitPack (d : Fin 4 → Nat) (S : Nat) : Nat :=
  d ⟨0, by decide⟩ + rankM ⟨0, by decide⟩ * (d ⟨1, by decide⟩ + rankM ⟨1, by decide⟩ *
    (d ⟨2, by decide⟩ + rankM ⟨2, by decide⟩ * (d ⟨3, by decide⟩ + rankM ⟨3, by decide⟩ * S)))

theorem digitPack_eq (d : Fin 4 → Nat) (S : Nat) : digitPack d S = rankPack d + RANK_PROD * S := by
  unfold digitPack rankPack RANK_PROD; ring

/-! ### Rank chain form (the machine's `divmod_u32` loop over `M_l`) -/

/-- `rankM` on naturals (`1` past the last layer). -/
def rankN (k : Nat) : Nat := if h : k < 4 then rankM ⟨k, h⟩ else 1

/-- Product of the first `k` rank radices. -/
def rankProd : Nat → Nat
  | 0 => 1
  | k + 1 => rankProd k * rankN k

theorem rankN_fin (l : Fin 4) : rankN l.val = rankM l := by
  unfold rankN; rw [dif_pos l.isLt]

theorem rankN_pos (k : Nat) : 0 < rankN k := by
  unfold rankN; split
  · exact rankM_pos _
  · exact Nat.one_pos

theorem div_rankProd_succ (n k : Nat) : n / rankProd k / rankN k = n / rankProd (k + 1) := by
  rw [Nat.div_div_eq_div_mul]; rfl

theorem rankProd_four : rankProd 4 = RANK_PROD := by
  show 1 * rankN 0 * rankN 1 * rankN 2 * rankN 3 = RANK_PROD
  rw [rankN_fin ⟨0, by decide⟩, rankN_fin ⟨1, by decide⟩, rankN_fin ⟨2, by decide⟩, rankN_fin ⟨3, by decide⟩]
  unfold RANK_PROD; ring

/-- Digit `l` of the rank chain is `rankUnpack n l`. -/
theorem rankChainDigit_eq (n : Nat) (l : Fin 4) : n / rankProd l.val % rankN l.val = rankUnpack n l := by
  rw [rankN_fin]
  match l with
  | ⟨0, _⟩ => show n / 1 % _ = _; rw [Nat.div_one]; rfl
  | ⟨1, _⟩ =>
    show n / (1 * rankN 0) % _ = _
    rw [Nat.one_mul, rankN_fin ⟨0, by decide⟩]; rfl
  | ⟨2, _⟩ =>
    show n / (1 * rankN 0 * rankN 1) % _ = _
    rw [Nat.one_mul, rankN_fin ⟨0, by decide⟩, rankN_fin ⟨1, by decide⟩, ← Nat.div_div_eq_div_mul]; rfl
  | ⟨3, _⟩ =>
    show n / (1 * rankN 0 * rankN 1 * rankN 2) % _ = _
    rw [Nat.one_mul, rankN_fin ⟨0, by decide⟩, rankN_fin ⟨1, by decide⟩, rankN_fin ⟨2, by decide⟩,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; rfl

end ShrincsGolfCandidate.F5_2871.CtrMix
