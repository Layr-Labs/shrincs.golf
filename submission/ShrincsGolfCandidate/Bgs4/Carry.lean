import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# First-word digest carry for the `H_wots` decoder (`Carry.lean`)

The first digest word `w0 = ans[0..63]` of layer `l` is read as `w0 = r + C · q0` with `C = w^(L0 - 1)`:
`r < C` holds the first `L0 - 1` base-`w` digits and `q0` is a payload. Digit `L0 - 1` is not read from the
digest; it is derived as `V - Σ` of the other `L - 1` digits. The second word is read exactly as before
(`w1' < 489 · W1`, digits `w1' mod W1`).

`decodeHWotsT l t ans` accepts for the target payload `t` iff `q0 = t`, the second word is in its window,
the derived digit lies in `[0, w)` and at most one digit equals `w - 2`.

* `decodeHWotsT_some_iff`: `decodeHWotsT l t ans = some v` iff `v` is an accepted codeword,
  `w0 = wotsEnc0 l v % C + C · t` and the second word encodes `v` as before.
* `card_decodeHWotsT_some`: for every `t < 2^8` exactly `489 · N_HTX l · 2^120` answers are accepted,
  the same number as `decodeHWots l` (`card_decodeHWots_some`).

The payload is `CARRY_BITS = 8` bits wide: `C · 2^8 ≤ 2^64` on every layer (`carry_cap`).
-/

namespace ShrincsGolfCandidate.Bgs4.Codebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Security.WaveD
open scoped BigOperators

/-- Payload width of the first-word carry. -/
def CARRY_BITS : Nat := 8

/-- `C = w^(L0 - 1)`: the box of the `L0 - 1` explicit first-word digits. -/
def htC0 (l : Nat) : Nat := htW l ^ (htL0 l - 1)

theorem htC0_pos (l : Nat) : 0 < htC0 l := pow_pos (htW_pos l) _

theorem one_le_htL0 (l : Nat) : 1 ≤ htL0 l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL0, htL]

theorem htW0_eq_C0_mul (l : Nat) : htW0 l = htC0 l * htW l := by
  unfold htW0 htC0
  have h := one_le_htL0 l
  conv_lhs => rw [show htL0 l = (htL0 l - 1) + 1 by omega]
  rw [pow_succ]

/-- The payload fits: `C · 2^8 ≤ 2^64` on every layer. -/
theorem carry_cap (l : Nat) : htC0 l * 2 ^ CARRY_BITS ≤ 2 ^ 64 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htC0, htW, htL0, htL, CARRY_BITS]; decide

/-- Adding `C · d` to a first word `r < C` only sets digit `L0 - 1` to `d`. -/
theorem unrankWots_add_carry (l r d x1 : Nat) (hr : r < htC0 l) (hd : d < htW l) (i : Fin 24) :
    (unrankWots l (r + htC0 l * d) x1 i).val =
      (unrankWots l r x1 i).val + if i.val = htL0 l - 1 then d else 0 := by
  have hL0 := one_le_htL0 l
  have hw := htW_pos l
  show wotsDigitOf l (r + htC0 l * d) x1 i.val = wotsDigitOf l r x1 i.val + _
  unfold wotsDigitOf
  by_cases h0 : i.val < htL0 l
  · rw [if_pos h0, if_pos h0]
    by_cases he : i.val = htL0 l - 1
    · rw [if_pos he, he]
      show (r + htC0 l * d) / htC0 l % htW l = r / htC0 l % htW l + d
      rw [Nat.add_mul_div_left _ _ (htC0_pos l), Nat.div_eq_of_lt hr, Nat.zero_add, Nat.zero_mod,
        Nat.zero_add, Nat.mod_eq_of_lt hd]
    · rw [if_neg he, Nat.add_zero]
      have hlt : i.val + 1 ≤ htL0 l - 1 := by omega
      have hC : htC0 l = htW l ^ i.val * (htW l * htW l ^ (htL0 l - 1 - (i.val + 1))) := by
        unfold htC0
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [hC, Nat.mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hw _), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
  · have hne : ¬ i.val = htL0 l - 1 := by omega
    simp only [if_neg h0, if_neg hne, Nat.add_zero]

theorem wotsSum_add_carry (l r d x1 : Nat) (hr : r < htC0 l) (hd : d < htW l) :
    wotsSum (unrankWots l (r + htC0 l * d) x1) = wotsSum (unrankWots l r x1) + d := by
  have hL0 := one_le_htL0 l
  have hL := htL_le_24 l
  have hLe := htL_eq_l0_add_l1 l
  have hidx : htL0 l - 1 < 24 := by omega
  have key : ∀ i : Fin 24, (unrankWots l (r + htC0 l * d) x1 i).val =
      (unrankWots l r x1 i).val + if i = (⟨htL0 l - 1, hidx⟩ : Fin 24) then d else 0 := by
    intro i
    rw [unrankWots_add_carry l r d x1 hr hd i]
    by_cases h : i.val = htL0 l - 1
    · rw [if_pos h, if_pos (Fin.ext h)]
    · rw [if_neg h, if_neg (fun h' => h (congrArg Fin.val h'))]
  unfold wotsSum
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `H_wots` decoder with the first-word carry, for the target payload `t`. -/
def decodeHWotsT (l t : Nat) (ans : BitVec 256) : Option WotsDigits :=
  let w0 := (hWotsW0 ans).toNat
  let x1 := (hWotsW1 ans).toNat % htW1 l
  let s := wotsSum (unrankWots l (w0 % htC0 l) x1)
  if w0 / htC0 l = t ∧ (hWotsW1 ans).toNat < WOTS_HIT_K * htW1 l ∧ s ≤ htV l ∧ htV l - s < htW l then
    let v := unrankWots l (w0 % htC0 l + htC0 l * (htV l - s)) x1
    if wotsStep1Count l v ≤ 1 then some v else none
  else none

/-- The payload carried by an answer (what the verifier reads). -/
def carryPayload (l : Nat) (ans : BitVec 256) : Nat := (hWotsW0 ans).toNat / htC0 l

theorem wotsEnc0_split (l : Nat) {v : WotsDigits} (hv : wotsValid l v) :
    wotsEnc0 l v % htC0 l < htC0 l ∧ wotsEnc0 l v / htC0 l < htW l ∧
      wotsEnc0 l v = wotsEnc0 l v % htC0 l + htC0 l * (wotsEnc0 l v / htC0 l) := by
  refine ⟨Nat.mod_lt _ (htC0_pos l), ?_, (Nat.mod_add_div _ _).symm⟩
  have h := wotsEnc0_lt hv
  rw [htW0_eq_C0_mul] at h
  exact (Nat.div_lt_iff_lt_mul (htC0_pos l)).mpr (by rw [Nat.mul_comm]; exact h)

theorem decodeHWotsT_some_iff (l t : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWotsT l t ans = some v ↔
      wotsValidX l v ∧ (hWotsW0 ans).toNat = wotsEnc0 l v % htC0 l + htC0 l * t ∧
        (hWotsW1 ans).toNat < WOTS_HIT_K * htW1 l ∧ (hWotsW1 ans).toNat % htW1 l = wotsEnc1 l v := by
  have hC := htC0_pos l
  have hx1 : (hWotsW1 ans).toNat % htW1 l < htW1 l := Nat.mod_lt _ (htW1_pos l)
  have hr : (hWotsW0 ans).toNat % htC0 l < htC0 l := Nat.mod_lt _ hC
  unfold decodeHWotsT
  dsimp only
  constructor
  · intro h
    split_ifs at h with hacc hs
    obtain ⟨ht, hw1, hsle, hdlt⟩ := hacc
    injection h with hv
    have hbox : (hWotsW0 ans).toNat % htC0 l +
        htC0 l * (htV l - wotsSum (unrankWots l ((hWotsW0 ans).toNat % htC0 l)
          ((hWotsW1 ans).toNat % htW1 l))) < htW0 l := by
      rw [htW0_eq_C0_mul]
      calc _ < htC0 l + htC0 l * (htV l - _) := Nat.add_lt_add_right hr _
        _ = htC0 l * ((htV l - _) + 1) := by ring
        _ ≤ htC0 l * htW l := Nat.mul_le_mul_left _ hdlt
    obtain ⟨he0, he1⟩ := wotsEnc_unrank l _ _ hbox hx1
    have hdig := unrankWots_digits l ((hWotsW0 ans).toNat % htC0 l +
        htC0 l * (htV l - wotsSum (unrankWots l ((hWotsW0 ans).toNat % htC0 l)
          ((hWotsW1 ans).toNat % htW1 l)))) ((hWotsW1 ans).toNat % htW1 l)
    have hsum := wotsSum_add_carry l _ _ ((hWotsW1 ans).toNat % htW1 l) hr hdlt
    rw [hv] at he0 he1 hdig hsum hs
    refine ⟨⟨⟨hdig.1, hdig.2, by rw [hsum]; omega⟩, hs⟩, ?_, hw1, he1.symm⟩
    rw [he0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, ← ht]
    exact (Nat.mod_add_div _ _).symm
  · rintro ⟨hvx, h0, hw1, h2⟩
    obtain ⟨hrv, hdv, hsplit⟩ := wotsEnc0_split l hvx.1
    have hmod : (hWotsW0 ans).toNat % htC0 l = wotsEnc0 l v % htC0 l := by
      rw [h0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrv]
    have hdiv : (hWotsW0 ans).toNat / htC0 l = t := by
      rw [h0, Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hrv, Nat.zero_add]
    have hun : unrankWots l (wotsEnc0 l v % htC0 l + htC0 l * (wotsEnc0 l v / htC0 l))
        (wotsEnc1 l v) = v := by
      rw [← hsplit]; exact unrank_wotsEnc l hvx.1
    have hsum := wotsSum_add_carry l _ _ (wotsEnc1 l v) hrv hdv
    have hsum2 : htV l = wotsSum (unrankWots l (wotsEnc0 l v % htC0 l) (wotsEnc1 l v)) +
        wotsEnc0 l v / htC0 l := by
      rw [← hsum, hun]; exact hvx.1.2.2.symm
    rw [hmod, h2]
    have hd : htV l - wotsSum (unrankWots l (wotsEnc0 l v % htC0 l) (wotsEnc1 l v)) =
        wotsEnc0 l v / htC0 l := by
      rw [hsum2]; exact Nat.add_sub_cancel_left _ _
    have hle : wotsSum (unrankWots l (wotsEnc0 l v % htC0 l) (wotsEnc1 l v)) ≤ htV l := by
      rw [hsum2]; exact Nat.le_add_right _ _
    rw [if_pos ⟨hdiv, hw1, hle, by rw [hd]; exact hdv⟩, hd, hun, if_pos hvx.2]

theorem decodeHWotsT_validX {l t : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsT l t ans = some v) : wotsValidX l v :=
  ((decodeHWotsT_some_iff l t ans v).mp h).1

theorem decodeHWotsT_valid {l t : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsT l t ans = some v) : wotsValid l v :=
  (decodeHWotsT_validX h).1

/-- An accepted answer carries its target. -/
theorem carryPayload_of_decode {l t : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsT l t ans = some v) : carryPayload l ans = t := by
  obtain ⟨hvx, h0, _, _⟩ := (decodeHWotsT_some_iff l t ans v).mp h
  obtain ⟨hrv, _, _⟩ := wotsEnc0_split l hvx.1
  unfold carryPayload
  rw [h0, Nat.add_mul_div_left _ _ (htC0_pos l), Nat.div_eq_of_lt hrv, Nat.zero_add]

/-- Decoding at the answer's own payload: what the verifier computes. -/
theorem decodeHWotsT_payload {l t : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsT l t ans = some v) : decodeHWotsT l (carryPayload l ans) ans = some v := by
  rw [carryPayload_of_decode h]; exact h

theorem carry_w0_lt (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) {v : WotsDigits} (hv : wotsValid l v) :
    wotsEnc0 l v % htC0 l + htC0 l * t < 2 ^ 64 := by
  obtain ⟨hrv, _, _⟩ := wotsEnc0_split l hv
  have hcap := carry_cap l
  calc _ < htC0 l + htC0 l * t := Nat.add_lt_add_right hrv _
    _ = htC0 l * (t + 1) := by ring
    _ ≤ htC0 l * 2 ^ CARRY_BITS := Nat.mul_le_mul_left _ ht
    _ ≤ 2 ^ 64 := hcap

theorem decodeHWotsT_hwBuild (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) (hi : BitVec 120)
    {v : WotsDigits} (hv : wotsValidX l v) {j : Nat} (hj : j < WOTS_HIT_K) :
    decodeHWotsT l t (hwBuild hi (wotsEnc0 l v % htC0 l + htC0 l * t) (wotsEnc1 l v + htW1 l * j)) =
      some v := by
  have h0 := carry_w0_lt l ht hv.1
  have h1 := wotsEnc1_lt hv.1
  have hc1 := wots_cap1 l
  have hW1 := htW1_pos l
  have hlt1 : wotsEnc1 l v + htW1 l * j < WOTS_HIT_K * htW1 l := by
    have : htW1 l * j + htW1 l ≤ htW1 l * WOTS_HIT_K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [Nat.mul_comm WOTS_HIT_K]; omega
  rw [decodeHWotsT_some_iff, hWotsW0_hwBuild, hWotsW1_hwBuild, Nat.mod_eq_of_lt h0,
    Nat.mod_eq_of_lt (show wotsEnc1 l v + htW1 l * j < 2 ^ 72 by omega)]
  refine ⟨hv, rfl, hlt1, ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-- For every target `t < 2^8`, exactly `489 · N_HTX l · 2^120` of the `2^256` outputs are accepted:
    the same count as `decodeHWots l`. -/
theorem card_decodeHWotsT_some (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsT l t a).isSome)).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
  rw [← Fintype.card_subtype]
  have hW1 := htW1_pos l
  have hspec : ∀ a (ha : (decodeHWotsT l t a).isSome = true),
      decodeHWotsT l t a = some (Option.get _ ha) := fun a ha => (Option.some_get ha).symm
  let e : {a : BitVec 256 // (decodeHWotsT l t a).isSome = true} ≃
      {v : WotsDigits // wotsValidX l v} × Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨Option.get _ ha, ((decodeHWotsT_some_iff l t a _).mp (hspec a ha)).1⟩,
       ⟨(hWotsW1 a).toNat / htW1 l,
         (Nat.div_lt_iff_lt_mul hW1).mpr ((decodeHWotsT_some_iff l t a _).mp (hspec a ha)).2.2.1⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨⟨v, hv⟩, j, hi⟩ =>
      ⟨hwBuild hi (wotsEnc0 l v % htC0 l + htC0 l * t) (wotsEnc1 l v + htW1 l * j.val),
        by rw [decodeHWotsT_hwBuild l ht hi hv j.isLt]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext
      dsimp only
      obtain ⟨_, h0, _, h2⟩ := (decodeHWotsT_some_iff l t a _).mp (hspec a ha)
      rw [← h0, ← h2, Nat.mod_add_div]
      exact hwBuild_eta a
    right_inv := fun ⟨⟨v, hv⟩, j, hi⟩ => by
      have hdec := decodeHWotsT_hwBuild l ht hi hv j.isLt
      have h1 := wotsEnc1_lt hv.1
      have hc1 := wots_cap1 l
      have hlt1 : wotsEnc1 l v + htW1 l * j.val < 2 ^ 72 := by
        have : htW1 l * j.val + htW1 l ≤ htW1 l * WOTS_HIT_K := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ j.isLt
        rw [Nat.mul_comm WOTS_HIT_K] at hc1; omega
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Subtype.ext; dsimp only; simp [hdec]
      · apply Fin.ext; dsimp only
        rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt hlt1, Nat.add_mul_div_left _ _ hW1,
          Nat.div_eq_of_lt h1, Nat.zero_add]
      · exact hi_hwBuild hi _ _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype,
    card_validWotsX, Fintype.card_fin, card_bitVec_any]
  ring

/-- The two decoders accept the same number of answers. -/
theorem card_decodeHWotsT_eq (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsT l t a).isSome)).card =
      (Finset.univ.filter (fun a : BitVec 256 => (decodeHWots l a).isSome)).card := by
  rw [card_decodeHWotsT_some l ht, card_decodeHWots_some]

/-! ### The carried bits of a level-0 authentication node -/

/-- First bit of the carried byte inside the level-0 authentication node of layer `l`: the node's low
    `121` bits sit at wire bit `18351 + 121 · htAuthBase l`, and the carried bits are the first whole wire
    byte inside them (bytes `2340`, `2476`, `2612`, `2763` of the wire). -/
def carryOff : Nat → Nat
  | 0 => 6
  | 1 => 5
  | 2 => 4
  | _ => 2

theorem carryOff_wire (l : Nat) (hl : l < D_LAYERS) :
    (BIT_MERKLE_LO + MERKLE_WIRE_LO * htAuthBase l + carryOff l) % 8 = 0 ∧
      carryOff l + CARRY_BITS ≤ MERKLE_WIRE_LO := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- The carried bits of a node: the signer's target payload. -/
def carryTarget (l : Nat) (n : Node) : Nat := n.toNat / 2 ^ carryOff l % 2 ^ CARRY_BITS

theorem carryTarget_lt (l : Nat) (n : Node) : carryTarget l n < 2 ^ CARRY_BITS :=
  Nat.mod_lt _ (by decide)

/-- Overwrite the carried bits of a node with `p mod 2^8`. -/
def carrySplice (l : Nat) (n : Node) (p : Nat) : Node :=
  BitVec.ofNat 129 (n.toNat - carryTarget l n * 2 ^ carryOff l + p % 2 ^ CARRY_BITS * 2 ^ carryOff l)

/-- The node as it travels: carried bits zero. -/
def carryClear (l : Nat) (n : Node) : Node := carrySplice l n 0

theorem carryTarget_mul_le (l : Nat) (n : Node) : carryTarget l n * 2 ^ carryOff l ≤ n.toNat := by
  unfold carryTarget
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)

theorem carryClear_toNat (l : Nat) (n : Node) :
    (carryClear l n).toNat = n.toNat - carryTarget l n * 2 ^ carryOff l := by
  unfold carryClear carrySplice
  rw [Nat.zero_mod, Nat.zero_mul, Nat.add_zero, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) n.isLt)

theorem carryClear_le (l : Nat) (n : Node) : (carryClear l n).toNat ≤ n.toNat := by
  rw [carryClear_toNat]; exact Nat.sub_le _ _

theorem carryTarget_clear (l : Nat) (n : Node) : carryTarget l (carryClear l n) = 0 := by
  have hle := carryTarget_mul_le l n
  have hpos : 0 < 2 ^ carryOff l := by positivity
  unfold carryTarget at hle ⊢
  rw [carryClear_toNat]
  unfold carryTarget
  set a := n.toNat
  set o := 2 ^ carryOff l
  have h1 : a = o * (a / o) + a % o := (Nat.div_add_mod a o).symm
  have h2 : a / o = 2 ^ CARRY_BITS * (a / o / 2 ^ CARRY_BITS) + a / o % 2 ^ CARRY_BITS :=
    (Nat.div_add_mod _ _).symm
  have h3 : a - a / o % 2 ^ CARRY_BITS * o = o * (2 ^ CARRY_BITS * (a / o / 2 ^ CARRY_BITS)) + a % o := by
    have : o * (a / o) = o * (2 ^ CARRY_BITS * (a / o / 2 ^ CARRY_BITS)) + a / o % 2 ^ CARRY_BITS * o := by
      conv_lhs => rw [h2]
      ring
    omega
  rw [h3, Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), Nat.zero_add,
    Nat.mul_mod_right]

/-- Splicing the target back into the cleared node restores the node. -/
theorem carrySplice_clear (l : Nat) (n : Node) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  have hle := carryTarget_mul_le l n
  unfold carrySplice
  rw [carryTarget_clear, Nat.zero_mul, Nat.sub_zero, carryClear_toNat,
    Nat.mod_eq_of_lt (carryTarget_lt l n), Nat.sub_add_cancel hle]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt n.isLt

theorem carryOff_cases (l : Nat) : carryOff l = 6 ∨ carryOff l = 5 ∨ carryOff l = 4 ∨ carryOff l = 2 := by
  match l with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | _ + 3 => exact Or.inr (Or.inr (Or.inr rfl))

/-- The splice overwrites bits and never carries. -/
theorem carrySplice_toNat (l : Nat) (n : Node) (p : Nat) :
    (carrySplice l n p).toNat =
      n.toNat - carryTarget l n * 2 ^ carryOff l + p % 2 ^ CARRY_BITS * 2 ^ carryOff l := by
  have hn := n.isLt
  unfold carrySplice
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold carryTarget CARRY_BITS
  rcases carryOff_cases l with h | h | h | h <;> rw [h] <;> omega

theorem carryTarget_splice (l : Nat) (n : Node) (p : Nat) :
    carryTarget l (carrySplice l n p) = p % 2 ^ CARRY_BITS := by
  have hn := n.isLt
  have hs := carrySplice_toNat l n p
  unfold carryTarget CARRY_BITS at hs ⊢
  rcases carryOff_cases l with h | h | h | h <;> rw [h] at hs ⊢ <;> omega

theorem carryClear_splice (l : Nat) (n : Node) (p : Nat) :
    carryClear l (carrySplice l n p) = carryClear l n := by
  apply BitVec.eq_of_toNat_eq
  have hn := n.isLt
  have hs := carrySplice_toNat l n p
  have ht := carryTarget_splice l n p
  rw [carryClear_toNat, carryClear_toNat, ht]
  unfold carryTarget CARRY_BITS at hs ⊢
  rcases carryOff_cases l with h | h | h | h <;> rw [h] at hs ⊢ <;> omega

theorem carryClear_of_target_zero (l : Nat) {n : Node} (h : carryTarget l n = 0) : carryClear l n = n := by
  apply BitVec.eq_of_toNat_eq
  rw [carryClear_toNat, h, Nat.zero_mul, Nat.sub_zero]

/-- A travelling node (carried bits zero) whose splice is `n` is the cleared `n`. -/
theorem eq_carryClear_of_splice (l : Nat) {a n : Node} {p : Nat} (hz : carryTarget l a = 0)
    (hs : carrySplice l a p = n) : a = carryClear l n ∧ carryTarget l n = p % 2 ^ CARRY_BITS := by
  subst hs
  exact ⟨by rw [carryClear_splice, carryClear_of_target_zero l hz], carryTarget_splice l a p⟩

/-- Clear / splice on the first node of an authentication path. -/
def carryClearAuth (l : Nat) : List Node → List Node
  | [] => []
  | a :: rest => carryClear l a :: rest

def carrySpliceAuth (l : Nat) (p : Nat) : List Node → List Node
  | [] => []
  | a :: rest => carrySplice l a p :: rest

theorem length_carryClearAuth (l : Nat) (xs : List Node) : (carryClearAuth l xs).length = xs.length := by
  cases xs <;> rfl

theorem length_carrySpliceAuth (l p : Nat) (xs : List Node) :
    (carrySpliceAuth l p xs).length = xs.length := by
  cases xs <;> rfl

theorem carrySpliceAuth_clear (l : Nat) (xs : List Node) :
    carrySpliceAuth l (carryTarget l (xs.getD 0 0)) (carryClearAuth l xs) = xs := by
  cases xs with
  | nil => rfl
  | cons a rest => simp [carryClearAuth, carrySpliceAuth, carrySplice_clear]

/-- A travelling path (first node's carried bits zero) whose splice is `ys` is the cleared `ys`. -/
theorem eq_carryClearAuth_of_splice (l : Nat) {xs ys : List Node} {p : Nat} (hlen : 0 < xs.length)
    (hz : carryTarget l (xs.getD 0 0) = 0) (hs : carrySpliceAuth l p xs = ys) :
    xs = carryClearAuth l ys ∧ carryTarget l (ys.getD 0 0) = p % 2 ^ CARRY_BITS := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
    subst hs
    simp only [List.getD_cons_zero] at hz
    obtain ⟨h1, h2⟩ := eq_carryClear_of_splice l (p := p) hz rfl
    simp only [carrySpliceAuth, carryClearAuth, List.getD_cons_zero]
    exact ⟨by rw [← h1], h2⟩

/-- The verifier's decoder: the answer's own payload, which must fit the carried bits. -/
def decodeHWotsV (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  if carryPayload l ans < 2 ^ CARRY_BITS then decodeHWotsT l (carryPayload l ans) ans else none

theorem decodeHWotsV_of_T {l t : Nat} (ht : t < 2 ^ CARRY_BITS) {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsT l t ans = some v) : decodeHWotsV l ans = some v ∧ carryPayload l ans = t := by
  have hp := carryPayload_of_decode h
  unfold decodeHWotsV
  rw [hp, if_pos ht]
  exact ⟨h, rfl⟩

theorem decodeHWotsV_some {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsV l ans = some v) :
    carryPayload l ans < 2 ^ CARRY_BITS ∧ decodeHWotsT l (carryPayload l ans) ans = some v := by
  unfold decodeHWotsV at h
  split_ifs at h with hp
  exact ⟨hp, h⟩

theorem decodeHWotsV_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsV l ans = some v) : wotsValid l v :=
  decodeHWotsT_valid (decodeHWotsV_some h).2

/-! ### Normal form of an answer for a target -/

theorem decodeHWots_zero_ans (l : Nat) : decodeHWots l (0#256) = none := by
  cases h : decodeHWots l (0#256) with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨hvX, h0, _, h2⟩ := (decodeHWots_some_iff l _ v).mp h
    have e0 : wotsEnc0 l v = 0 := by rw [← h0]; simp [hWotsW0]
    have e1 : wotsEnc1 l v = 0 := by rw [← h2]; simp [hWotsW1]
    have hu := unrank_wotsEnc l hvX.1
    rw [e0, e1] at hu
    have hs : wotsSum v = 0 := by
      rw [← hu]; unfold wotsSum unrankWots wotsDigitOf
      apply Finset.sum_eq_zero; intro i _
      split_ifs <;> simp
    have hV := hvX.1.2.2
    have hv : htV l ≠ 0 := by rcases l with _ | _ | _ | _ | n <;> simp [htV]
    omega

/-- An answer rewritten so that the plain decoder reads what the carry decoder reads at target `t`:
    the first word becomes the full codeword word, a rejected answer becomes `0`. -/
def carryNorm (l t : Nat) (y : BitVec 256) : BitVec 256 :=
  match decodeHWotsT l t y with
  | some v => hwBuild (y.extractLsb' 136 120) (wotsEnc0 l v) (hWotsW1 y).toNat
  | none => 0

theorem decodeHWots_carryNorm (l t : Nat) (y : BitVec 256) :
    decodeHWots l (carryNorm l t y) = decodeHWotsT l t y := by
  unfold carryNorm
  cases h : decodeHWotsT l t y with
  | none => exact decodeHWots_zero_ans l
  | some v =>
    obtain ⟨hvx, _, hw1, h2⟩ := (decodeHWotsT_some_iff l t y v).mp h
    have h0 := wotsEnc0_lt hvx.1
    have hc0 := wots_cap0 l
    show decodeHWots l (hwBuild (y.extractLsb' 136 120) (wotsEnc0 l v) (hWotsW1 y).toNat) = some v
    rw [decodeHWots_some_iff, hWotsW0_hwBuild, hWotsW1_hwBuild, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (hWotsW1 y).isLt]
    exact ⟨hvx, rfl, hw1, h2⟩

/-! ### Moving an answer between targets

`carrySwap l t` exchanges the first-word quotient values `0` and `t` and keeps everything else, so the carry
decoder at target `t` reads `carrySwap l t y` exactly as the decoder at target `0` reads `y`. Secret answer
tables can therefore be kept in target-`0` coordinates, independent of the key-side target. -/

/-- Exchange `0` and `t`. -/
def swap0 (t q : Nat) : Nat := if q = 0 then t else if q = t then 0 else q

theorem swap0_swap0 (t q : Nat) : swap0 t (swap0 t q) = q := by
  unfold swap0; split_ifs <;> omega

theorem swap0_eq_t_iff (t q : Nat) : swap0 t q = t ↔ q = 0 := by
  unfold swap0; split_ifs <;> omega

theorem swap0_le (t q : Nat) : swap0 t q ≤ max t q := by
  unfold swap0; split_ifs <;> omega

def carrySwap (l t : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild (y.extractLsb' 136 120)
    ((hWotsW0 y).toNat % htC0 l + htC0 l * swap0 t ((hWotsW0 y).toNat / htC0 l)) (hWotsW1 y).toNat

theorem carrySwap_w0_lt (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) (y : BitVec 256) :
    (hWotsW0 y).toNat % htC0 l + htC0 l * swap0 t ((hWotsW0 y).toNat / htC0 l) < 2 ^ 64 := by
  have hC := htC0_pos l
  have hy := (hWotsW0 y).isLt
  have hr := Nat.mod_lt (hWotsW0 y).toNat hC
  have hcap := carry_cap l
  have hsw := swap0_le t ((hWotsW0 y).toNat / htC0 l)
  rcases le_total t ((hWotsW0 y).toNat / htC0 l) with h | h
  · have h1 : swap0 t ((hWotsW0 y).toNat / htC0 l) ≤ (hWotsW0 y).toNat / htC0 l := by
      rw [max_eq_right h] at hsw; exact hsw
    calc _ ≤ (hWotsW0 y).toNat % htC0 l + htC0 l * ((hWotsW0 y).toNat / htC0 l) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
      _ = (hWotsW0 y).toNat := Nat.mod_add_div _ _
      _ < 2 ^ 64 := hy
  · have h1 : swap0 t ((hWotsW0 y).toNat / htC0 l) ≤ t := by
      rw [max_eq_left h] at hsw; exact hsw
    calc _ < htC0 l + htC0 l * swap0 t ((hWotsW0 y).toNat / htC0 l) := Nat.add_lt_add_right hr _
      _ = htC0 l * (swap0 t ((hWotsW0 y).toNat / htC0 l) + 1) := by ring
      _ ≤ htC0 l * 2 ^ CARRY_BITS := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ 64 := hcap

theorem hWotsW0_carrySwap (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) (y : BitVec 256) :
    (hWotsW0 (carrySwap l t y)).toNat =
      (hWotsW0 y).toNat % htC0 l + htC0 l * swap0 t ((hWotsW0 y).toNat / htC0 l) := by
  unfold carrySwap
  rw [hWotsW0_hwBuild, Nat.mod_eq_of_lt (carrySwap_w0_lt l ht y)]

theorem hWotsW1_carrySwap (l t : Nat) (y : BitVec 256) :
    (hWotsW1 (carrySwap l t y)).toNat = (hWotsW1 y).toNat := by
  unfold carrySwap
  rw [hWotsW1_hwBuild, Nat.mod_eq_of_lt (hWotsW1 y).isLt]

/-- The decoder at target `t` reads `carrySwap l t y` as the decoder at target `0` reads `y`. -/
theorem decodeHWotsT_carrySwap (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) (y : BitVec 256) :
    decodeHWotsT l t (carrySwap l t y) = decodeHWotsT l 0 y := by
  have hC := htC0_pos l
  apply Option.ext
  intro v
  rw [decodeHWotsT_some_iff, decodeHWotsT_some_iff, hWotsW0_carrySwap l ht,
    hWotsW1_carrySwap]
  constructor
  · rintro ⟨hvx, h0, h1, h2⟩
    obtain ⟨hrv, _, _⟩ := wotsEnc0_split l hvx.1
    have hr := Nat.mod_lt (hWotsW0 y).toNat hC
    have hm := congrArg (· % htC0 l) h0
    have hd := congrArg (· / htC0 l) h0
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hrv] at hm
    simp only [Nat.add_mul_div_left _ _ hC, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hrv, Nat.zero_add] at hd
    have hq0 := (swap0_eq_t_iff t _).mp hd
    refine ⟨hvx, ?_, h1, h2⟩
    rw [Nat.mul_zero, Nat.add_zero, ← hm]
    conv_lhs => rw [← Nat.mod_add_div (hWotsW0 y).toNat (htC0 l), hq0, Nat.mul_zero, Nat.add_zero]
  · rintro ⟨hvx, h0, h1, h2⟩
    refine ⟨hvx, ?_, h1, h2⟩
    rw [Nat.mul_zero, Nat.add_zero] at h0
    obtain ⟨hrv, _, _⟩ := wotsEnc0_split l hvx.1
    have hq : (hWotsW0 y).toNat / htC0 l = 0 := by rw [h0]; exact Nat.div_eq_of_lt hrv
    have hm : (hWotsW0 y).toNat % htC0 l = wotsEnc0 l v % htC0 l := by rw [h0]; exact Nat.mod_eq_of_lt hrv
    rw [hq, hm, (swap0_eq_t_iff t 0).mpr rfl]

theorem carrySwap_carrySwap (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) (y : BitVec 256) :
    carrySwap l t (carrySwap l t y) = y := by
  have hC := htC0_pos l
  have hr := Nat.mod_lt (hWotsW0 y).toNat hC
  have h0 := hWotsW0_carrySwap l ht y
  have h1 := hWotsW1_carrySwap l t y
  have htop : (carrySwap l t y).extractLsb' 136 120 = y.extractLsb' 136 120 := by
    unfold carrySwap; exact hi_hwBuild _ _ _
  have key : ∀ z : BitVec 256, carrySwap l t z = hwBuild (z.extractLsb' 136 120)
      ((hWotsW0 z).toNat % htC0 l + htC0 l * swap0 t ((hWotsW0 z).toNat / htC0 l)) (hWotsW1 z).toNat :=
    fun _ => rfl
  rw [key (carrySwap l t y), htop, h1, h0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hC,
    Nat.div_eq_of_lt hr, Nat.zero_add, swap0_swap0, Nat.mod_add_div]
  exact hwBuild_eta y

theorem carrySwap_bijective (l : Nat) {t : Nat} (ht : t < 2 ^ CARRY_BITS) :
    Function.Bijective (carrySwap l t) :=
  Function.Involutive.bijective (carrySwap_carrySwap l ht)

end ShrincsGolfCandidate.Bgs4.Codebook
