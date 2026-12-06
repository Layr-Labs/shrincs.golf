import ShrincsGolfCandidate.F139_2846.BgsCode
import ShrincsGolfCandidate.F139_2846.Digits
import ShrincsGolfCandidate.F139_2846.Rates

/-! WOTS digest probabilities and arithmetic for the five carried auth nodes. -/

namespace ShrincsGolfCandidate.F139_2846.DigitsCarry

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Rates
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.BgsCode
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

abbrev M_A : Nat := 139 * 2 ^ 120
abbrev K_bf : Nat := 12
abbrev M_TOP : Nat := K_bf * BGS_T_MSG

def qAuthCap (l : Fin 4) : Nat := (M_A + htT l - 1) / htT l
abbrev qTopCap : Nat := (M_A + M_TOP - 1) / M_TOP

def hiAuthCap (l : Fin 4) : Nat := (qAuthCap l + 2 ^ 96 - 1) / 2 ^ 96
abbrev hiTopCap : Nat := 1758

theorem qTopCap_eq : qTopCap = 139265281130042832972760286741626 := by decide

theorem hiAuthCap_values :
    hiAuthCap 0 = 43886 ∧ hiAuthCap 1 = 44908 ∧
    hiAuthCap 2 = 54093 ∧ hiAuthCap 3 = 56611 := by decide

theorem qAuthCap_pos (l : Fin 4) : 0 < qAuthCap l := by fin_cases l <;> decide

theorem hiAuthCap_pos (l : Fin 4) : 0 < hiAuthCap l := by fin_cases l <;> decide

def carryTarget (l : Fin 4) (n : NodeM) : Nat := nodeMToNat n % htT l

def carryQuot (l : Fin 4) (n : NodeM) : Fin (qAuthCap l) :=
  ⟨nodeMToNat n / htT l, by
    have hn := nodeMToNat_lt n
    fin_cases l <;> simp only [qAuthCap, M_A, htT] <;> omega⟩

theorem carryTarget_lt (l : Fin 4) (n : NodeM) : carryTarget l n < htT l :=
  Nat.mod_lt _ (htT_pos l)

def carryNat (l : Fin 4) (q : Fin (qAuthCap l)) (t : Nat) : Nat := q.val * htT l + t

def carrySplice (l : Fin 4) (q : Fin (qAuthCap l)) (t : Nat) : Option NodeM :=
  let full := carryNat l q t
  if full < M_A then some (nodeMOfNat full) else none

theorem carryNat_eq (l : Fin 4) (n : NodeM) :
    carryNat l (carryQuot l n) (carryTarget l n) = nodeMToNat n := by
  simp only [carryNat, carryQuot, carryTarget]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem carrySplice_eq (l : Fin 4) (n : NodeM) :
    carrySplice l (carryQuot l n) (carryTarget l n) = some n := by
  simp only [carrySplice, carryNat_eq, nodeMToNat_lt, ↓reduceIte, nodeMOfNat_toNat]

theorem carrySplice_fields (l : Fin 4) (q : Fin (qAuthCap l)) (t : Nat) (n : NodeM)
    (ht : t < htT l) (ok : carrySplice l q t = some n) :
    q = carryQuot l n ∧ t = carryTarget l n := by
  unfold carrySplice at ok
  dsimp only at ok
  split at ok
  next bound =>
    have hn : carryNat l q t = nodeMToNat n := by
      rw [← Option.some.inj ok, nodeMToNat_ofNat _ bound]
    have hpos := htT_pos l
    refine ⟨Fin.ext ?_, ?_⟩
    · change q.val = nodeMToNat n / htT l
      rw [← hn, carryNat, Nat.mul_comm q.val, Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, Nat.add_zero]
    · change t = nodeMToNat n % htT l
      rw [← hn, carryNat, Nat.mul_comm q.val, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  · cases ok

def topTarget (n : NodeM) : Fin BGS_T_MSG :=
  ⟨nodeMToNat n % BGS_T_MSG, Nat.mod_lt _ (by decide)⟩

def topQuot (n : NodeM) : Fin qTopCap :=
  ⟨nodeMToNat n / M_TOP, by
    have hn := nodeMToNat_lt n
    simp only [qTopCap, M_TOP, M_A, K_bf, BGS_T_MSG]
    omega⟩

def topBrute (n : NodeM) : Fin K_bf :=
  ⟨nodeMToNat n / BGS_T_MSG % K_bf, Nat.mod_lt _ (by decide)⟩

def topCandidateNat (q : Fin qTopCap) (b : Fin K_bf) (t : Nat) : Nat :=
  (q.val * K_bf + b.val) * BGS_T_MSG + t

theorem topCandidateNat_eq (n : NodeM) :
    topCandidateNat (topQuot n) (topBrute n) (topTarget n).val = nodeMToNat n := by
  simp only [topCandidateNat, topQuot, topBrute, topTarget, M_TOP, K_bf, BGS_T_MSG]
  omega

private def splitWotsAnswer : BitVec 256 ≃ BitVec 128 × BitVec 64 × BitVec 64 where
  toFun x := (x.extractLsb' 0 128, x.extractLsb' 128 64, x.extractLsb' 192 64)
  invFun x := BitVec.ofNat 256 (x.1.toNat + 2 ^ 128 * (x.2.1.toNat + 2 ^ 64 * x.2.2.toNat))
  left_inv x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      pow_zero, Nat.div_one]
    have := x.isLt
    omega
  right_inv x := by
    have h0 := x.1.isLt
    have h1 := x.2.1.isLt
    have h2 := x.2.2.isLt
    refine Prod.ext (BitVec.eq_of_toNat_eq ?_)
      (Prod.ext (BitVec.eq_of_toNat_eq ?_) (BitVec.eq_of_toNat_eq ?_))
    all_goals
      simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        pow_zero, Nat.div_one]
      omega

private theorem card_word_lt (bits lim : Nat) (hlim : lim ≤ 2 ^ bits) :
    (Finset.univ.filter (fun x : BitVec bits => x.toNat < lim)).card = lim := by
  conv_rhs => rw [← Finset.card_range lim]
  refine Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro a _ b _ he
    exact BitVec.eq_of_toNat_eq he
  · intro i hi
    have hlt := Finset.mem_range.mp hi
    refine ⟨BitVec.ofNat bits i, ?_, ?_⟩
    · simp [Nat.mod_eq_of_lt (hlt.trans_le hlim), hlt]
    · simp [Nat.mod_eq_of_lt (hlt.trans_le hlim)]

private theorem card_word_mod (bits K M t : Nat) (hM : 0 < M) (ht : t < M)
    (hlim : K * M ≤ 2 ^ bits) :
    (Finset.univ.filter (fun x : BitVec bits => x.toNat < K * M ∧ x.toNat % M = t)).card = K := by
  conv_rhs => rw [← Finset.card_range K]
  refine Finset.card_bij (fun x _ => x.toNat / M) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using (Finset.mem_filter.mp hx).2.1)
  · intro a ha b hb he
    have hma := (Finset.mem_filter.mp ha).2.2
    have hmb := (Finset.mem_filter.mp hb).2.2
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.mod_add_div a.toNat M, ← Nat.mod_add_div b.toNat M, hma, hmb, he]
  · intro i hi
    have hli := Finset.mem_range.mp hi
    let x := t + i * M
    have hx : x < K * M := calc
      t + i * M < M + i * M := Nat.add_lt_add_right ht _
      _ = (i + 1) * M := by ring
      _ ≤ K * M := Nat.mul_le_mul_right M hli
    have hx64 := hx.trans_le hlim
    refine ⟨BitVec.ofNat bits x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx64, hx, true_and, x, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64, x, Nat.add_mul_div_right _ _ hM,
        Nat.div_eq_of_lt ht, Nat.zero_add]

private theorem card_factor (P : BitVec 128 → Prop) (T : BitVec 64 → Prop)
    [DecidablePred P] [DecidablePred T] :
    (Finset.univ.filter fun a : BitVec 256 => P (a.extractLsb' 0 128) ∧ T (a.extractLsb' 128 64)).card =
    (Finset.univ.filter P).card * (Finset.univ.filter T).card * 2 ^ 64 := by
  let S := (Finset.univ.filter P) ×ˢ ((Finset.univ.filter T) ×ˢ (Finset.univ : Finset (BitVec 64)))
  have hm :
      (Finset.univ.filter fun a : BitVec 256 => P (a.extractLsb' 0 128) ∧ T (a.extractLsb' 128 64)).map
        splitWotsAnswer.toEmbedding = S := by
    ext x
    simp only [S, Finset.mem_map, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      refine ⟨splitWotsAnswer.symm x, ?_, splitWotsAnswer.apply_symm_apply x⟩
      have h := splitWotsAnswer.apply_symm_apply x
      have h0 := congrArg (fun z : BitVec 128 × BitVec 64 × BitVec 64 => z.1) h
      have h1 := congrArg (fun z : BitVec 128 × BitVec 64 × BitVec 64 => z.2.1) h
      change (splitWotsAnswer.symm x).extractLsb' 0 128 = x.1 at h0
      change (splitWotsAnswer.symm x).extractLsb' 128 64 = x.2.1 at h1
      rw [h0, h1]
      exact hx
  have hbij := congrArg Finset.card hm
  rw [Finset.card_map] at hbij
  have hc : Fintype.card (BitVec 64) = 2 ^ 64 := by
    let e : BitVec 64 ≃ Fin (2 ^ 64) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hbij]
  simp only [S, Finset.card_product, Finset.card_univ, hc, mul_assoc]

theorem card_wotsAcceptAns (l : Fin 4) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter fun a : BitVec 256 => wotsAcceptAns l a t = true).card =
      (htKr l * layerCount l * htKt l) * 2 ^ 64 := by
  have hrLim : htKr l * layerCount l ≤ 2 ^ 128 := by fin_cases l <;> decide
  have htLim : htKt l * htT l ≤ 2 ^ 64 := by fin_cases l <;> decide
  have he : (Finset.univ.filter fun a : BitVec 256 => wotsAcceptAns l a t = true) =
      Finset.univ.filter (fun a : BitVec 256 => (a.extractLsb' 0 128).toNat < htKr l * layerCount l ∧
        ((a.extractLsb' 128 64).toNat < htKt l * htT l ∧
         (a.extractLsb' 128 64).toNat % htT l = t)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsAcceptAns_iff, wotsValidAns_iff,
      lo128, wotsPayload]
    exact and_assoc
  rw [he, card_factor (fun x => x.toNat < htKr l * layerCount l)
    (fun x => x.toNat < htKt l * htT l ∧ x.toNat % htT l = t),
    card_word_lt _ _ hrLim, card_word_mod _ _ _ _ (htT_pos l) ht htLim]

theorem card_wotsRankPayload (l : Fin 4) (r : Fin (layerCount l)) (t : Nat) (ht : t < htT l) :
    (Finset.univ.filter fun a : BitVec 256 =>
      wotsValidAns l a = true ∧ wotsRank l a = r ∧ wotsPayload l a = t).card =
      (htKr l * htKt l) * 2 ^ 64 := by
  have hrLim : htKr l * layerCount l ≤ 2 ^ 128 := by fin_cases l <;> decide
  have htLim : htKt l * htT l ≤ 2 ^ 64 := by fin_cases l <;> decide
  have he : (Finset.univ.filter fun a : BitVec 256 =>
      wotsValidAns l a = true ∧ wotsRank l a = r ∧ wotsPayload l a = t) =
      Finset.univ.filter (fun a : BitVec 256 =>
        ((a.extractLsb' 0 128).toNat < htKr l * layerCount l ∧
         (a.extractLsb' 0 128).toNat % layerCount l = r.val) ∧
        ((a.extractLsb' 128 64).toNat < htKt l * htT l ∧
         (a.extractLsb' 128 64).toNat % htT l = t)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wotsValidAns_iff, lo128,
      wotsRank, Fin.ext_iff, wotsPayload]
    tauto
  rw [he, card_factor (fun x => x.toNat < htKr l * layerCount l ∧ x.toNat % layerCount l = r.val)
    (fun x => x.toNat < htKt l * htT l ∧ x.toNat % htT l = t),
    card_word_mod _ _ _ _ (layerCount_pos l) r.isLt hrLim,
    card_word_mod _ _ _ _ (htT_pos l) ht htLim]

private theorem uniform_count (P : BitVec 256 → Prop) [DecidablePred P] (n : Nat)
    (h : (Finset.univ.filter P).card = n * 2 ^ 64) :
    Pr[P | ($ᵗ BitVec 256)] = (n : ℝ≥0∞) / 2 ^ 192 := by
  let e : BitVec 256 ≃ Fin (2 ^ 256) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  rw [probEvent_uniformSample, h, Fintype.card_congr e, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_assoc, div_eq_mul_inv,
    inv_pow_eq 192 (by decide)]
  simp only [unitRisk, Nat.cast_pow, Nat.cast_ofNat, Nat.reduceSub]

theorem uniform_wotsAcceptAns (l : Fin 4) (t : Nat) (ht : t < htT l) :
    Pr[fun a : BitVec 256 => wotsAcceptAns l a t = true | ($ᵗ BitVec 256)] =
      ((htKr l * layerCount l * htKt l : Nat) : ℝ≥0∞) / 2 ^ 192 :=
  uniform_count _ _ (card_wotsAcceptAns l t ht)

theorem uniform_wotsRankPayload (l : Fin 4) (r : Fin (layerCount l)) (t : Nat) (ht : t < htT l) :
    Pr[fun a : BitVec 256 =>
      wotsValidAns l a = true ∧ wotsRank l a = r ∧ wotsPayload l a = t | ($ᵗ BitVec 256)] =
      ((htKr l * htKt l : Nat) : ℝ≥0∞) / 2 ^ 192 :=
  uniform_count _ _ (card_wotsRankPayload l r t ht)

theorem wotsRankPayload_rate (l : Fin 4) :
    ((htKr l * htKt l : Nat) : ℝ≥0∞) / 2 ^ 192 ≤
      ((256 * 2 ^ 128 : Nat) : ℝ≥0∞) * baseUnit := by
  rw [div_eq_mul_inv, inv_pow_eq 192 (by decide), ← mul_assoc, ← Nat.cast_mul, nat_mul_unit_eq_base]
  exact nat_mul_base_le (by fin_cases l <;> decide)

theorem uniform_wotsRankPayload_le (l : Fin 4) (r : Fin (layerCount l)) (t : Nat) (ht : t < htT l) :
    Pr[fun a : BitVec 256 =>
      wotsValidAns l a = true ∧ wotsRank l a = r ∧ wotsPayload l a = t | ($ᵗ BitVec 256)] ≤ rHi := by
  rw [uniform_wotsRankPayload l r t ht]
  exact (wotsRankPayload_rate l).trans (nat_mul_base_le (by decide))

end ShrincsGolfCandidate.F139_2846.DigitsCarry
