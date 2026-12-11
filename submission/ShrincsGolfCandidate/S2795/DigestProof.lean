import ShrincsGolfCandidate.S2795.Digest
import ShrincsGolfCandidate.S2795.FracCodec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-! # How many hash answers decode to a given digest (`DigestProof.lean`). Lane `codec`. -/

namespace ShrincsGolfCandidate.S2795

namespace DigestCode

open FracCodec (decode encode valid)

/-! ### The four fields of a hash answer -/

/-- Widths of the pieces of a hash answer, lowest first. -/
def ansRad : List Nat := [2 ^ 64, 2 ^ 6, 2 ^ 58, 2 ^ 64, 2 ^ 10, 2 ^ 54]
theorem ansRad_prod : ansRad.prod = 2 ^ 256 := by decide +kernel

theorem decode_ans (a : BitVec 256) : decode ansRad a.toNat = [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 6).toNat, dgF1 a, dgF2 a,
    (a.extractLsb' 192 10).toNat, dgF3 a] := by
  simp only [ansRad, dgF1, dgF2, dgF3, decode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.pow_zero, Nat.div_one, Nat.reduceAdd]

/-- Hash answer with the given raw bits and fields. -/
def mk (R F1 F2 F3 : Nat) : BitVec 256 := BitVec.ofNat 256 (encode ansRad [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ 6, F1, F2, R / 2 ^ 70, F3])

theorem fields_lt (a : BitVec 256) : dgRaw a < 2 ^ 80 ∧ dgF1 a < 2 ^ 58 ∧ dgF2 a < 2 ^ 64 ∧ dgF3 a < 2 ^ 54 := by
  have h0 := (a.extractLsb' 0 64).isLt
  have h1 := (a.extractLsb' 64 6).isLt
  have h2 := (a.extractLsb' 192 10).isLt
  exact ⟨by unfold dgRaw; omega, (a.extractLsb' 70 58).isLt, (a.extractLsb' 128 64).isLt, (a.extractLsb' 202 54).isLt⟩

theorem mk_fields (a : BitVec 256) : mk (dgRaw a) (dgF1 a) (dgF2 a) (dgF3 a) = a := by
  have h0 := (a.extractLsb' 0 64).isLt
  have h1 := (a.extractLsb' 64 6).isLt
  have h2 := (a.extractLsb' 192 10).isLt
  have e0 : dgRaw a % 2 ^ 64 = (a.extractLsb' 0 64).toNat := by unfold dgRaw; omega
  have e1 : dgRaw a / 2 ^ 64 % 2 ^ 6 = (a.extractLsb' 64 6).toNat := by unfold dgRaw; omega
  have e2 : dgRaw a / 2 ^ 70 = (a.extractLsb' 192 10).toNat := by unfold dgRaw; omega
  rw [mk, e0, e1, e2, ← decode_ans, FracCodec.encode_decode (by rw [ansRad_prod]; exact a.isLt)]
  exact BitVec.ofNat_toNat _ _

theorem fields_mk {R F1 F2 F3 : Nat} (hR : R < 2 ^ 80) (h1 : F1 < 2 ^ 58) (h2 : F2 < 2 ^ 64) (h3 : F3 < 2 ^ 54) :
    dgRaw (mk R F1 F2 F3) = R ∧ dgF1 (mk R F1 F2 F3) = F1 ∧ dgF2 (mk R F1 F2 F3) = F2 ∧ dgF3 (mk R F1 F2 F3) = F3 := by
  have hv : valid ansRad [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ 6, F1, F2, R / 2 ^ 70, F3] = true := by
    simp only [ansRad, FracCodec.valid_cons]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), h1, h2, by omega, h3, rfl⟩
  have e : (mk R F1 F2 F3).toNat = encode ansRad [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ 6, F1, F2, R / 2 ^ 70, F3] := by
    rw [mk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := FracCodec.encode_lt hv
    rwa [ansRad_prod] at this
  have d := decode_ans (mk R F1 F2 F3)
  rw [e, FracCodec.decode_encode hv] at d
  simp only [List.cons.injEq, and_true] at d
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := d
  refine ⟨?_, d2.symm, d3.symm, d5.symm⟩
  unfold dgRaw
  omega

/-! ### Digits -/

/-- Uses of the 80 raw bits: `lf0`, `lf2`, low parts of `v1` and `v3`, `u`, leaves of the 15 rounds. -/
def rawRad : List Nat := [2 ^ 9, 2 ^ 9, 2 ^ 8, 2 ^ 2, 2 ^ 6, 2 ^ 4, 2 ^ 4, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 2]
def f1Rad : List Nat := [19, 551, 173, 167, 143]
def midRad : List Nat := [47, 47, 47, 47, 47, 47]
theorem rads : rawRad.prod = 2 ^ 80 ∧ f1Rad.prod = HMSG_BASE ∧ midRad.prod = HMSG_MID := by decide +kernel

def rawDig (g : GoodDigest) (v1 v3 : Nat) : List Nat :=
  [g.pos.lf0.val, g.pos.lf2.val, v1 % 256, v3 % 4, g.ch.u.val, (g.ch.lf 0).val, (g.ch.lf 1).val, (g.ch.lf 2).val, (g.ch.lf 3).val,
   (g.ch.lf 4).val, (g.ch.lf 5).val, (g.ch.lf 6).val, (g.ch.lf 7).val, (g.ch.lf 8).val, (g.ch.lf 9).val, (g.ch.lf 10).val,
   (g.ch.lf 11).val, (g.ch.lf 12).val, (g.ch.lf 13).val, (g.ch.lf 14).val]
def f1Dig (g : GoodDigest) (v1 v3 : Nat) : List Nat := [v1 / 256, v3 / 4, (g.ch.wd 0).val, (g.ch.wd 1).val, (g.ch.wd 14).val]
def f2Dig (g : GoodDigest) : List Nat :=
  [(g.ch.wd 2).val, (g.ch.wd 3).val, (g.ch.wd 4).val, (g.ch.wd 5).val, (g.ch.wd 6).val, (g.ch.wd 7).val]
def f3Dig (g : GoodDigest) : List Nat :=
  [(g.ch.wd 8).val, (g.ch.wd 9).val, (g.ch.wd 10).val, (g.ch.wd 11).val, (g.ch.wd 12).val, (g.ch.wd 13).val]

theorem valid_raw (g : GoodDigest) (v1 v3 : Nat) : valid rawRad (rawDig g v1 v3) = true := by
  simp only [rawRad, rawDig, FracCodec.valid_cons]
  exact ⟨g.pos.lf0.isLt, g.pos.lf2.isLt, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), g.ch.u.isLt, (g.ch.lf 0).isLt, (g.ch.lf 1).isLt,
    (g.ch.lf 2).isLt, (g.ch.lf 3).isLt, (g.ch.lf 4).isLt, (g.ch.lf 5).isLt, (g.ch.lf 6).isLt, (g.ch.lf 7).isLt, (g.ch.lf 8).isLt,
    (g.ch.lf 9).isLt, (g.ch.lf 10).isLt, (g.ch.lf 11).isLt, (g.ch.lf 12).isLt, (g.ch.lf 13).isLt, (g.ch.lf 14).isLt, rfl⟩
theorem valid_f1 (g : GoodDigest) {v1 v3 : Nat} (h1 : v1 < 4864) (h3 : v3 < 2204) : valid f1Rad (f1Dig g v1 v3) = true := by
  simp only [f1Rad, f1Dig, FracCodec.valid_cons]
  exact ⟨by omega, by omega, (g.ch.wd 0).isLt, (g.ch.wd 1).isLt, (g.ch.wd 14).isLt, rfl⟩
theorem valid_f2 (g : GoodDigest) : valid midRad (f2Dig g) = true := by
  simp only [midRad, f2Dig, FracCodec.valid_cons]
  exact ⟨(g.ch.wd 2).isLt, (g.ch.wd 3).isLt, (g.ch.wd 4).isLt, (g.ch.wd 5).isLt, (g.ch.wd 6).isLt, (g.ch.wd 7).isLt, rfl⟩
theorem valid_f3 (g : GoodDigest) : valid midRad (f3Dig g) = true := by
  simp only [midRad, f3Dig, FracCodec.valid_cons]
  exact ⟨(g.ch.wd 8).isLt, (g.ch.wd 9).isLt, (g.ch.wd 10).isLt, (g.ch.wd 11).isLt, (g.ch.wd 12).isLt, (g.ch.wd 13).isLt, rfl⟩

theorem forall_fin15 {P : Fin 15 → Prop} : (∀ r, P r) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧
    P 13 ∧ P 14 := by
  refine ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ r
  fin_cases r <;> assumption

theorem lf_iff (a : BitVec 256) (c : Choice) : (dgChoice a).lf = c.lf ↔ ∀ r : Fin 15, dgRaw a / 2 ^ leafBit r.val % 2 ^ roundL r.val = (c.lf r).val := by
  rw [funext_iff]; exact forall_congr' fun r => Fin.ext_iff
theorem wd_iff (a : BitVec 256) (c : Choice) : (dgChoice a).wd = c.wd ↔ ∀ r : Fin 15, dgWord a r.val % roundN r.val = (c.wd r).val := by
  rw [funext_iff]; exact forall_congr' fun r => Fin.ext_iff

theorem decode_raw_iff (R v1 v3 : Nat) (g : GoodDigest) : decode rawRad R = rawDig g v1 v3 ↔
    R % 512 = g.pos.lf0.val ∧ R / 2 ^ 9 % 512 = g.pos.lf2.val ∧ R / 2 ^ 18 % 256 = v1 % 256 ∧ R / 2 ^ 26 % 4 = v3 % 4 ∧
      R / 2 ^ 28 % 64 = g.ch.u.val ∧ ∀ r : Fin 15, R / 2 ^ leafBit r.val % 2 ^ roundL r.val = (g.ch.lf r).val := by
  rw [forall_fin15]
  simp only [rawRad, rawDig, decode, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.reduceAdd, List.cons.injEq, and_true]
  exact Iff.rfl

theorem words_iff (a : BitVec 256) (g : GoodDigest) (v1 v3 : Nat) :
    (decode f1Rad (dgF1 a) = f1Dig g v1 v3 ∧ decode midRad (dgF2 a) = f2Dig g ∧ decode midRad (dgF3 a) = f3Dig g) ↔
      dgF1 a % 19 = v1 / 256 ∧ dgF1 a / 19 % 551 = v3 / 4 ∧ (dgChoice a).wd = g.ch.wd := by
  rw [wd_iff, forall_fin15]
  simp only [f1Rad, midRad, f1Dig, f2Dig, f3Dig, decode, Nat.div_div_eq_div_mul, List.cons.injEq, and_true]
  constructor
  · rintro ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6⟩, c1, c2, c3, c4, c5, c6⟩
    exact ⟨a1, a2, a3, a4, by simpa [dgWord, roundN] using b1, b2, b3, b4, b5, b6, by simpa [dgWord, roundN] using c1, c2, c3, c4, c5, c6, a5⟩
  · rintro ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, c1, c2, c3, c4, c5, c6, a5⟩
    exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨by simpa [dgWord, roundN] using b1, b2, b3, b4, b5, b6⟩, by simpa [dgWord, roundN] using c1, c2, c3, c4, c5, c6⟩

theorem dgV1_parts (a : BitVec 256) : dgRaw a / 2 ^ 18 % 256 = dgV1 a % 256 ∧ dgF1 a % 19 = dgV1 a / 256 := by unfold dgV1; omega
theorem dgV3_parts (a : BitVec 256) : dgRaw a / 2 ^ 26 % 4 = dgV3 a % 4 ∧ dgF1 a / 19 % 551 = dgV3 a / 4 := by unfold dgV3; omega

/-- What it means that an answer decodes to `g` with carry `t`. -/
theorem decodeHMsg_iff (a : BitVec 256) (g : GoodDigest) (t : Nat) : decodeHMsg a = some (g, t) ↔
    dgOK a ∧ dgGate a % HMSG_T = t ∧ pickLeaf 1 (dgV1 a) = g.pos.lf1.val ∧ pickLeaf 3 (dgV3 a) = g.pos.lf3.val ∧
      decode rawRad (dgRaw a) = rawDig g (dgV1 a) (dgV3 a) ∧ decode f1Rad (dgF1 a) = f1Dig g (dgV1 a) (dgV3 a) ∧
      decode midRad (dgF2 a) = f2Dig g ∧ decode midRad (dgF3 a) = f3Dig g := by
  have e1 := dgV1_parts a
  have e3 := dgV3_parts a
  rw [words_iff, decode_raw_iff, ← lf_iff]
  have hu : dgRaw a / 2 ^ 28 % 64 = g.ch.u.val ↔ (dgChoice a).u = g.ch.u := by rw [Fin.ext_iff]; exact Iff.rfl
  rw [hu]
  have hc : dgChoice a = g.ch ↔ (dgChoice a).u = g.ch.u ∧ (dgChoice a).lf = g.ch.lf ∧ (dgChoice a).wd = g.ch.wd := by
    cases dgChoice a; cases g.ch; simp only [Choice.mk.injEq]
  have hp : dgPos a = g.pos ↔ dgRaw a % 512 = g.pos.lf0.val ∧ pickLeaf 1 (dgV1 a) = g.pos.lf1.val ∧ dgRaw a / 2 ^ 9 % 512 = g.pos.lf2.val ∧
      pickLeaf 3 (dgV3 a) = g.pos.lf3.val := by
    unfold dgPos; cases g.pos; simp only [HTPos.mk.injEq, Fin.ext_iff]
  have hg : (⟨dgPos a, dgChoice a⟩ : GoodDigest) = g ↔ dgPos a = g.pos ∧ dgChoice a = g.ch := by cases g; simp only [GoodDigest.mk.injEq]
  unfold decodeHMsg
  by_cases h : dgOK a
  · rw [if_pos h, Option.some.injEq, Prod.mk.injEq, hg, hp, hc]
    simp only [h, e1, e3, true_and]
    tauto
  · rw [if_neg h]; simp only [h, false_and, reduceCtorEq]

/-! ### Digits below a quotient -/

theorem decode_add_mul : ∀ (rs : List Nat) (v q : Nat), decode rs (v + rs.prod * q) = decode rs v
  | [], _, _ => rfl
  | r :: rs, v, q => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [List.prod_cons, Nat.mul_assoc, decode, decode, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hr, decode_add_mul rs]

theorem encode_decode_mod {rs : List Nat} (h : 0 < rs.prod) (v : Nat) : encode rs (decode rs v) + rs.prod * (v / rs.prod) = v := by
  have e : decode rs v = decode rs (v % rs.prod) := by
    conv_lhs => rw [← Nat.mod_add_div v rs.prod]
    exact decode_add_mul _ _ _
  rw [e, FracCodec.encode_decode (Nat.mod_lt _ h), Nat.mod_add_div]

/-- A field built from digits and a quotient. -/
theorem field_spec {rs xs : List Nat} {Q q : Nat} (hv : valid rs xs = true) (hq : q < Q) :
    encode rs xs + rs.prod * q < Q * rs.prod ∧ decode rs (encode rs xs + rs.prod * q) = xs ∧ (encode rs xs + rs.prod * q) / rs.prod = q := by
  have hl := FracCodec.encode_lt hv
  refine ⟨?_, by rw [decode_add_mul, FracCodec.decode_encode hv], by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]⟩
  calc _ < rs.prod * (q + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hq

/-- A leaf of weight `lw l lf` is selected by that many numbers. -/
theorem card_pickLeaf {l lf : Nat} (h : lf < htN l) : ((Finset.range (lwTot l)).filter fun v => pickLeaf l v = lf).card = lw l lf := by
  unfold lwTot lw pickLeaf
  generalize htDeep l = D at *
  generalize htN l = N at *
  by_cases hd : D ≤ lf
  · rw [if_pos hd, show (Finset.range (5 * D + 6 * (N - D))).filter (fun v => (if v < 5 * D then v / 5 else D + (v - 5 * D) / 6) = lf) =
      Finset.Ico (5 * D + 6 * (lf - D)) (5 * D + 6 * (lf - D) + 6) from ?_, Nat.card_Ico]
    · omega
    · ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega
  · rw [if_neg hd, show (Finset.range (5 * D + 6 * (N - D))).filter (fun v => (if v < 5 * D then v / 5 else D + (v - 5 * D) / 6) = lf) =
      Finset.Ico (5 * lf) (5 * lf + 5) from ?_, Nat.card_Ico]
    · omega
    · ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega

/-! ### The answers of a digest, listed -/

/-- Number of an answer: `v1`, `v3`, `q2` and the quotient of the gate value. -/
def idxOf (a : BitVec 256) : Nat × Nat × Nat × Nat := (dgV1 a, dgV3 a, dgF2 a / HMSG_MID, dgGate a / HMSG_T)

/-- Answer number `(v1, v3, q2, k)` of digest `g` and carry `t`. -/
def ansOf (g : GoodDigest) (t : Nat) (x : Nat × Nat × Nat × Nat) : BitVec 256 :=
  mk (encode rawRad (rawDig g x.1 x.2.1)) (encode f1Rad (f1Dig g x.1 x.2.1) + f1Rad.prod * ((x.2.2.2 * HMSG_T + t) / HMSG_Q3))
    (encode midRad (f2Dig g) + midRad.prod * x.2.2.1) (encode midRad (f3Dig g) + midRad.prod * ((x.2.2.2 * HMSG_T + t) % HMSG_Q3))

/-- Numbers of the answers of a digest with leaves `a` and `b`, for any counts `Q` and `K`. Irreducible, and with variables for the
layers: Lean must not try to list it. -/
@[irreducible] def idxSetV (l m a b Q K : Nat) : Finset (Nat × Nat × Nat × Nat) :=
  ((Finset.range (lwTot l)).filter fun v => pickLeaf l v = a) ×ˢ ((Finset.range (lwTot m)).filter fun v => pickLeaf m v = b) ×ˢ
    Finset.range Q ×ˢ Finset.range K

theorem card_idxSetV {l m a b : Nat} (ha : a < htN l) (hb : b < htN m) (Q K : Nat) : (idxSetV l m a b Q K).card = lw l a * lw m b * (Q * K) := by
  rw [idxSetV, Finset.card_product, Finset.card_product, Finset.card_product, card_pickLeaf ha, card_pickLeaf hb,
    Finset.card_range, Finset.card_range, Nat.mul_assoc]

theorem mem_idxSetV (l m a b Q K v1 v3 q k : Nat) : (v1, v3, q, k) ∈ idxSetV l m a b Q K ↔
    (v1 < lwTot l ∧ pickLeaf l v1 = a) ∧ (v3 < lwTot m ∧ pickLeaf m v3 = b) ∧ q < Q ∧ k < K := by
  simp only [idxSetV, Finset.mem_product, Finset.mem_filter, Finset.mem_range]

abbrev idxSet (g : GoodDigest) : Finset (Nat × Nat × Nat × Nat) := idxSetV 1 3 g.pos.lf1.val g.pos.lf3.val HMSG_Q2 HMSG_K

theorem card_idxSet (g : GoodDigest) : (idxSet g).card = g.pos.slot * HMSG_MULT := card_idxSetV g.pos.lf1.isLt g.pos.lf3.isLt _ _

theorem carry_parts {T t : Nat} (k : Nat) (h : t < T) : (k * T + t) / T = k ∧ (k * T + t) % T = t := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; exact ⟨rfl, rfl⟩
theorem KT_le : HMSG_K * HMSG_T ≤ HMSG_Q1 * HMSG_Q3 := Nat.div_mul_le_self _ _
theorem Q3_pos : 0 < HMSG_Q3 := by decide +kernel

/-- Digits and quotients of answer `x`. -/
theorem ansOf_spec (g : GoodDigest) {t : Nat} (ht : t < HMSG_T) {x : Nat × Nat × Nat × Nat} (hx : x ∈ idxSet g) :
    decodeHMsg (ansOf g t x) = some (g, t) ∧ idxOf (ansOf g t x) = x := by
  obtain ⟨v1, v3, q2, k⟩ := x
  obtain ⟨⟨h1, p1⟩, ⟨h3, p3⟩, hq2, hk⟩ := (mem_idxSetV _ _ _ _ _ _ _ _ _ _).1 hx
  rw [lwTot_eq.1] at h1
  rw [lwTot_eq.2] at h3
  have hG : k * HMSG_T + t < HMSG_K * HMSG_T := calc
    _ < (k + 1) * HMSG_T := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left ht _
    _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hq1 : (k * HMSG_T + t) / HMSG_Q3 < HMSG_Q1 := (Nat.div_lt_iff_lt_mul Q3_pos).2 (lt_of_lt_of_le hG KT_le)
  have hq3 : (k * HMSG_T + t) % HMSG_Q3 < HMSG_Q3 := Nat.mod_lt _ Q3_pos
  have hG' : (k * HMSG_T + t) / HMSG_Q3 * HMSG_Q3 + (k * HMSG_T + t) % HMSG_Q3 = k * HMSG_T + t := Nat.div_add_mod' _ _
  have hT : (k * HMSG_T + t) / HMSG_T = k ∧ (k * HMSG_T + t) % HMSG_T = t := carry_parts k ht
  obtain ⟨a1, a2, a3⟩ := field_spec (valid_f1 g h1 h3) hq1
  obtain ⟨b1, b2, b3⟩ := field_spec (valid_f2 g) hq2
  obtain ⟨c1, c2, c3⟩ := field_spec (valid_f3 g) hq3
  have r1 := FracCodec.encode_lt (valid_raw g v1 v3)
  have r2 := FracCodec.decode_encode (valid_raw g v1 v3)
  obtain ⟨e0, e1, e2, e3⟩ : dgRaw (ansOf g t (v1, v3, q2, k)) = _ ∧ dgF1 (ansOf g t (v1, v3, q2, k)) = _ ∧
      dgF2 (ansOf g t (v1, v3, q2, k)) = _ ∧ dgF3 (ansOf g t (v1, v3, q2, k)) = _ :=
    fields_mk (by rwa [rads.1] at r1) (lt_trans a1 (by rw [rads.2.1]; exact hmsg_constants.2.1))
      (lt_trans b1 (by rw [rads.2.2]; exact hmsg_constants.2.2.1)) (lt_trans c1 (by rw [rads.2.2]; exact hmsg_constants.2.2.2))
  generalize ansOf g t (v1, v3, q2, k) = a at e0 e1 e2 e3 ⊢
  simp only at e0 e1 e2 e3
  rw [← e0] at r2
  rw [← e1] at a1 a2 a3
  rw [← e2] at b1 b2 b3
  rw [← e3] at c1 c2 c3
  rw [rads.2.1] at a1 a3
  rw [rads.2.2] at b1 b3 c1 c3
  have g1 : dgGate a = k * HMSG_T + t := by rw [dgGate, a3, c3, hG']
  have w1 := ((words_iff a g v1 v3).1 ⟨a2, b2, c2⟩)
  have w2 := (decode_raw_iff _ _ _ _).1 r2
  have v1e : dgV1 a = v1 := by rw [dgV1, w1.1, w2.2.2.1]; omega
  have v3e : dgV3 a = v3 := by rw [dgV3, w1.2.1, w2.2.2.2.1]; omega
  rw [decodeHMsg_iff, idxOf, v1e, v3e, b3, g1, hT.1, hT.2]
  exact ⟨⟨⟨a1, b1, c1, by rw [g1]; exact hG⟩, rfl, p1, p3, r2, a2, b2, c2⟩, rfl⟩

/-- Every answer that decodes to `(g, t)` is in the list. -/
theorem ansOf_idx {g : GoodDigest} {t : Nat} {a : BitVec 256} (h : decodeHMsg a = some (g, t)) :
    idxOf a ∈ idxSet g ∧ ansOf g t (idxOf a) = a := by
  unfold idxOf
  obtain ⟨⟨o1, o2, o3, o4⟩, rfl, p1, p3, d0, d1, d2, d3⟩ := (decodeHMsg_iff a g t).1 h
  have hM : 0 < HMSG_MID := by decide +kernel
  have hq3 : dgF3 a / HMSG_MID < HMSG_Q3 := (Nat.div_lt_iff_lt_mul hM).2 o3
  constructor
  · refine (mem_idxSetV _ _ _ _ _ _ _ _ _ _).2 ⟨⟨dgV1_lt a, p1⟩, ⟨dgV3_lt a, p3⟩, (Nat.div_lt_iff_lt_mul hM).2 o2, (Nat.div_lt_iff_lt_mul (by decide)).2 o4⟩
  · have e : dgGate a / HMSG_T * HMSG_T + dgGate a % HMSG_T = dgGate a := Nat.div_add_mod' _ _
    have e1 : dgGate a / HMSG_Q3 = dgF1 a / HMSG_BASE := by
      rw [dgGate, Nat.add_comm, Nat.add_mul_div_right _ _ Q3_pos, Nat.div_eq_of_lt hq3, Nat.zero_add]
    have e3 : dgGate a % HMSG_Q3 = dgF3 a / HMSG_MID := by
      rw [dgGate, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq3]
    have pB : 0 < f1Rad.prod := by decide +kernel
    have pM : 0 < midRad.prod := by decide +kernel
    simp only [ansOf]
    rw [e, e1, e3, ← d0, ← d1, ← d2, ← d3, FracCodec.encode_decode (by rw [rads.1]; exact (fields_lt a).1), ← rads.2.1, ← rads.2.2,
      encode_decode_mod pB, encode_decode_mod pM, encode_decode_mod pM, mk_fields]

end DigestCode

/-- Counting over a set that is given only by its members. -/
theorem card_of_mem {g : GoodDigest} {t : Nat} (ht : t < HMSG_T) {s : Finset (BitVec 256)} (hs : ∀ a, a ∈ s ↔ decodeHMsg a = some (g, t)) :
    s.card = (DigestCode.idxSet g).card :=
  Finset.card_bij' (fun a _ => DigestCode.idxOf a) (fun x _ => DigestCode.ansOf g t x)
    (fun a ha => (DigestCode.ansOf_idx ((hs a).1 ha)).1) (fun _ hx => (hs _).2 (DigestCode.ansOf_spec g ht hx).1)
    (fun a ha => (DigestCode.ansOf_idx ((hs a).1 ha)).2) (fun _ hx => (DigestCode.ansOf_spec g ht hx).2)

/-- Every digest and carry has `slot * HMSG_MULT` answers. -/
theorem card_decodeHMsg (g : GoodDigest) {t : Nat} (ht : t < HMSG_T) :
    (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some (g, t)).card = g.pos.slot * HMSG_MULT := by
  rw [card_of_mem ht fun a => ?_, DigestCode.card_idxSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ShrincsGolfCandidate.S2795
