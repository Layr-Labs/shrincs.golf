-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.Match.CodeWPlain
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.DigestProof

/-!
# Digest decoder for weighted middle words (`CodeWDig.lean`)

`SkelCodec` (digest) and `BudDig` with middle ranks below 255, for any widths: `Par` holds the numbers, `Par.OK` what the proofs need.
Word 0 of the answer is raw. Word `i` has `R i` raw bits below a field of `64 - R i` bits.
Raw bits: `lf0` (9), `lf2` (9), low part of `v1` (`T1`), low part of `v3` (`T3`), `u` (6), few-time leaves (46), initial ranks (9+9).
-/

namespace ShrincsGolfCandidate.CodeW.Dig

open ShrincsGolfCandidate.S2795 (FracCodec.encode_decode FracCodec.decode_encode FracCodec.encode_lt FracCodec.valid_cons)
open ShrincsGolfCandidate.S2795.FracCodec (decode encode valid)
open ShrincsGolfCandidate.S2795.DigestCode (decode_add_mul encode_decode_mod field_spec carry_parts forall_fin15)

/-! ### Numbers -/

/-- Raw bits of words 1 to 3; leaves and deep leaves of layers 1 and 3; `5 D + 6 (N - D) = 2^T * O`; carry range. -/
structure Par where
  (R1 R2 R3 N1 D1 N3 D3 T1 O1 T3 O3 T : Nat)

namespace Par
variable (p : Par)
abbrev W1 : Nat := 64 - p.R1
abbrev W2 : Nat := 64 - p.R2
abbrev W3 : Nat := 64 - p.R3
def BASE : Nat := p.O1 * p.O3 * 255
def MID : Nat := 255 ^ 6
def Q1 : Nat := 2 ^ p.W1 / p.BASE
def Q2 : Nat := 2 ^ p.W2 / MID
def Q3 : Nat := 2 ^ p.W3 / MID
def K : Nat := p.Q1 * p.Q3 / p.T
/-- Answers per digest, carry and unit of weight. -/
abbrev MULT : Nat := p.Q2 * p.K
abbrev Z1 : Nat := 5 * p.D1 + 6 * (p.N1 - p.D1)
abbrev Z3 : Nat := 5 * p.D3 + 6 * (p.N3 - p.D3)
abbrev Z : Nat := 2 ^ 18 * p.Z1 * p.Z3
/-- What the proofs need. -/
def OK : Prop := p.R1 ≤ 64 ∧ p.R2 ≤ 64 ∧ p.R3 ≤ 64 ∧ 64 + p.R1 + p.R2 + p.R3 = 18 + p.T1 + p.T3 + 70 ∧ p.Z1 = 2 ^ p.T1 * p.O1 ∧ p.Z3 = 2 ^ p.T3 * p.O3 ∧
  p.D1 < p.N1 ∧ p.D3 < p.N3 ∧ 0 < p.O1 ∧ 0 < p.O3 ∧ 0 < p.T ∧ 0 < p.Q3
instance : Decidable p.OK := by unfold OK; infer_instance
end Par

variable {p : Par}

/-! ### Positions -/

/-- Leaf chosen by `v`: deep leaves (below `D`) weigh 5, shallow ones 6. -/
def pick (D v : Nat) : Nat := if v < 5 * D then v / 5 else D + (v - 5 * D) / 6
def lw (D lf : Nat) : Nat := if D ≤ lf then 6 else 5
theorem pick_lt {D N v : Nat} (hv : v < 5 * D + 6 * (N - D)) (h : D < N) : pick D v < N := by unfold pick; split_ifs <;> omega

structure Pos (p : Par) where
  lf0 : Fin 512
  lf1 : Fin p.N1
  lf2 : Fin 512
  lf3 : Fin p.N3
  deriving DecidableEq

def posEquiv : Pos p ≃ Fin 512 × Fin p.N1 × Fin 512 × Fin p.N3 where
  toFun x := (x.lf0, x.lf1, x.lf2, x.lf3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Pos p) := Fintype.ofEquiv _ posEquiv.symm

def Pos.slot (x : Pos p) : Nat := lw p.D1 x.lf1.val * lw p.D3 x.lf3.val

/-- A decoded digest (`GoodDigest`). -/
structure Good (p : Par) where
  pos : Pos p
  ch : Choice
  deriving DecidableEq

/-! ### The decoder -/

def raw (p : Par) (a : BitVec 256) : Nat :=
  (a.extractLsb' 0 64).toNat + 2 ^ 64 * ((a.extractLsb' 64 p.R1).toNat + 2 ^ p.R1 * ((a.extractLsb' 128 p.R2).toNat + 2 ^ p.R2 * (a.extractLsb' 192 p.R3).toNat))
def f1 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (64 + p.R1) p.W1).toNat
def f2 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (128 + p.R2) p.W2).toNat
def f3 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (192 + p.R3) p.W3).toNat
def gate (p : Par) (a : BitVec 256) : Nat := f1 p a / p.BASE * p.Q3 + f3 p a / Par.MID
def ok (p : Par) (a : BitVec 256) : Prop := f1 p a < p.Q1 * p.BASE ∧ f2 p a < p.Q2 * Par.MID ∧ f3 p a < p.Q3 * Par.MID ∧ gate p a < p.K * p.T
instance (a : BitVec 256) : Decidable (ok p a) := by unfold ok; infer_instance

def v1 (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ 18 % 2 ^ p.T1 + 2 ^ p.T1 * (f1 p a % p.O1)
def v3 (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ (18 + p.T1) % 2 ^ p.T3 + 2 ^ p.T3 * (f1 p a / p.O1 % p.O3)
/-- The 70 raw bits of the few-time layer. -/
def fts (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ (18 + p.T1 + p.T3)
def leafBit (r : Nat) : Nat := if r < 2 then 6 + 4 * r else 14 + 3 * (r - 2)

/-- Word number, not yet reduced below `roundN r`. -/
def word (p : Par) (a : BitVec 256) (r : Nat) : Nat :=
  if r = 0 then fts p a / 2 ^ 52
  else if r = 1 then fts p a / 2 ^ 61
  else if r < 8 then f2 p a / 255 ^ (r - 2)
  else if r < 14 then f3 p a / 255 ^ (r - 8)
  else f1 p a / (p.O1 * p.O3)

def choice (p : Par) (a : BitVec 256) : Choice where
  u := Fin.ofNat 64 (fts p a)
  lf r := ⟨fts p a / 2 ^ leafBit r.val % 2 ^ roundL r.val, Nat.mod_lt _ (by positivity)⟩
  wd r := Fin.ofNat _ (word p a r.val)

theorem part_lt {r o x y : Nat} (hr : 0 < r) (ho : 0 < o) : x % r + r * (y % o) < r * o := by
  have h1 := Nat.mod_lt x hr
  have h2 : r * (y % o + 1) ≤ r * o := Nat.mul_le_mul_left _ (Nat.mod_lt y ho)
  rw [Nat.mul_succ] at h2; omega

theorem v1_lt (h : p.OK) (a : BitVec 256) : v1 p a < p.Z1 := by
  obtain ⟨-, -, -, -, z, -, -, -, o, -⟩ := h; rw [z]; exact part_lt (Nat.two_pow_pos _) o
theorem v3_lt (h : p.OK) (a : BitVec 256) : v3 p a < p.Z3 := by
  obtain ⟨-, -, -, -, -, z, -, -, -, o, -⟩ := h; rw [z]; exact part_lt (Nat.two_pow_pos _) o

def pos (h : p.OK) (a : BitVec 256) : Pos p where
  lf0 := ⟨raw p a % 512, Nat.mod_lt _ (by decide)⟩
  lf1 := ⟨pick p.D1 (v1 p a), pick_lt (v1_lt h a) h.2.2.2.2.2.2.1⟩
  lf2 := ⟨raw p a / 2 ^ 9 % 512, Nat.mod_lt _ (by decide)⟩
  lf3 := ⟨pick p.D3 (v3 p a), pick_lt (v3_lt h a) h.2.2.2.2.2.2.2.1⟩

/-- **The decoder**: digest and carry (`decodeHMsg`). -/
def dec (h : p.OK) (a : BitVec 256) : Option (Good p × Nat) := if ok p a then some (⟨pos h a, choice p a⟩, gate p a % p.T) else none
/-- With the carry that the path must have (`decodeHMsgTarget`). -/
def decT (h : p.OK) (tgt : Nat → Nat) (a : BitVec 256) : Option (Good p) :=
  match dec h a with
  | some (g, c) => if c = tgt g.pos.lf3.val then some g else none
  | none => none

/-! ### The pieces of a hash answer -/

def ansRad (p : Par) : List Nat := [2 ^ 64, 2 ^ p.R1, 2 ^ p.W1, 2 ^ p.R2, 2 ^ p.W2, 2 ^ p.R3, 2 ^ p.W3]
def rRad (p : Par) : List Nat := [2 ^ 64, 2 ^ p.R1, 2 ^ p.R2, 2 ^ p.R3]

theorem ansRad_prod (h : p.OK) : (ansRad p).prod = 2 ^ 256 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have e1 := Nat.add_sub_cancel' h1
  have e2 := Nat.add_sub_cancel' h2
  have e3 := Nat.add_sub_cancel' h3
  simp only [ansRad, List.prod_cons, List.prod_nil, Nat.mul_one, ← Nat.pow_add]
  exact congrArg (2 ^ ·) (by simp only [Par.W1, Par.W2, Par.W3]; omega)

theorem rRad_prod (h : p.OK) : (rRad p).prod = 2 ^ (18 + p.T1 + p.T3 + 70) := by
  rw [← h.2.2.2.1]
  simp only [rRad, List.prod_cons, List.prod_nil, Nat.mul_one, ← Nat.pow_add]
  exact congrArg (2 ^ ·) (by omega)

theorem decode_ans (h : p.OK) (a : BitVec 256) : decode (ansRad p) a.toNat = [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 p.R1).toNat, f1 p a,
    (a.extractLsb' 128 p.R2).toNat, f2 p a, (a.extractLsb' 192 p.R3).toNat, f3 p a] := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have e1 : 64 + p.R1 + p.W1 = 128 := by simp only [Par.W1]; omega
  have e2 : 128 + p.R2 + p.W2 = 192 := by simp only [Par.W2]; omega
  simp only [ansRad, f1, f2, f3, decode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, e1, e2,
    Nat.pow_zero, Nat.div_one]

/-- Hash answer with the given raw bits and fields. -/
def mk (p : Par) (R F1 F2 F3 : Nat) : BitVec 256 := BitVec.ofNat 256 (encode (ansRad p)
  [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ p.R1, F1, R / 2 ^ 64 / 2 ^ p.R1 % 2 ^ p.R2, F2, R / 2 ^ 64 / 2 ^ p.R1 / 2 ^ p.R2 % 2 ^ p.R3, F3])

theorem raw_enc (a : BitVec 256) : raw p a = encode (rRad p) [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 p.R1).toNat, (a.extractLsb' 128 p.R2).toNat, (a.extractLsb' 192 p.R3).toNat] := by
  simp only [raw, rRad, encode, Nat.mul_zero, Nat.add_zero]

theorem raw_valid (a : BitVec 256) : valid (rRad p) [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 p.R1).toNat, (a.extractLsb' 128 p.R2).toNat, (a.extractLsb' 192 p.R3).toNat] = true := by
  simp only [rRad, FracCodec.valid_cons]
  exact ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, rfl⟩

theorem raw_lt (h : p.OK) (a : BitVec 256) : raw p a < 2 ^ (18 + p.T1 + p.T3 + 70) := by
  rw [raw_enc, ← rRad_prod h]; exact FracCodec.encode_lt (raw_valid a)

theorem mk_fields (h : p.OK) (a : BitVec 256) : mk p (raw p a) (f1 p a) (f2 p a) (f3 p a) = a := by
  have d := FracCodec.decode_encode (raw_valid (p := p) a)
  rw [← raw_enc] at d
  simp only [rRad, decode, List.cons.injEq, and_true] at d
  obtain ⟨d0, d1, d2, d3⟩ := d
  rw [mk, d0, d1, d2, d3, ← decode_ans h, FracCodec.encode_decode (by rw [ansRad_prod h]; exact a.isLt)]
  exact BitVec.ofNat_toNat _ _

theorem fields_mk (h : p.OK) {R F1 F2 F3 : Nat} (hR : R < 2 ^ (18 + p.T1 + p.T3 + 70)) (h1 : F1 < 2 ^ p.W1) (h2 : F2 < 2 ^ p.W2) (h3 : F3 < 2 ^ p.W3) :
    raw p (mk p R F1 F2 F3) = R ∧ f1 p (mk p R F1 F2 F3) = F1 ∧ f2 p (mk p R F1 F2 F3) = F2 ∧ f3 p (mk p R F1 F2 F3) = F3 := by
  have hv : valid (ansRad p) [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ p.R1, F1, R / 2 ^ 64 / 2 ^ p.R1 % 2 ^ p.R2, F2, R / 2 ^ 64 / 2 ^ p.R1 / 2 ^ p.R2 % 2 ^ p.R3, F3] = true := by
    simp only [ansRad, FracCodec.valid_cons]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (Nat.two_pow_pos _), h1, Nat.mod_lt _ (Nat.two_pow_pos _), h2, Nat.mod_lt _ (Nat.two_pow_pos _), h3, rfl⟩
  have e : (mk p R F1 F2 F3).toNat = encode (ansRad p)
      [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ p.R1, F1, R / 2 ^ 64 / 2 ^ p.R1 % 2 ^ p.R2, F2, R / 2 ^ 64 / 2 ^ p.R1 / 2 ^ p.R2 % 2 ^ p.R3, F3] := by
    rw [mk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := FracCodec.encode_lt hv
    rwa [ansRad_prod h] at this
  have d := decode_ans h (mk p R F1 F2 F3)
  rw [e, FracCodec.decode_encode hv] at d
  simp only [List.cons.injEq, and_true] at d
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := d
  refine ⟨?_, d2.symm, d4.symm, d6.symm⟩
  rw [raw_enc, ← d0, ← d1, ← d3, ← d5]
  exact FracCodec.encode_decode (rs := rRad p) (by rw [rRad_prod h]; exact hR)

/-! ### Digits -/

def rawRad (p : Par) : List Nat := [2 ^ 9, 2 ^ 9, 2 ^ p.T1, 2 ^ p.T3, 2 ^ 6, 2 ^ 4, 2 ^ 4, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 2, 2 ^ 9, 2 ^ 9]
def f1Rad (p : Par) : List Nat := [p.O1, p.O3, 255]
def midRad : List Nat := [255, 255, 255, 255, 255, 255]

/-- With variables: the kernel must not multiply by literals here. -/
theorem prod4 (a b c d : Nat) (l : List Nat) : (a :: b :: c :: d :: l).prod = a * (b * (c * (d * l.prod))) := by simp only [List.prod_cons]
theorem prod5 (a b c d e : Nat) : [a, b, c, d, e].prod = a * b * c * d * e := by simp only [List.prod_cons, List.prod_nil, mul_one, mul_assoc]
theorem pow5 (a b c d e n : Nat) (h : a + (b + (c + (d + e))) = n) : 2 ^ a * (2 ^ b * (2 ^ c * (2 ^ d * 2 ^ e))) = 2 ^ n := by rw [← h, pow_add, pow_add, pow_add, pow_add]
theorem ftsRad_prod : [2 ^ 6, 2 ^ 4, 2 ^ 4, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 2, 2 ^ 9, 2 ^ 9].prod = 2 ^ 70 := by decide +kernel
theorem rawRad_prod : (rawRad p).prod = 2 ^ (18 + p.T1 + p.T3 + 70) := by
  rw [rawRad, prod4, ftsRad_prod]; exact pow5 _ _ _ _ _ _ (by omega)
theorem f1Rad_prod : (f1Rad p).prod = p.BASE := by simp [f1Rad, Par.BASE, mul_assoc]
theorem midRad_prod : midRad.prod = Par.MID := by decide +kernel
theorem BASE_pos (h : p.OK) : 0 < p.BASE := by
  obtain ⟨-, -, -, -, -, -, -, -, o1, o3, -⟩ := h; simp only [Par.BASE]; positivity

def rawDig (g : Good p) (x1 x3 : Nat) : List Nat :=
  [g.pos.lf0.val, g.pos.lf2.val, x1 % 2 ^ p.T1, x3 % 2 ^ p.T3, g.ch.u.val, (g.ch.lf 0).val, (g.ch.lf 1).val, (g.ch.lf 2).val, (g.ch.lf 3).val,
   (g.ch.lf 4).val, (g.ch.lf 5).val, (g.ch.lf 6).val, (g.ch.lf 7).val, (g.ch.lf 8).val, (g.ch.lf 9).val, (g.ch.lf 10).val,
   (g.ch.lf 11).val, (g.ch.lf 12).val, (g.ch.lf 13).val, (g.ch.lf 14).val, (g.ch.wd 0).val, (g.ch.wd 1).val]
def f1Dig (g : Good p) (x1 x3 : Nat) : List Nat := [x1 / 2 ^ p.T1, x3 / 2 ^ p.T3, (g.ch.wd 14).val]
def f2Dig (g : Good p) : List Nat := [(g.ch.wd 2).val, (g.ch.wd 3).val, (g.ch.wd 4).val, (g.ch.wd 5).val, (g.ch.wd 6).val, (g.ch.wd 7).val]
def f3Dig (g : Good p) : List Nat := [(g.ch.wd 8).val, (g.ch.wd 9).val, (g.ch.wd 10).val, (g.ch.wd 11).val, (g.ch.wd 12).val, (g.ch.wd 13).val]

theorem valid_raw (g : Good p) (x1 x3 : Nat) : valid (rawRad p) (rawDig g x1 x3) = true := by
  simp only [rawRad, rawDig, FracCodec.valid_cons]
  exact ⟨g.pos.lf0.isLt, g.pos.lf2.isLt, Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _), g.ch.u.isLt, (g.ch.lf 0).isLt, (g.ch.lf 1).isLt,
    (g.ch.lf 2).isLt, (g.ch.lf 3).isLt, (g.ch.lf 4).isLt, (g.ch.lf 5).isLt, (g.ch.lf 6).isLt, (g.ch.lf 7).isLt, (g.ch.lf 8).isLt,
    (g.ch.lf 9).isLt, (g.ch.lf 10).isLt, (g.ch.lf 11).isLt, (g.ch.lf 12).isLt, (g.ch.lf 13).isLt, (g.ch.lf 14).isLt, (g.ch.wd 0).isLt, (g.ch.wd 1).isLt, rfl⟩
theorem valid_f1 (h : p.OK) (g : Good p) {x1 x3 : Nat} (h1 : x1 < p.Z1) (h3 : x3 < p.Z3) : valid (f1Rad p) (f1Dig g x1 x3) = true := by
  simp only [f1Rad, f1Dig, FracCodec.valid_cons]
  rw [h.2.2.2.2.1] at h1
  rw [h.2.2.2.2.2.1] at h3
  exact ⟨Nat.div_lt_of_lt_mul h1, Nat.div_lt_of_lt_mul h3, (g.ch.wd 14).isLt, rfl⟩
theorem valid_f2 (g : Good p) : valid midRad (f2Dig g) = true := by
  simp only [midRad, f2Dig, FracCodec.valid_cons]
  exact ⟨(g.ch.wd 2).isLt, (g.ch.wd 3).isLt, (g.ch.wd 4).isLt, (g.ch.wd 5).isLt, (g.ch.wd 6).isLt, (g.ch.wd 7).isLt, rfl⟩
theorem valid_f3 (g : Good p) : valid midRad (f3Dig g) = true := by
  simp only [midRad, f3Dig, FracCodec.valid_cons]
  exact ⟨(g.ch.wd 8).isLt, (g.ch.wd 9).isLt, (g.ch.wd 10).isLt, (g.ch.wd 11).isLt, (g.ch.wd 12).isLt, (g.ch.wd 13).isLt, rfl⟩

theorem lf_iff (a : BitVec 256) (c : Choice) : (choice p a).lf = c.lf ↔ ∀ r : Fin 15, fts p a / 2 ^ leafBit r.val % 2 ^ roundL r.val = (c.lf r).val := by
  rw [funext_iff]; exact forall_congr' fun r => Fin.ext_iff
theorem wd_iff (a : BitVec 256) (c : Choice) : (choice p a).wd = c.wd ↔ ∀ r : Fin 15, word p a r.val % roundN r.val = (c.wd r).val := by
  rw [funext_iff]; exact forall_congr' fun r => Fin.ext_iff

theorem decode_raw_iff (R x1 x3 : Nat) (g : Good p) : decode (rawRad p) R = rawDig g x1 x3 ↔
    R % 512 = g.pos.lf0.val ∧ R / 2 ^ 9 % 512 = g.pos.lf2.val ∧ R / 2 ^ 18 % 2 ^ p.T1 = x1 % 2 ^ p.T1 ∧ R / 2 ^ (18 + p.T1) % 2 ^ p.T3 = x3 % 2 ^ p.T3 ∧
      R / 2 ^ (18 + p.T1 + p.T3) % 64 = g.ch.u.val ∧ (∀ r : Fin 15, R / 2 ^ (18 + p.T1 + p.T3) / 2 ^ leafBit r.val % 2 ^ roundL r.val = (g.ch.lf r).val) ∧
      R / 2 ^ (18 + p.T1 + p.T3) / 2^52 % 512 = (g.ch.wd 0).val ∧ R / 2 ^ (18 + p.T1 + p.T3) / 2^61 % 512 = (g.ch.wd 1).val := by
  have e2 : R / 2 ^ 9 / 2 ^ 9 = R / 2 ^ 18 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have e3 : R / 2 ^ 18 / 2 ^ p.T1 = R / 2 ^ (18 + p.T1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have e4 : R / 2 ^ (18 + p.T1) / 2 ^ p.T3 = R / 2 ^ (18 + p.T1 + p.T3) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [forall_fin15]
  simp only [rawRad, rawDig, decode, e2, e3, e4]
  generalize R / 2 ^ (18 + p.T1 + p.T3) = X
  simp only [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.reduceAdd, List.cons.injEq, and_true, and_assoc]
  exact Iff.rfl

theorem words_iff (a : BitVec 256) (g : Good p) (x1 x3 : Nat) :
    (decode (f1Rad p) (f1 p a) = f1Dig g x1 x3 ∧ decode midRad (f2 p a) = f2Dig g ∧ decode midRad (f3 p a) = f3Dig g) ↔
      f1 p a % p.O1 = x1 / 2 ^ p.T1 ∧ f1 p a / p.O1 % p.O3 = x3 / 2 ^ p.T3 ∧
        ∀ r : Fin 15, 2 ≤ r.val → word p a r.val % roundN r = (g.ch.wd r).val := by
  rw [forall_fin15]
  simp only [f1Rad, midRad, f1Dig, f2Dig, f3Dig, decode, Nat.div_div_eq_div_mul, List.cons.injEq, and_true]
  norm_num [word, roundN]
  tauto

theorem wd_parts (a : BitVec 256) (g : Good p) :
    (choice p a).wd = g.ch.wd ↔
    fts p a / 2^52 % 512 = (g.ch.wd 0).val ∧ fts p a / 2^61 % 512 = (g.ch.wd 1).val ∧
    ∀ r : Fin 15, 2 ≤ r.val → word p a r.val % roundN r = (g.ch.wd r).val := by
  rw [wd_iff]
  constructor
  · intro h; exact ⟨h 0, h 1, fun i _ => h i⟩
  · rintro ⟨h0,h1,h⟩ i
    by_cases hi : 2 ≤ i.val
    · exact h i hi
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h0
      · exact h1

theorem parts {r x y : Nat} (hr : 0 < r) : (x % r + r * y) % r = x % r ∧ (x % r + r * y) / r = y := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt (Nat.mod_lt _ hr), Nat.zero_add]; exact ⟨rfl, rfl⟩
theorem v1_parts (a : BitVec 256) : raw p a / 2 ^ 18 % 2 ^ p.T1 = v1 p a % 2 ^ p.T1 ∧ f1 p a % p.O1 = v1 p a / 2 ^ p.T1 :=
  ⟨(parts (Nat.two_pow_pos _)).1.symm, (parts (Nat.two_pow_pos _)).2.symm⟩
theorem v3_parts (a : BitVec 256) : raw p a / 2 ^ (18 + p.T1) % 2 ^ p.T3 = v3 p a % 2 ^ p.T3 ∧ f1 p a / p.O1 % p.O3 = v3 p a / 2 ^ p.T3 :=
  ⟨(parts (Nat.two_pow_pos _)).1.symm, (parts (Nat.two_pow_pos _)).2.symm⟩

/-- What it means that an answer decodes to `g` with carry `t`. -/
theorem dec_iff (h : p.OK) (a : BitVec 256) (g : Good p) (t : Nat) : dec h a = some (g, t) ↔
    ok p a ∧ gate p a % p.T = t ∧ pick p.D1 (v1 p a) = g.pos.lf1.val ∧ pick p.D3 (v3 p a) = g.pos.lf3.val ∧
      decode (rawRad p) (raw p a) = rawDig g (v1 p a) (v3 p a) ∧ decode (f1Rad p) (f1 p a) = f1Dig g (v1 p a) (v3 p a) ∧
      decode midRad (f2 p a) = f2Dig g ∧ decode midRad (f3 p a) = f3Dig g := by
  have e1 := v1_parts (p := p) a
  have e3 := v3_parts (p := p) a
  have hl := lf_iff (p := p) a g.ch
  unfold fts at hl
  rw [words_iff, decode_raw_iff, ← hl]
  have hu : raw p a / 2 ^ (18 + p.T1 + p.T3) % 64 = g.ch.u.val ↔ (choice p a).u = g.ch.u := by rw [Fin.ext_iff]; exact Iff.rfl
  rw [hu]
  have hc : choice p a = g.ch ↔ (choice p a).u = g.ch.u ∧ (choice p a).lf = g.ch.lf ∧
        (choice p a).wd = g.ch.wd := by
    cases choice p a; cases g.ch; simp only [Choice.mk.injEq]
  have hp : pos h a = g.pos ↔ raw p a % 512 = g.pos.lf0.val ∧ pick p.D1 (v1 p a) = g.pos.lf1.val ∧ raw p a / 2 ^ 9 % 512 = g.pos.lf2.val ∧
      pick p.D3 (v3 p a) = g.pos.lf3.val := by
    unfold pos; cases g.pos; simp only [Pos.mk.injEq, Fin.ext_iff]
  have hg : (⟨pos h a, choice p a⟩ : Good p) = g ↔ pos h a = g.pos ∧ choice p a = g.ch := by cases g; simp only [Good.mk.injEq]
  unfold dec
  by_cases hk : ok p a
  · rw [if_pos hk, Option.some.injEq, Prod.mk.injEq, hg, hp, hc, wd_parts, fts]
    simp only [hk, e1, e3, true_and]
    tauto
  · rw [if_neg hk]; simp only [hk, false_and, reduceCtorEq]

/-- A leaf of weight `lw D lf` is selected by that many numbers. -/
theorem card_pick {D N lf : Nat} (h : lf < N) : ((Finset.range (5 * D + 6 * (N - D))).filter fun v => pick D v = lf).card = lw D lf := by
  unfold lw pick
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

/-- Number of an answer: `v1`, `v3`, quotient of `f2`, quotient of the gate value. -/
def idxOf (p : Par) (a : BitVec 256) : Nat × Nat × Nat × Nat := (v1 p a, v3 p a, f2 p a / Par.MID, gate p a / p.T)

def ansOf (g : Good p) (t : Nat) (x : Nat × Nat × Nat × Nat) : BitVec 256 :=
  mk p (encode (rawRad p) (rawDig g x.1 x.2.1)) (encode (f1Rad p) (f1Dig g x.1 x.2.1) + (f1Rad p).prod * ((x.2.2.2 * p.T + t) / p.Q3))
    (encode midRad (f2Dig g) + midRad.prod * x.2.2.1) (encode midRad (f3Dig g) + midRad.prod * ((x.2.2.2 * p.T + t) % p.Q3))

/-- Irreducible: Lean must not try to list it. -/
@[irreducible] def idxSet (g : Good p) : Finset (Nat × Nat × Nat × Nat) :=
  ((Finset.range p.Z1).filter fun v => pick p.D1 v = g.pos.lf1.val) ×ˢ ((Finset.range p.Z3).filter fun v => pick p.D3 v = g.pos.lf3.val) ×ˢ
    Finset.range p.Q2 ×ˢ Finset.range p.K

theorem card_idxSet (g : Good p) : (idxSet g).card = g.pos.slot * p.MULT := by
  rw [idxSet, Finset.card_product, Finset.card_product, Finset.card_product, card_pick g.pos.lf1.isLt, card_pick g.pos.lf3.isLt,
    Finset.card_range, Finset.card_range, ← Nat.mul_assoc, Pos.slot]

theorem mem_idxSet (g : Good p) (x1 x3 q k : Nat) : (x1, x3, q, k) ∈ idxSet g ↔
    (x1 < p.Z1 ∧ pick p.D1 x1 = g.pos.lf1.val) ∧ (x3 < p.Z3 ∧ pick p.D3 x3 = g.pos.lf3.val) ∧ q < p.Q2 ∧ k < p.K := by
  simp only [idxSet, Finset.mem_product, Finset.mem_filter, Finset.mem_range]

theorem KT_le : p.K * p.T ≤ p.Q1 * p.Q3 := Nat.div_mul_le_self _ _

/-- Digits and quotients of answer `x`. -/
theorem ansOf_spec (h : p.OK) (g : Good p) {t : Nat} (ht : t < p.T) {x : Nat × Nat × Nat × Nat} (hx : x ∈ idxSet g) :
    dec h (ansOf g t x) = some (g, t) ∧ idxOf p (ansOf g t x) = x := by
  obtain ⟨x1, x3, q2, k⟩ := x
  obtain ⟨⟨h1, p1⟩, ⟨h3, p3⟩, hq2, hk⟩ := (mem_idxSet _ _ _ _ _).1 hx
  have Q3p : 0 < p.Q3 := h.2.2.2.2.2.2.2.2.2.2.2
  have hG : k * p.T + t < p.K * p.T := calc
    _ < (k + 1) * p.T := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left ht _
    _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hq1 : (k * p.T + t) / p.Q3 < p.Q1 := (Nat.div_lt_iff_lt_mul Q3p).2 (lt_of_lt_of_le hG KT_le)
  have hq3 : (k * p.T + t) % p.Q3 < p.Q3 := Nat.mod_lt _ Q3p
  have hG' : (k * p.T + t) / p.Q3 * p.Q3 + (k * p.T + t) % p.Q3 = k * p.T + t := Nat.div_add_mod' _ _
  have hT : (k * p.T + t) / p.T = k ∧ (k * p.T + t) % p.T = t := carry_parts k ht
  obtain ⟨a1, a2, a3⟩ := field_spec (valid_f1 h g h1 h3) hq1
  obtain ⟨b1, b2, b3⟩ := field_spec (valid_f2 g) hq2
  obtain ⟨c1, c2, c3⟩ := field_spec (valid_f3 g) hq3
  have r1 := FracCodec.encode_lt (valid_raw g x1 x3)
  have r2 := FracCodec.decode_encode (valid_raw g x1 x3)
  obtain ⟨e0, e1, e2, e3⟩ : raw p (ansOf g t (x1, x3, q2, k)) = _ ∧ f1 p (ansOf g t (x1, x3, q2, k)) = _ ∧
      f2 p (ansOf g t (x1, x3, q2, k)) = _ ∧ f3 p (ansOf g t (x1, x3, q2, k)) = _ :=
    fields_mk h (by rwa [rawRad_prod] at r1) (lt_of_lt_of_le a1 (by rw [f1Rad_prod]; exact Nat.div_mul_le_self _ _))
      (lt_of_lt_of_le b1 (by rw [midRad_prod]; exact Nat.div_mul_le_self _ _)) (lt_of_lt_of_le c1 (by rw [midRad_prod]; exact Nat.div_mul_le_self _ _))
  generalize ansOf g t (x1, x3, q2, k) = a at e0 e1 e2 e3 ⊢
  simp only at e0 e1 e2 e3
  rw [← e0] at r2
  rw [← e1] at a1 a2 a3
  rw [← e2] at b1 b2 b3
  rw [← e3] at c1 c2 c3
  rw [f1Rad_prod] at a1 a3
  rw [midRad_prod] at b1 b3 c1 c3
  have g1 : gate p a = k * p.T + t := by rw [gate, a3, c3, hG']
  have w1 := (words_iff a g x1 x3).1 ⟨a2, b2, c2⟩
  have w2 := (decode_raw_iff _ _ _ _).1 r2
  have v1e : v1 p a = x1 := by rw [v1, w1.1, w2.2.2.1]; exact Nat.mod_add_div _ _
  have v3e : v3 p a = x3 := by rw [v3, w1.2.1, w2.2.2.2.1]; exact Nat.mod_add_div _ _
  rw [dec_iff, idxOf, v1e, v3e, b3, g1, hT.1, hT.2]
  exact ⟨⟨⟨a1, b1, c1, by rw [g1]; exact hG⟩, rfl, p1, p3, r2, a2, b2, c2⟩, rfl⟩

/-- Every answer that decodes to `(g, t)` is in the list. -/
theorem ansOf_idx (h : p.OK) {g : Good p} {t : Nat} {a : BitVec 256} (hd : dec h a = some (g, t)) : idxOf p a ∈ idxSet g ∧ ansOf g t (idxOf p a) = a := by
  unfold idxOf
  obtain ⟨⟨o1, o2, o3, o4⟩, rfl, p1, p3, d0, d1, d2, d3⟩ := (dec_iff h a g t).1 hd
  have Q3p : 0 < p.Q3 := h.2.2.2.2.2.2.2.2.2.2.2
  have Tp : 0 < p.T := h.2.2.2.2.2.2.2.2.2.2.1
  have hM : 0 < Par.MID := by decide +kernel
  have hq3 : f3 p a / Par.MID < p.Q3 := (Nat.div_lt_iff_lt_mul hM).2 o3
  constructor
  · exact (mem_idxSet _ _ _ _ _).2 ⟨⟨v1_lt h a, p1⟩, ⟨v3_lt h a, p3⟩, (Nat.div_lt_iff_lt_mul hM).2 o2, (Nat.div_lt_iff_lt_mul Tp).2 o4⟩
  · have e : gate p a / p.T * p.T + gate p a % p.T = gate p a := Nat.div_add_mod' _ _
    have e1 : gate p a / p.Q3 = f1 p a / p.BASE := by
      rw [gate, Nat.add_comm, Nat.add_mul_div_right _ _ Q3p, Nat.div_eq_of_lt hq3, Nat.zero_add]
    have e3 : gate p a % p.Q3 = f3 p a / Par.MID := by
      rw [gate, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq3]
    have pB : 0 < (f1Rad p).prod := by rw [f1Rad_prod]; exact BASE_pos h
    have pM : 0 < midRad.prod := by decide +kernel
    simp only [ansOf]
    rw [e, e1, e3, ← d0, ← d1, ← d2, ← d3, FracCodec.encode_decode (by rw [rawRad_prod]; exact raw_lt h a), ← f1Rad_prod, ← midRad_prod,
      encode_decode_mod pB, encode_decode_mod pM, encode_decode_mod pM, mk_fields h]

theorem card_of_mem (h : p.OK) {g : Good p} {t : Nat} (ht : t < p.T) {s : Finset (BitVec 256)} (hs : ∀ a, a ∈ s ↔ dec h a = some (g, t)) : s.card = (idxSet g).card :=
  Finset.card_bij' (fun a _ => idxOf p a) (fun x _ => ansOf g t x)
    (fun a ha => (ansOf_idx h ((hs a).1 ha)).1) (fun _ hx => (hs _).2 (ansOf_spec h g ht hx).1)
    (fun a ha => (ansOf_idx h ((hs a).1 ha)).2) (fun _ hx => (ansOf_spec h g ht hx).2)

/-- **Every digest and carry has `slot * MULT` answers.** -/
theorem card_dec (h : p.OK) (g : Good p) {t : Nat} (ht : t < p.T) : (Finset.univ.filter fun a : BitVec 256 => dec h a = some (g, t)).card = g.pos.slot * p.MULT := by
  rw [card_of_mem h ht fun a => ?_, card_idxSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### From a rank to a word -/

/-- Unweighted word lists for rounds 0, 1, 2..13, and 14. -/
def plain0 : List (List Nat) := cwList [4, 6, 8, 8] 8
def plain1 : List (List Nat) := cwList [6, 6, 7, 5] 9
def plain : List (List Nat) := cwList [8, 8, 6] 9
def plain14 : List (List Nat) := plainWords 14
/-- **The lookup tables of the program**: plain word indices for rounds 0, 1, 2..13, 14. -/
def r0Tab : List Nat := (List.range 141).flatMap fun i => List.replicate (wt0.getD i 0) i
def r1Tab : List Nat := (List.range 176).flatMap fun i => List.replicate (wt1.getD i 0) i
def midTab : List Nat := (List.range 47).flatMap fun i => List.replicate (wtM.getD i 0) i
def r14Tab : List Nat := (List.range (plainN 14)).flatMap fun i => List.replicate (wt14.getD i 0) i
/-- Word number that `unrank_cw` gets. -/
def plainNo (r k : Nat) : Nat :=
  if r = 0 then r0Tab.getD k 0
  else if r = 1 then r1Tab.getD k 0
  else if r < 14 then midTab.getD k 0
  else r14Tab.getD k 0

/-- Table lookup by a plain index commutes with weighted expansion.
This avoids repeated evaluation of long lists at every individual rank. -/
def rankIndices (n : Nat) (wt : List Nat) : List Nat :=
  (List.range n).flatMap fun i => List.replicate (wt.getD i 0) i

private theorem rankIndices_spec {n m : Nat} {ws : List (List Nat)} {wt : List Nat}
    (hn : ws.length = n) (hw : wt.length = n)
    (hm : ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1).length = m) :
    (rankIndices n wt).length = m ∧ (∀ k < m, (rankIndices n wt).getD k 0 < n) ∧
    ∀ k < m, ws.getD ((rankIndices n wt).getD k 0) [] =
      ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1).getD k [] := by
  have ez : ws.zip wt = (List.range n).map fun i => (ws.getD i [], wt.getD i 0) := by
    refine List.ext_getElem (by simp [hn,hw]) fun i h1 h2 => ?_
    have hi : i < n := by simpa [hn,hw] using h1
    rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi.trans_eq hn.symm),
      List.getElem?_eq_getElem (hi.trans_eq hw.symm), Option.getD_some]
  have e : ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1) =
      (rankIndices n wt).map fun i => ws.getD i [] := by
    rw [ez, List.flatMap_map, rankIndices, List.map_flatMap]
    simp only [List.map_replicate]
  rw [e, List.length_map] at hm
  refine ⟨hm, fun k hk => ?_, fun k hk => ?_⟩
  · have h := List.getElem_mem (l := rankIndices n wt) (hk.trans_eq hm.symm)
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hk.trans_eq hm.symm),
      Option.getD_some, (List.mem_replicate.mp he).2] using
        (show (rankIndices n wt)[k] < n from ((List.mem_replicate.mp he).2.trans_lt (List.mem_range.mp hi)))
  · rw [e]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hk.trans_eq hm.symm), Option.getD_some, Option.map_some]

theorem r0Tab_spec : r0Tab.length = 512 ∧ plain0.length = 141 ∧ (∀ k < 512, r0Tab.getD k 0 < 141) ∧ plain0 = plainWords 0 := by
  have h := rankIndices_spec (wt := wt0) (plainWords_length 0 (by decide)) (by decide +kernel)
    (words_length 0 (by decide))
  exact ⟨h.1, plainWords_length 0 (by decide), h.2.1, rfl⟩
theorem plain0_digits : ∀ k < 512, plain0.getD (r0Tab.getD k 0) [] = digitsOf 0 k :=
  (rankIndices_spec (wt := wt0) (plainWords_length 0 (by decide)) (by decide +kernel)
    (words_length 0 (by decide))).2.2

theorem r1Tab_spec : r1Tab.length = 512 ∧ plain1.length = 176 ∧ (∀ k < 512, r1Tab.getD k 0 < 176) ∧ plain1 = plainWords 1 := by
  have h := rankIndices_spec (wt := wt1) (plainWords_length 1 (by decide)) (by decide +kernel)
    (words_length 1 (by decide))
  exact ⟨h.1, plainWords_length 1 (by decide), h.2.1, rfl⟩
theorem plain1_digits : ∀ k < 512, plain1.getD (r1Tab.getD k 0) [] = digitsOf 1 k :=
  (rankIndices_spec (wt := wt1) (plainWords_length 1 (by decide)) (by decide +kernel)
    (words_length 1 (by decide))).2.2

theorem midTab_spec : midTab.length = 255 ∧ plain.length = 47 ∧ (∀ k < 255, midTab.getD k 0 < 47) ∧ plain = plainWords 2 := by
  have h := rankIndices_spec (wt := wtM) (plainWords_length 2 (by decide)) (by decide +kernel)
    (words_length 2 (by decide))
  exact ⟨h.1, plainWords_length 2 (by decide), h.2.1, rfl⟩
theorem plain_digits : ∀ k < 255, plain.getD (midTab.getD k 0) [] = digitsOf 2 k :=
  (rankIndices_spec (wt := wtM) (plainWords_length 2 (by decide)) (by decide +kernel)
    (words_length 2 (by decide))).2.2

theorem r14Tab_spec : r14Tab.length = 255 ∧ plain14.length = plainN 14 ∧ (∀ k < 255, r14Tab.getD k 0 < plainN 14) ∧ plain14 = plainWords 14 := by
  have h := rankIndices_spec (wt := wt14) (plainWords_length 14 (by decide)) (by decide +kernel)
    (words_length 14 (by decide))
  exact ⟨h.1, plainWords_length 14 (by decide), h.2.1, rfl⟩
theorem plain14_digits : ∀ k < 255, plain14.getD (r14Tab.getD k 0) [] = digitsOf 14 k :=
  (rankIndices_spec (wt := wt14) (plainWords_length 14 (by decide)) (by decide +kernel)
    (words_length 14 (by decide))).2.2

theorem mid_round {r : Nat} (h : 2 ≤ r ∧ r < 14) : words r = words 2 ∧ plainWords r = plainWords 2 ∧ roundN r = 255 ∧ plainN r = 47 := by
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
/-- **Rank to word**: digits of rank `k` are those of the old word `plainNo r k`. -/
theorem digits_plain {r k : Nat} (hr : r < 15) (hk : k < roundN r) : plainNo r k < plainN r ∧ digitsOf r k = plainDigitsOf r (plainNo r k) := by
  unfold plainNo
  by_cases h0 : r = 0
  · subst h0; rw [if_pos rfl, digitsOf, plainDigitsOf, ← r0Tab_spec.2.2.2]
    exact ⟨r0Tab_spec.2.2.1 k hk, (plain0_digits k hk).symm⟩
  · rw [if_neg h0]
    by_cases h1 : r = 1
    · subst h1; rw [if_pos rfl, digitsOf, plainDigitsOf, ← r1Tab_spec.2.2.2]
      exact ⟨r1Tab_spec.2.2.1 k hk, (plain1_digits k hk).symm⟩
    · rw [if_neg h1]
      by_cases hm : r < 14
      · obtain ⟨e1, e2, e3, e4⟩ := mid_round ⟨by omega, hm⟩
        rw [e3] at hk
        rw [if_pos hm, digitsOf, plainDigitsOf, e1, e2, e4, ← midTab_spec.2.2.2]
        exact ⟨midTab_spec.2.2.1 k hk, (plain_digits k hk).symm⟩
      · have h14 : r = 14 := by omega
        subst h14; rw [if_neg (by omega), digitsOf, plainDigitsOf, ← r14Tab_spec.2.2.2]
        exact ⟨r14Tab_spec.2.2.1 k hk, (plain14_digits k hk).symm⟩

def wtAt (U ow r : Nat) : List Nat :=
  if r = 1 then
    if U = 16 then (if lane1 ow < 3 then wt1Syn else wt1) else wt1Wide
  else roundWt r

def plainNoAt (U ow r k : Nat) := (rankIndices (plainNAt U ow r) (wtAt U ow r)).getD k 0

/-- All rank tables, including the two extra round-one books. -/
theorem digits_plainAt (U ow : Nat) {r k : Nat} (hr : r < 15) (hk : k < roundN r) :
    plainNoAt U ow r k < plainNAt U ow r ∧
      digitsAt U ow r k = (plainWordsAt U ow r).getD (plainNoAt U ow r k) [] := by
  have hw : (wtAt U ow r).length = plainNAt U ow r := by
    unfold wtAt plainNAt roundWt plainN
    split_ifs <;> decide +kernel
  have e : wordsAt U ow r = ((plainWordsAt U ow r).zip (wtAt U ow r)).flatMap
      fun p => List.replicate p.2 p.1 := by
    unfold wordsAt plainWordsAt wtAt capsAt
    by_cases h : r = 1
    · subst r; split_ifs <;> rfl
    · rw [if_neg h, if_neg h, if_neg h]; rfl
  have h := rankIndices_spec (plainWordsAt_length U ow r hr) hw
    (m := roundN r) (by rw [← e]; exact (wordsAt_ok U ow r hr).1)
  rw [digitsAt, e]
  exact ⟨h.2.1 k hk, (h.2.2 k hk).symm⟩

/-! ### The numbers -/

/-- 2,754 bytes, with fields of 38, 55 and 64 bits. -/
def p60 : Par := ⟨26, 9, 0, 992, 960, 412, 312, 7, 39, 4, 135, ShrincsGolfCandidate.S2769.HMSG_T⟩
theorem ok60 : p60.OK := by decide +kernel
end ShrincsGolfCandidate.CodeW.Dig
