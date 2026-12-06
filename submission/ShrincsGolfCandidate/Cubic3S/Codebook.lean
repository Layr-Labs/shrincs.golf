import ShrincsGolfCandidate.Cubic3S.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Codebooks & Exact 4-Word Decoders

1. Finite FTS codebooks `cbMid` (`CAPS_MID = (7, 7, 6)`, `W_MID = 8`, `40` codewords) and
   `cbTerm` (`CAPS_TERM = (7, 7, 11)`, `W_TERM = 12`, `60` codewords) in exact lexicographic order
   matching RV64IM `RODATA`.
2. 4-word `H_msg` decoder `decodeHMsg` (`pos < 480·2^28`, `path53`, `gate38 < T_GATE`,
   `W2 < LIM2`, `W3 < LIM3`) and exact constant-fiber bijection `hmsgAcceptEquiv`.
3. Heterogeneous 2-line WOTS+C (`l = [21, 22, 20, 23]`, `base(ci) = w_lo + (ci < l_hi)`),
   `ValidWots l` (`sum = htV l` ∧ `wotsStep1Count l d ≤ 1`), `wots_incomparable`,
   3-word + threshold `decodeHWots`, exact constant-fiber bijection `wotsAcceptEquiv`, and
   exact kernel-proven codeword counts `N_HTX 0..3` via pure `List` sliding-window DP (`convWin`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Codebook

open ShrincsGolf ShrincsGolfCandidate.Cubic3S
open scoped BigOperators

/-! ### 1. Exact Little-Endian Mixed-Radix Word Unpacking (`< 2^64`) -/

def unpackBases : List Nat → Nat → List Nat
  | [], _ => []
  | b :: bs, x => (x % b) :: unpackBases bs (x / b)

def packBases : List Nat → List Nat → Nat
  | [], _ => 0
  | b :: bs, d :: ds => d + b * packBases bs ds
  | _, [] => 0

theorem unpackBases_length (bs : List Nat) (x : Nat) : (unpackBases bs x).length = bs.length := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp [unpackBases, ih]

theorem packBases_lt {bs ds : List Nat} (hlen : ds.length = bs.length)
    (hlt : ∀ (i : Nat) (h1 : i < ds.length) (h2 : i < bs.length), ds[i] < bs[i]) :
    packBases bs ds < bs.prod := by
  induction bs generalizing ds with
  | nil => cases ds <;> simp [packBases] at hlen ⊢
  | cons b bs ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hd : d < b := hlt 0 (by simp) (by simp)
      have htail : packBases bs ds < bs.prod :=
        ih hlen (fun i h1 h2 => hlt (i + 1) (by simpa using h1) (by simpa using h2))
      rw [packBases, List.prod_cons]
      calc d + b * packBases bs ds < b + b * packBases bs ds := by omega
        _ = b * (packBases bs ds + 1) := by ring
        _ ≤ b * bs.prod := Nat.mul_le_mul_left b htail

theorem unpackBases_packBases {bs ds : List Nat} (hlen : ds.length = bs.length)
    (hlt : ∀ (i : Nat) (h1 : i < ds.length) (h2 : i < bs.length), ds[i] < bs[i]) :
    unpackBases bs (packBases bs ds) = ds := by
  induction bs generalizing ds with
  | nil => cases ds <;> simp [unpackBases] at hlen ⊢
  | cons b bs ih =>
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hd : d < b := hlt 0 (by simp) (by simp)
      have hb : 0 < b := by omega
      simp only [packBases, unpackBases]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
          Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, Nat.zero_add]
      congr 1
      exact ih hlen (fun i h1 h2 => hlt (i + 1) (by simpa using h1) (by simpa using h2))

theorem packBases_unpackBases (bs : List Nat) (x : Nat) :
    packBases bs (unpackBases bs x) = x % bs.prod := by
  induction bs generalizing x with
  | nil => simp [packBases, Nat.mod_one]
  | cons b bs ih =>
    simp only [unpackBases, packBases, List.prod_cons, ih]
    have h := Nat.div_add_mod (x % (b * bs.prod)) b
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h
    omega

theorem unpackBases_mod_prod (bs : List Nat) (x : Nat) :
    unpackBases bs (x % bs.prod) = unpackBases bs x := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [unpackBases, List.prod_cons]
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem unpackBases_lt {bs : List Nat} (hpos : ∀ b ∈ bs, 0 < b) (x : Nat) :
    ∀ (i : Nat) (h1 : i < (unpackBases bs x).length) (h2 : i < bs.length),
      (unpackBases bs x)[i] < bs[i] := by
  induction bs generalizing x with
  | nil => intro i h1 _; simp [unpackBases] at h1
  | cons b bs ih =>
    intro i h1 h2
    have hb : 0 < b := hpos b (List.mem_cons_self ..)
    cases i with
    | zero => exact Nat.mod_lt x hb
    | succ i =>
      exact ih (fun b' hb' => hpos b' (List.mem_cons_of_mem b hb')) (x / b) i
        (by simpa [unpackBases] using h1) (by simpa using h2)

/-- Split a 256-bit `HASH` answer into its four little-endian 64-bit words. -/
def ansWord (a : BitVec 256) (k : Fin 4) : BitVec 64 := a.extractLsb' (64 * k.val) 64

/-- Bijection `BitVec 256 ≃ BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64`. -/
def bitVec256Equiv4 : BitVec 256 ≃ BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 where
  toFun a := (ansWord a 0, ansWord a 1, ansWord a 2, ansWord a 3)
  invFun t :=
    BitVec.cast (by decide) (t.2.2.2 ++ (t.2.2.1 ++ (t.2.1 ++ t.1)))
  left_inv a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, ansWord, BitVec.getLsbD_extractLsb']
    by_cases c0 : i < 64
    · simp [c0, show i < 128 by omega, show i < 192 by omega]
    · by_cases c1 : i < 128
      · simp [c0, c1, show i < 192 by omega, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
      · by_cases c2 : i < 192
        · simp [c1, c2, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega]
        · simp [c2, show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega]
  right_inv t := by
    rcases t with ⟨w0, w1, w2, w3⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ansWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show (0 : Fin 4).val = 0 by decide, Nat.mul_zero, Nat.zero_add,
        show i < 64 + 64 by omega, show i < 64 + (64 + 64) by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ansWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show (1 : Fin 4).val = 1 by decide, Nat.mul_one,
        show ¬ (64 + i < 64) by omega, show 64 + i < 64 + 64 by omega,
        show 64 + i < 64 + (64 + 64) by omega, show 64 + i - 64 = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ansWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show (2 : Fin 4).val = 2 by decide,
        show ¬ (64 * 2 + i < 64 + 64) by omega, show 64 * 2 + i < 64 + (64 + 64) by omega,
        show 64 * 2 + i - (64 + 64) = i by omega, ↓reduceIte]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [ansWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hi, decide_true, Bool.true_and, show (3 : Fin 4).val = 3 by decide,
        show ¬ (64 * 3 + i < 64 + (64 + 64)) by omega,
        show 64 * 3 + i - (64 + (64 + 64)) = i by omega, ↓reduceIte]

theorem ansWord_symm_0 (w0 w1 w2 w3 : BitVec 64) :
    ansWord (bitVec256Equiv4.symm (w0, w1, w2, w3)) 0 = w0 := by
  have h := bitVec256Equiv4.apply_symm_apply (w0, w1, w2, w3)
  exact (Prod.mk.inj h).1

theorem ansWord_symm_1 (w0 w1 w2 w3 : BitVec 64) :
    ansWord (bitVec256Equiv4.symm (w0, w1, w2, w3)) 1 = w1 := by
  have h := bitVec256Equiv4.apply_symm_apply (w0, w1, w2, w3)
  exact (Prod.mk.inj (Prod.mk.inj h).2).1

theorem ansWord_symm_2 (w0 w1 w2 w3 : BitVec 64) :
    ansWord (bitVec256Equiv4.symm (w0, w1, w2, w3)) 2 = w2 := by
  have h := bitVec256Equiv4.apply_symm_apply (w0, w1, w2, w3)
  exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1

theorem ansWord_symm_3 (w0 w1 w2 w3 : BitVec 64) :
    ansWord (bitVec256Equiv4.symm (w0, w1, w2, w3)) 3 = w3 := by
  have h := bitVec256Equiv4.apply_symm_apply (w0, w1, w2, w3)
  exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2

/-! ### 2. Finite FTS Codebooks (`40 × 60`, exact lexicographic order matching RV64IM `RODATA`) -/

abbrev Cw3 := Fin 3 → Nat

def enumCw3 (c0 c1 c2 w : Nat) : List (Nat × Nat × Nat) :=
  (List.range (c0 + 1)).flatMap fun d0 =>
    (List.range (c1 + 1)).flatMap fun d1 =>
      if d0 + d1 ≤ w ∧ w - (d0 + d1) ≤ c2 then [(d0, d1, w - (d0 + d1))] else []

def cbMidList  : List (Nat × Nat × Nat) := enumCw3 CAPS_MID_0 CAPS_MID_1 CAPS_MID_2 W_MID
def cbTermList : List (Nat × Nat × Nat) := enumCw3 CAPS_TERM_0 CAPS_TERM_1 CAPS_TERM_2 W_TERM

theorem cbMidList_length  : cbMidList.length = N_MID   := by decide
theorem cbTermList_length : cbTermList.length = N_TERM := by decide
theorem cbMidList_nodup   : cbMidList.Nodup            := by decide
theorem cbTermList_nodup  : cbTermList.Nodup           := by decide

def tupleToCw3 (t : Nat × Nat × Nat) : Cw3
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2

def decodeMidCw (r : Fin N_MID) : Cw3 :=
  tupleToCw3 (cbMidList.get ⟨r.val, by rw [cbMidList_length]; exact r.isLt⟩)

def decodeTermCw (r : Fin N_TERM) : Cw3 :=
  tupleToCw3 (cbTermList.get ⟨r.val, by rw [cbTermList_length]; exact r.isLt⟩)

def midCwValid (c : Cw3) : Prop :=
  c 0 ≤ CAPS_MID_0 ∧ c 1 ≤ CAPS_MID_1 ∧ c 2 ≤ CAPS_MID_2 ∧ c 0 + c 1 + c 2 = W_MID

def termCwValid (c : Cw3) : Prop :=
  c 0 ≤ CAPS_TERM_0 ∧ c 1 ≤ CAPS_TERM_1 ∧ c 2 ≤ CAPS_TERM_2 ∧ c 0 + c 1 + c 2 = W_TERM

instance (c : Cw3) : Decidable (midCwValid c) := by unfold midCwValid; infer_instance
instance (c : Cw3) : Decidable (termCwValid c) := by unfold termCwValid; infer_instance

theorem decodeMidCw_valid (r : Fin N_MID) : midCwValid (decodeMidCw r) := by
  revert r; decide

theorem decodeTermCw_valid (r : Fin N_TERM) : termCwValid (decodeTermCw r) := by
  revert r; decide

theorem decodeMidCw_inj : Function.Injective decodeMidCw := by
  intro r1 r2 h
  have h1 : ∀ a b : Fin N_MID,
      (decodeMidCw a 0 = decodeMidCw b 0 ∧ decodeMidCw a 1 = decodeMidCw b 1 ∧
       decodeMidCw a 2 = decodeMidCw b 2) → a = b := by decide
  exact h1 r1 r2 ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem decodeTermCw_inj : Function.Injective decodeTermCw := by
  intro r1 r2 h
  have h1 : ∀ a b : Fin N_TERM,
      (decodeTermCw a 0 = decodeTermCw b 0 ∧ decodeTermCw a 1 = decodeTermCw b 1 ∧
       decodeTermCw a 2 = decodeTermCw b 2) → a = b := by decide
  exact h1 r1 r2 ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem midCw_incomparable {c1 c2 : Cw3} (h1 : midCwValid c1) (h2 : midCwValid c2)
    (hle : ∀ j : Fin 3, c1 j ≤ c2 j) : c1 = c2 := by
  have hs1 := h1.2.2.2; have hs2 := h2.2.2.2
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2
  have heq : c1 0 = c2 0 ∧ c1 1 = c2 1 ∧ c1 2 = c2 2 := by omega
  funext j; fin_cases j <;> simp [heq]

theorem termCw_incomparable {c1 c2 : Cw3} (h1 : termCwValid c1) (h2 : termCwValid c2)
    (hle : ∀ j : Fin 3, c1 j ≤ c2 j) : c1 = c2 := by
  have hs1 := h1.2.2.2; have hs2 := h2.2.2.2
  have h0 := hle 0; have h1' := hle 1; have h2' := hle 2
  have heq : c1 0 = c2 0 ∧ c1 1 = c2 1 ∧ c1 2 = c2 2 := by omega
  funext j; fin_cases j <;> simp [heq]

/-! ### 3. 4-Word `H_msg` Decoder & Exact Constant-Fiber Bijection -/

structure HMsgOut where
  pos      : Fin HT_INST
  path53   : BitVec PATH_BITS
  midRanks : Fin R_MID → Fin N_MID
  termRank : Fin N_TERM
  deriving DecidableEq

abbrev HMsgFiber := Fin T_GATE × Fin Q2_HMSG × Fin Q3_HMSG

/-- Unpack `8` base-`40` digits `(r_7, ..., r_0)` from `x < 40^8` (`r_7` LSB, `r_0` MSB). -/
def unpackMid8 (x : Nat) (j : Fin 8) : Fin N_MID :=
  ⟨(x / 40 ^ (7 - j.val)) % 40, Nat.mod_lt _ (by decide)⟩

def unpackW3Term (x : Nat) : Fin N_TERM := ⟨x % 60, Nat.mod_lt _ (by decide)⟩
def unpackW3Mid8 (x : Nat) (j : Fin 8) : Fin N_MID := unpackMid8 (x / 60) j

private theorem lt_rMid {n : Nat} (h : n < 16) : n < R_MID := h

private theorem sub8_lt_8 {s : Fin R_MID} (hs : ¬ s.val < 8) : s.val - 8 < 8 := by
  have hlt : s.val < 16 := s.isLt
  omega

def decodeHMsgWords (w0 w1 w2 w3 : BitVec 64) : Option HMsgOut :=
  let posNat := w0.toNat / 2 ^ 27
  let gateNat := (w0.toNat % 2 ^ 27) + (w1.toNat / 2 ^ 53) * 2 ^ 27
  if h : posNat < HT_INST ∧ gateNat < T_GATE ∧ w2.toNat < LIM2_HMSG ∧ w3.toNat < LIM3_HMSG then
    let path53 : BitVec PATH_BITS := w1.extractLsb' 0 PATH_BITS
    let midRanks : Fin R_MID → Fin N_MID := fun s =>
      if hs : s.val < 8 then unpackMid8 (w2.toNat % R2_HMSG) ⟨s.val, hs⟩
      else unpackW3Mid8 (w3.toNat % R3_HMSG) ⟨s.val - 8, sub8_lt_8 hs⟩
    let termRank : Fin N_TERM := unpackW3Term (w3.toNat % R3_HMSG)
    some ⟨⟨posNat, h.1⟩, path53, midRanks, termRank⟩
  else
    none

def decodeHMsg (a : BitVec 256) : Option HMsgOut :=
  decodeHMsgWords (ansWord a 0) (ansWord a 1) (ansWord a 2) (ansWord a 3)

theorem posNat_lt_htInst_iff (w0 : BitVec 64) :
    w0.toNat / 2 ^ 27 < HT_INST ↔ w0.toNat / 2 ^ 55 < htN 3 := by
  rw [show (2 : Nat) ^ 55 = 2 ^ 27 * 2 ^ 28 by decide, ← Nat.div_div_eq_div_mul]
  change w0.toNat / 2 ^ 27 < 480 * 2 ^ 28 ↔ (w0.toNat / 2 ^ 27) / 2 ^ 28 < 480
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 28)).symm

private theorem r2_eq : R2_HMSG = 6553600000000 := by decide
private theorem r3_eq : R3_HMSG = 393216000000000 := by decide
private theorem lim2_eq : LIM2_HMSG = 18446739046400000000 := by decide
private theorem lim3_eq : LIM3_HMSG = 18446548992000000000 := by decide
private theorem htInst_eq : HT_INST = 128849018880 := by decide
private theorem tGate_eq : T_GATE = 4473972 := by decide

def packMid8 (f : Fin 8 → Fin N_MID) : Fin R2_HMSG :=
  ⟨(f 0).val * 40 ^ 7 + (f 1).val * 40 ^ 6 + (f 2).val * 40 ^ 5 + (f 3).val * 40 ^ 4 +
   (f 4).val * 40 ^ 3 + (f 5).val * 40 ^ 2 + (f 6).val * 40 + (f 7).val, by
    have h0 : (f 0).val < 40 := (f 0).isLt; have h1 : (f 1).val < 40 := (f 1).isLt
    have h2 : (f 2).val < 40 := (f 2).isLt; have h3 : (f 3).val < 40 := (f 3).isLt
    have h4 : (f 4).val < 40 := (f 4).isLt; have h5 : (f 5).val < 40 := (f 5).isLt
    have h6 : (f 6).val < 40 := (f 6).isLt; have h7 : (f 7).val < 40 := (f 7).isLt
    rw [r2_eq]
    omega⟩

theorem unpackMid8_packMid8 (f : Fin 8 → Fin N_MID) :
    unpackMid8 (packMid8 f).val = f := by
  funext j; apply Fin.ext
  have h0 : (f 0).val < 40 := (f 0).isLt; have h1 : (f 1).val < 40 := (f 1).isLt
  have h2 : (f 2).val < 40 := (f 2).isLt; have h3 : (f 3).val < 40 := (f 3).isLt
  have h4 : (f 4).val < 40 := (f 4).isLt; have h5 : (f 5).val < 40 := (f 5).isLt
  have h6 : (f 6).val < 40 := (f 6).isLt; have h7 : (f 7).val < 40 := (f 7).isLt
  fin_cases j <;> (dsimp [unpackMid8, packMid8]; omega)

theorem packMid8_unpackMid8 (x : Fin R2_HMSG) :
    packMid8 (unpackMid8 x.val) = x := by
  apply Fin.ext
  have hx : x.val < 6553600000000 := r2_eq ▸ x.isLt
  dsimp [packMid8, unpackMid8]
  omega

private theorem decodeHMsg_of4 (w0 w1 w2 w3 : BitVec 64) :
    decodeHMsg (bitVec256Equiv4.symm (w0, w1, w2, w3)) = decodeHMsgWords w0 w1 w2 w3 := by
  unfold decodeHMsg
  rw [ansWord_symm_0, ansWord_symm_1, ansWord_symm_2, ansWord_symm_3]

private def hmsgToFun (a : {a : BitVec 256 // (decodeHMsg a).isSome}) : HMsgOut × HMsgFiber :=
  let w0 := ansWord a.1 0
  let w1 := ansWord a.1 1
  let w2 := ansWord a.1 2
  let w3 := ansWord a.1 3
  have hcond : w0.toNat / 2 ^ 27 < HT_INST ∧
      (w0.toNat % 2 ^ 27) + (w1.toNat / 2 ^ 53) * 2 ^ 27 < T_GATE ∧
      w2.toNat < LIM2_HMSG ∧ w3.toNat < LIM3_HMSG := by
    have ha := a.2; unfold decodeHMsg decodeHMsgWords at ha; dsimp only at ha
    split_ifs at ha with h; exact h; simp at ha
  let out : HMsgOut :=
    ⟨⟨w0.toNat / 2 ^ 27, hcond.1⟩,
     w1.extractLsb' 0 PATH_BITS,
     fun s => if hs : s.val < 8 then unpackMid8 (w2.toNat % R2_HMSG) ⟨s.val, hs⟩
              else unpackW3Mid8 (w3.toNat % R3_HMSG) ⟨s.val - 8, sub8_lt_8 hs⟩,
     unpackW3Term (w3.toNat % R3_HMSG)⟩
  let fib : HMsgFiber :=
    (⟨(w0.toNat % 2 ^ 27) + (w1.toNat / 2 ^ 53) * 2 ^ 27, hcond.2.1⟩,
     ⟨w2.toNat / R2_HMSG, Nat.div_lt_of_lt_mul (by
       have h := hcond.2.2.1; rw [lim2_eq] at h; rw [r2_eq]; unfold Q2_HMSG; omega)⟩,
     ⟨w3.toNat / R3_HMSG, Nat.div_lt_of_lt_mul (by
       have h := hcond.2.2.2; rw [lim3_eq] at h; rw [r3_eq]; unfold Q3_HMSG; omega)⟩)
  (out, fib)

private def midLo (m : Fin R_MID → Fin N_MID) : Fin 8 → Fin N_MID :=
  fun j => m ⟨j.val, lt_rMid (by omega)⟩

private def midHi (m : Fin R_MID → Fin N_MID) : Fin 8 → Fin N_MID :=
  fun j => m ⟨j.val + 8, lt_rMid (by omega)⟩

private theorem extract_path53_of_toNat {w : BitVec 64} {p : BitVec PATH_BITS} {k : Nat}
    (hw : w.toNat = p.toNat + k * 2 ^ 53) :
    w.extractLsb' 0 PATH_BITS = p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hw]
  have hlt : p.toNat < 2 ^ 53 := p.isLt
  change (p.toNat + k * 2 ^ 53) % 2 ^ 53 = p.toNat
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem hmsgToFun_eq_of_val {x : {a : BitVec 256 // (decodeHMsg a).isSome}} {v : BitVec 256}
    (hv : x.1 = v) {out : HMsgOut} {fib : HMsgFiber}
    (hpos : (ansWord v 0).toNat / 2 ^ 27 = out.pos.val)
    (hpath : (ansWord v 1).extractLsb' 0 PATH_BITS = out.path53)
    (hmid : ∀ s : Fin R_MID,
      (if hs : s.val < 8 then unpackMid8 ((ansWord v 2).toNat % R2_HMSG) ⟨s.val, hs⟩
       else unpackW3Mid8 ((ansWord v 3).toNat % R3_HMSG) ⟨s.val - 8, sub8_lt_8 hs⟩) = out.midRanks s)
    (hterm : unpackW3Term ((ansWord v 3).toNat % R3_HMSG) = out.termRank)
    (hgate : (ansWord v 0).toNat % 2 ^ 27 + (ansWord v 1).toNat / 2 ^ 53 * 2 ^ 27 = fib.1.val)
    (hq2 : (ansWord v 2).toNat / R2_HMSG = fib.2.1.val)
    (hq3 : (ansWord v 3).toNat / R3_HMSG = fib.2.2.val) :
    hmsgToFun x = (out, fib) := by
  rcases x with ⟨a, ha⟩; dsimp only at hv; subst hv
  rcases out with ⟨pos, path53, midRanks, termRank⟩
  rcases fib with ⟨gate, q2, q3⟩
  unfold hmsgToFun
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · dsimp only
    exact congr (congr (congr (congrArg HMsgOut.mk (Fin.ext hpos)) hpath) (funext hmid)) hterm
  · exact Fin.ext hgate
  · exact Fin.ext hq2
  · exact Fin.ext hq3

private def hmsgInvFun (p : HMsgOut × HMsgFiber) : {a : BitVec 256 // (decodeHMsg a).isSome} :=
  let out := p.1; let gate := p.2.1; let q2 := p.2.2.1; let q3 := p.2.2.2
  let w0 : BitVec 64 := BitVec.ofNat 64 (out.pos.val * 2 ^ 27 + gate.val % 2 ^ 27)
  let w1 : BitVec 64 := BitVec.ofNat 64 (out.path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53)
  let r2 : Nat := (packMid8 (midLo out.midRanks)).val
  let r3 : Nat := out.termRank.val + 60 * (packMid8 (midHi out.midRanks)).val
  let w2 : BitVec 64 := BitVec.ofNat 64 (q2.val * R2_HMSG + r2)
  let w3 : BitVec 64 := BitVec.ofNat 64 (q3.val * R3_HMSG + r3)
  let a : BitVec 256 := bitVec256Equiv4.symm (w0, w1, w2, w3)
  ⟨a, by
    have hpos : out.pos.val < 128849018880 := htInst_eq ▸ out.pos.isLt
    have hgate : gate.val < 4473972 := tGate_eq ▸ gate.isLt
    have hpath : out.path53.toNat < 2 ^ 53 := out.path53.isLt
    have hq2 : q2.val < 2814749 := q2.isLt
    have hq3 : q3.val < 46912 := q3.isLt
    have hr2 : r2 < 6553600000000 := r2_eq ▸ (packMid8 _).isLt
    have hterm : out.termRank.val < 60 := out.termRank.isLt
    have hm2 : (packMid8 (midHi out.midRanks)).val < 6553600000000 :=
      r2_eq ▸ (packMid8 _).isLt
    have hr3 : r3 < 393216000000000 := by dsimp only [r3]; omega
    have hw0_lt : out.pos.val * 2 ^ 27 + gate.val % 2 ^ 27 < 2 ^ 64 := by omega
    have hw1_lt : out.path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53 < 2 ^ 64 := by omega
    have hw2_lt : q2.val * 6553600000000 + r2 < 18446739046400000000 := by
      calc q2.val * 6553600000000 + r2 < (q2.val + 1) * 6553600000000 := by linarith
        _ ≤ 2814749 * 6553600000000 := Nat.mul_le_mul_right _ hq2
        _ = 18446739046400000000 := by norm_num
    have hw3_lt : q3.val * 393216000000000 + r3 < 18446548992000000000 := by
      calc q3.val * 393216000000000 + r3 < (q3.val + 1) * 393216000000000 := by linarith
        _ ≤ 46912 * 393216000000000 := Nat.mul_le_mul_right _ hq3
        _ = 18446548992000000000 := by norm_num
    have hw0n : w0.toNat = out.pos.val * 2 ^ 27 + gate.val % 2 ^ 27 := by
      dsimp only [w0]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw0_lt]
    have hw1n : w1.toNat = out.path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53 := by
      dsimp only [w1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1_lt]
    have hw2n : w2.toNat = q2.val * 6553600000000 + r2 := by
      dsimp only [w2]; rw [r2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hw2_lt (by norm_num))]
    have hw3n : w3.toNat = q3.val * 393216000000000 + r3 := by
      dsimp only [w3]; rw [r3_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hw3_lt (by norm_num))]
    have hc : w0.toNat / 2 ^ 27 < HT_INST ∧
        w0.toNat % 2 ^ 27 + w1.toNat / 2 ^ 53 * 2 ^ 27 < T_GATE ∧
        w2.toNat < LIM2_HMSG ∧ w3.toNat < LIM3_HMSG := by
      rw [hw0n, hw1n, hw2n, hw3n]
      refine ⟨Nat.lt_of_lt_of_eq (by omega) htInst_eq.symm,
        Nat.lt_of_lt_of_eq (by omega) tGate_eq.symm,
        Nat.lt_of_lt_of_eq hw2_lt lim2_eq.symm,
        Nat.lt_of_lt_of_eq hw3_lt lim3_eq.symm⟩
    dsimp only [a]; rw [decodeHMsg_of4]; unfold decodeHMsgWords; dsimp only; rw [dif_pos hc]; rfl⟩

private theorem hmsg_left_inv (a : {a : BitVec 256 // (decodeHMsg a).isSome}) :
    hmsgInvFun (hmsgToFun a) = a := by
  apply Subtype.ext
  apply bitVec256Equiv4.injective
  unfold hmsgInvFun hmsgToFun
  dsimp only
  rw [bitVec256Equiv4.apply_symm_apply]
  simp only [bitVec256Equiv4, Equiv.coe_fn_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    have hw := (ansWord a.1 0).isLt
    have h1 : (ansWord a.1 0).toNat / 2 ^ 27 * 2 ^ 27 +
        ((ansWord a.1 0).toNat % 2 ^ 27 + (ansWord a.1 1).toNat / 2 ^ 53 * 2 ^ 27) % 2 ^ 27 =
        (ansWord a.1 0).toNat := by omega
    rw [h1, Nat.mod_eq_of_lt hw]
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have hw := (ansWord a.1 1).isLt
    have h1 : (ansWord a.1 1).toNat % 2 ^ 53 +
        ((ansWord a.1 0).toNat % 2 ^ 27 + (ansWord a.1 1).toNat / 2 ^ 53 * 2 ^ 27) / 2 ^ 27 * 2 ^ 53 =
        (ansWord a.1 1).toNat := by omega
    change ((ansWord a.1 1).toNat % 2 ^ 53 +
        ((ansWord a.1 0).toNat % 2 ^ 27 + (ansWord a.1 1).toNat / 2 ^ 53 * 2 ^ 27) / 2 ^ 27 * 2 ^ 53) % 2 ^ 64 = _
    rw [h1, Nat.mod_eq_of_lt hw]
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    have hw := (ansWord a.1 2).isLt
    have hfun : midLo (fun s : Fin R_MID =>
        if hs : s.val < 8 then unpackMid8 ((ansWord a.1 2).toNat % R2_HMSG) ⟨s.val, hs⟩
        else unpackW3Mid8 ((ansWord a.1 3).toNat % R3_HMSG) ⟨s.val - 8, sub8_lt_8 hs⟩) =
        unpackMid8 ((ansWord a.1 2).toNat % R2_HMSG) := by
      funext j; simp [midLo, j.isLt]
    have hpm : (packMid8 (unpackMid8 ((ansWord a.1 2).toNat % R2_HMSG))).val =
        (ansWord a.1 2).toNat % R2_HMSG :=
      congrArg Fin.val (packMid8_unpackMid8 ⟨_, Nat.mod_lt _ (by rw [r2_eq]; decide)⟩)
    rw [hfun, hpm, Nat.mul_comm _ R2_HMSG, Nat.div_add_mod, Nat.mod_eq_of_lt hw]
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
    have hw := (ansWord a.1 3).isLt
    have hfun : midHi (fun s : Fin R_MID =>
        if hs : s.val < 8 then unpackMid8 ((ansWord a.1 2).toNat % R2_HMSG) ⟨s.val, hs⟩
        else unpackW3Mid8 ((ansWord a.1 3).toNat % R3_HMSG) ⟨s.val - 8, sub8_lt_8 hs⟩) =
        unpackMid8 (((ansWord a.1 3).toNat % R3_HMSG) / 60) := by
      funext j; have hj : ¬ j.val + 8 < 8 := by omega
      simp [midHi, hj, unpackW3Mid8]
    have hdiv_lt : ((ansWord a.1 3).toNat % R3_HMSG) / 60 < R2_HMSG := by
      have hlt : (ansWord a.1 3).toNat % R3_HMSG < 393216000000000 := r3_eq ▸ Nat.mod_lt _ (by rw [r3_eq]; decide)
      rw [r2_eq]; omega
    have hpm : (packMid8 (unpackMid8 (((ansWord a.1 3).toNat % R3_HMSG) / 60))).val =
        ((ansWord a.1 3).toNat % R3_HMSG) / 60 :=
      congrArg Fin.val (packMid8_unpackMid8 ⟨_, hdiv_lt⟩)
    rw [hfun, hpm, unpackW3Term]
    have hmod : ((ansWord a.1 3).toNat % R3_HMSG) % 60 +
        60 * (((ansWord a.1 3).toNat % R3_HMSG) / 60) =
        (ansWord a.1 3).toNat % R3_HMSG := by omega
    rw [hmod, Nat.mul_comm _ R3_HMSG, Nat.div_add_mod, Nat.mod_eq_of_lt hw]

private theorem hmsg_right_inv (p : HMsgOut × HMsgFiber) :
    hmsgToFun (hmsgInvFun p) = p := by
  rcases p with ⟨⟨pos, path53, midRanks, termRank⟩, ⟨gate, q2, q3⟩⟩
  have hpos : pos.val < 128849018880 := htInst_eq ▸ pos.isLt
  have hgate : gate.val < 4473972 := tGate_eq ▸ gate.isLt
  have hpath : path53.toNat < 2 ^ 53 := path53.isLt
  have hq2 : q2.val < 2814749 := q2.isLt
  have hq3 : q3.val < 46912 := q3.isLt
  have hterm : termRank.val < 60 := termRank.isLt
  let r2 := (packMid8 (midLo midRanks)).val
  let r3 := termRank.val + 60 * (packMid8 (midHi midRanks)).val
  have hr2 : r2 < 6553600000000 := r2_eq ▸ (packMid8 (midLo midRanks)).isLt
  have hm2 : (packMid8 (midHi midRanks)).val < 6553600000000 := r2_eq ▸ (packMid8 (midHi midRanks)).isLt
  have hr3 : r3 < 393216000000000 := by dsimp only [r3]; omega
  have hw0_lt : pos.val * 2 ^ 27 + gate.val % 2 ^ 27 < 2 ^ 64 := by omega
  have hw1_lt : path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53 < 2 ^ 64 := by omega
  have hw2_lt : q2.val * 6553600000000 + r2 < 2 ^ 64 := by
    calc q2.val * 6553600000000 + r2 < (q2.val + 1) * 6553600000000 := by linarith
      _ ≤ 2814749 * 6553600000000 := Nat.mul_le_mul_right _ hq2
      _ ≤ 2 ^ 64 := by norm_num
  have hw3_lt : q3.val * 393216000000000 + r3 < 2 ^ 64 := by
    calc q3.val * 393216000000000 + r3 < (q3.val + 1) * 393216000000000 := by linarith
      _ ≤ 46912 * 393216000000000 := Nat.mul_le_mul_right _ hq3
      _ ≤ 2 ^ 64 := by norm_num
  let a := bitVec256Equiv4.symm
      (BitVec.ofNat 64 (pos.val * 2 ^ 27 + gate.val % 2 ^ 27),
       BitVec.ofNat 64 (path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53),
       BitVec.ofNat 64 (q2.val * R2_HMSG + r2),
       BitVec.ofNat 64 (q3.val * R3_HMSG + r3))
  have h0n : (ansWord a 0).toNat = pos.val * 2 ^ 27 + gate.val % 2 ^ 27 := by
    dsimp only [a]; rw [ansWord_symm_0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw0_lt]
  have h1n : (ansWord a 1).toNat = path53.toNat + (gate.val / 2 ^ 27) * 2 ^ 53 := by
    dsimp only [a]; rw [ansWord_symm_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1_lt]
  have h2n : (ansWord a 2).toNat = q2.val * 6553600000000 + r2 := by
    dsimp only [a]; rw [ansWord_symm_2, r2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2_lt]
  have h3n : (ansWord a 3).toNat = q3.val * 393216000000000 + r3 := by
    dsimp only [a]; rw [ansWord_symm_3, r3_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw3_lt]
  have h2mod : (ansWord a 2).toNat % R2_HMSG = r2 := by
    rw [h2n, r2_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2]
  have h3mod : (ansWord a 3).toNat % R3_HMSG = r3 := by
    rw [h3n, r3_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr3]
  have h2div : (ansWord a 2).toNat / R2_HMSG = q2.val := by
    rw [h2n, r2_eq, Nat.mul_comm q2.val _, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr2, Nat.add_zero]
  have h3div : (ansWord a 3).toNat / R3_HMSG = q3.val := by
    rw [h3n, r3_eq, Nat.mul_comm q3.val _, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr3, Nat.add_zero]
  refine hmsgToFun_eq_of_val (v := a) rfl ?_ ?_ ?_ ?_ ?_ h2div h3div
  · rw [h0n, Nat.mul_comm pos.val _, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
  · exact extract_path53_of_toNat h1n
  · intro s
    by_cases hs : s.val < 8
    · simp only [hs, ↓reduceDIte]
      rw [h2mod]
      exact congrFun (unpackMid8_packMid8 (midLo midRanks)) ⟨s.val, hs⟩
    · simp only [hs, ↓reduceDIte, unpackW3Mid8]
      rw [h3mod]
      have hr3d : r3 / 60 = (packMid8 (midHi midRanks)).val := by
        dsimp only [r3]
        rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hterm, Nat.zero_add]
      rw [hr3d]
      have hu := congrFun (unpackMid8_packMid8 (midHi midRanks)) ⟨s.val - 8, sub8_lt_8 hs⟩
      have hs_eq : (⟨s.val - 8 + 8, lt_rMid (by have := s.isLt; change s.val < 16 at this; omega)⟩ : Fin R_MID) = s :=
        Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_lt hs))
      dsimp only [midHi] at hu
      rwa [hs_eq] at hu
  · apply Fin.ext
    dsimp only [unpackW3Term]
    rw [h3mod]
    dsimp only [r3]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hterm]
  · rw [h0n, h1n, Nat.mul_add_mod_self_right, Nat.mod_mod,
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hpath, Nat.zero_add,
        Nat.mul_comm (gate.val / 2 ^ 27) _, Nat.add_comm, Nat.div_add_mod]

/-- Bijection between `{a : BitVec 256 // (decodeHMsg a).isSome}` and `HMsgOut × HMsgFiber`. -/
def hmsgAcceptEquiv : {a : BitVec 256 // (decodeHMsg a).isSome} ≃ HMsgOut × HMsgFiber where
  toFun := hmsgToFun
  invFun := hmsgInvFun
  left_inv := hmsg_left_inv
  right_inv := hmsg_right_inv

theorem hmsgAcceptEquiv_fst (a : {a : BitVec 256 // (decodeHMsg a).isSome}) :
    decodeHMsg a.1 = some (hmsgAcceptEquiv a).1 := by
  have ha := a.2
  unfold decodeHMsg decodeHMsgWords at ha ⊢
  dsimp only [hmsgAcceptEquiv, Equiv.coe_fn_mk, hmsgToFun] at ha ⊢
  split_ifs at ha ⊢ with h
  · rfl
  · simp at ha

/-! ### 4. Heterogeneous WOTS+C Codebooks, 3-Word `decodeHWots`, & Exact Counts `N_HTX` -/

abbrev WotsDigits (l : Nat) := (ci : Fin (htL l)) → Fin (htBase l ci.val)

def wotsSum (l : Nat) (d : WotsDigits l) : Nat := ∑ ci : Fin (htL l), (d ci).val

def wotsStep1Count (l : Nat) (d : WotsDigits l) : Nat :=
  (Finset.univ.filter fun ci : Fin (htL l) => (d ci).val = htBase l ci.val - 2).card

def wotsStep1Idx (l : Nat) (d : WotsDigits l) : Nat :=
  (List.range (htL l)).foldl
    (fun acc ci =>
      if h : ci < htL l then
        if (d ⟨ci, h⟩).val = htBase l ci - 2 then ci else acc
      else acc) 0

def ValidWots (l : Nat) (d : WotsDigits l) : Prop :=
  wotsSum l d = htV l ∧ wotsStep1Count l d ≤ 1

instance (l : Nat) : DecidablePred (ValidWots l) := fun d => by
  unfold ValidWots; infer_instance

theorem wots_incomparable {l : Nat} {d1 d2 : WotsDigits l}
    (h1 : ValidWots l d1) (h2 : ValidWots l d2)
    (hle : ∀ ci : Fin (htL l), (d1 ci).val ≤ (d2 ci).val) : d1 = d2 := by
  have hsum : ∑ ci : Fin (htL l), (d1 ci).val = ∑ ci : Fin (htL l), (d2 ci).val := by
    rw [← wotsSum, ← wotsSum, h1.1, h2.1]
  have heq : ∀ ci ∈ (Finset.univ : Finset (Fin (htL l))), (d1 ci).val = (d2 ci).val :=
    (Finset.sum_eq_sum_iff_of_le (fun ci _ => hle ci)).mp hsum
  funext ci
  exact Fin.ext (heq ci (Finset.mem_univ ci))

theorem htBase_ge_two (l ci : Nat) : 2 ≤ htBase l ci := by
  match l with
  | 0 => simp only [htBase, htWLo]; split_ifs <;> omega
  | 1 => simp only [htBase, htWLo]; split_ifs <;> omega
  | 2 => simp only [htBase, htWLo]; split_ifs <;> omega
  | _ + 3 => simp only [htBase, htWLo]; split_ifs <;> omega

theorem htBase_pos (l ci : Nat) : 0 < htBase l ci := lt_of_lt_of_le (by decide) (htBase_ge_two l ci)

def htWordBases (l k : Nat) : List Nat :=
  let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
  let len   := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
  (List.range len).map (fun j => htBase l (start + j))

theorem htWordBases_prod (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) :
    (htWordBases l k).prod = htWordRadix l k := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ‹l = _ ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹k = _ ∨ _› with rfl | rfl | rfl <;> decide

def unpackWotsWords (l : Nat) (w0 w1 w2 : Nat) : List Nat :=
  unpackBases (htWordBases l 0) (w0 % htWordRadix l 0) ++
  unpackBases (htWordBases l 1) (w1 % htWordRadix l 1) ++
  unpackBases (htWordBases l 2) (w2 % htWordRadix l 2)

def listToWotsDigits (l : Nat) (w0 w1 w2 : Nat) : WotsDigits l :=
  let ds := unpackWotsWords l w0 w1 w2
  fun ci => ⟨ds.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩

def decodeHWots (l : Nat) (a : BitVec 256) : Option (WotsDigits l) :=
  let w0 := ansWord a 0
  let w1 := ansWord a 1
  let w2 := ansWord a 2
  let w3 := ansWord a 3
  if w3.toNat < htTHit l ∧ w0.toNat < htWordLim l 0 ∧
     w1.toNat < htWordLim l 1 ∧ w2.toNat < htWordLim l 2 then
    let d := listToWotsDigits l w0.toNat w1.toNat w2.toNat
    if ValidWots l d then some d else none
  else
    none

def packWotsWord (l k : Nat) (d : WotsDigits l) : Nat :=
  let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
  let len   := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
  let ds := (List.range len).map fun j =>
    if h : start + j < htL l then (d ⟨start + j, h⟩).val else 0
  packBases (htWordBases l k) ds

abbrev WotsFiber (l : Nat) := Fin (htWordQ l 0) × Fin (htWordQ l 1) × Fin (htWordQ l 2) × Fin (htTHit l)

private theorem getElem_map_range {α : Type} (n : Nat) (f : Nat → α) (i : Nat)
    (h : i < ((List.range n).map f).length) :
    ((List.range n).map f)[i]'h = f i := by
  simp

private theorem getElem_htWordBases (l k i : Nat) (h : i < (htWordBases l k).length) :
    (htWordBases l k)[i]'h =
      htBase l ((if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + i) := by
  simp [htWordBases]

private theorem wotsDigits_val_eq {l : Nat} (d : WotsDigits l) {a b : Fin (htL l)} (h : a = b) :
    (d a).val = (d b).val := by
  subst h; rfl

theorem packWotsWord_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) (d : WotsDigits l) :
    packWotsWord l k d < htWordRadix l k := by
  rw [← htWordBases_prod l k hl hk]
  unfold packWotsWord
  apply packBases_lt
  · simp [htWordBases]
  · intro i h1 h2
    have h1' : i < (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l) := by
      simpa only [List.length_map, List.length_range] using h1
    rw [getElem_map_range, getElem_htWordBases]
    have hcnt := htCnt_sum l hl
    have hidx : (if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + i < htL l := by
      split_ifs at h1' ⊢ <;> omega
    rw [dif_pos hidx]
    exact (d ⟨_, hidx⟩).isLt

private theorem getD_unpackBases_packWotsWord (l k : Nat) (hl : l < D_LAYERS) (_hk : k < 3)
    (d : WotsDigits l) (j : Nat)
    (hj : j < (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l)) :
    (unpackBases (htWordBases l k) (packWotsWord l k d)).getD j 0 =
      let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
      if h : start + j < htL l then (d ⟨start + j, h⟩).val else 0 := by
  have hinv : unpackBases (htWordBases l k) (packWotsWord l k d) =
      (List.range (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l)).map fun j =>
        let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
        if h : start + j < htL l then (d ⟨start + j, h⟩).val else 0 := by
    unfold packWotsWord
    apply unpackBases_packBases
    · simp [htWordBases]
    · intro i h1 h2
      have h1' : i < (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l) := by
        simpa only [List.length_map, List.length_range] using h1
      rw [getElem_map_range, getElem_htWordBases]
      have hcnt := htCnt_sum l hl
      have hidx : (if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + i < htL l := by
        split_ifs at h1' ⊢ <;> omega
      rw [dif_pos hidx]
      exact (d ⟨_, hidx⟩).isLt
  rw [hinv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj])]
  exact getElem_map_range _ _ j _

theorem listToWotsDigits_pack (l : Nat) (hl : l < D_LAYERS) (d : WotsDigits l)
    (q0 q1 q2 : Nat) :
    listToWotsDigits l
      (q0 * htWordRadix l 0 + packWotsWord l 0 d)
      (q1 * htWordRadix l 1 + packWotsWord l 1 d)
      (q2 * htWordRadix l 2 + packWotsWord l 2 d) = d := by
  funext ci; apply Fin.ext
  have h0 := packWotsWord_lt l 0 hl (by decide) d
  have h1 := packWotsWord_lt l 1 hl (by decide) d
  have h2 := packWotsWord_lt l 2 hl (by decide) d
  simp only [listToWotsDigits, unpackWotsWords,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hlen0 : (unpackBases (htWordBases l 0) (packWotsWord l 0 d)).length = htCnt0 l := by
    simp [unpackBases_length, htWordBases]
  have hlen1 : (unpackBases (htWordBases l 1) (packWotsWord l 1 d)).length = htCnt1 l := by
    simp [unpackBases_length, htWordBases]
  have hcnt := htCnt_sum l hl
  by_cases hc0 : ci.val < htCnt0 l
  · have hget : ((unpackBases (htWordBases l 0) (packWotsWord l 0 d) ++
        unpackBases (htWordBases l 1) (packWotsWord l 1 d)) ++
        unpackBases (htWordBases l 2) (packWotsWord l 2 d)).getD ci.val 0 =
        (unpackBases (htWordBases l 0) (packWotsWord l 0 d)).getD ci.val 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [hlen0, hlen1]; omega),
          List.getElem?_append_left (by omega)]
    rw [hget, getD_unpackBases_packWotsWord l 0 hl (by decide) d ci.val (by simpa using hc0)]
    dsimp only
    rw [dif_pos (by simp [ci.isLt])]
    have hfin : (⟨(if 0 = 0 then 0 else if 0 = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + ci.val, by simp [ci.isLt]⟩ : Fin (htL l)) = ci :=
      Fin.ext (by simp)
    rw [wotsDigits_val_eq d hfin]
    exact Nat.mod_eq_of_lt (d ci).isLt
  · by_cases hc1 : ci.val < htCnt0 l + htCnt1 l
    · have hj : ci.val - htCnt0 l < htCnt1 l := by omega
      have hget : ((unpackBases (htWordBases l 0) (packWotsWord l 0 d) ++
          unpackBases (htWordBases l 1) (packWotsWord l 1 d)) ++
          unpackBases (htWordBases l 2) (packWotsWord l 2 d)).getD ci.val 0 =
          (unpackBases (htWordBases l 1) (packWotsWord l 1 d)).getD (ci.val - htCnt0 l) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [hlen0, hlen1]; omega),
            List.getElem?_append_right (by omega), hlen0]
      rw [hget, getD_unpackBases_packWotsWord l 1 hl (by decide) d (ci.val - htCnt0 l) (by simpa using hj)]
      have hidx : htCnt0 l + (ci.val - htCnt0 l) = ci.val := by omega
      dsimp only
      rw [dif_pos (by simp [hidx, ci.isLt])]
      have hfin : (⟨(if 1 = 0 then 0 else if 1 = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + (ci.val - htCnt0 l), by simp [hidx, ci.isLt]⟩ : Fin (htL l)) = ci :=
        Fin.ext (by simp [hidx])
      rw [wotsDigits_val_eq d hfin]
      exact Nat.mod_eq_of_lt (d ci).isLt
    · have hj : ci.val - (htCnt0 l + htCnt1 l) < htCnt2 l := by have := ci.isLt; omega
      have hget : ((unpackBases (htWordBases l 0) (packWotsWord l 0 d) ++
          unpackBases (htWordBases l 1) (packWotsWord l 1 d)) ++
          unpackBases (htWordBases l 2) (packWotsWord l 2 d)).getD ci.val 0 =
          (unpackBases (htWordBases l 2) (packWotsWord l 2 d)).getD (ci.val - (htCnt0 l + htCnt1 l)) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [hlen0, hlen1]; omega),
            List.length_append, hlen0, hlen1]
      rw [hget, getD_unpackBases_packWotsWord l 2 hl (by decide) d (ci.val - (htCnt0 l + htCnt1 l)) (by simpa using hj)]
      have hidx : htCnt0 l + htCnt1 l + (ci.val - (htCnt0 l + htCnt1 l)) = ci.val := by omega
      dsimp only
      rw [dif_pos (by simp [hidx, ci.isLt])]
      have hfin : (⟨(if 2 = 0 then 0 else if 2 = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + (ci.val - (htCnt0 l + htCnt1 l)), by simp [hidx, ci.isLt]⟩ : Fin (htL l)) = ci :=
        Fin.ext (by simp [hidx])
      rw [wotsDigits_val_eq d hfin]
      exact Nat.mod_eq_of_lt (d ci).isLt

theorem packWotsWord_listToWotsDigits (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) (w0 w1 w2 : Nat) :
    packWotsWord l k (listToWotsDigits l w0 w1 w2) =
      (if k = 0 then w0 else if k = 1 then w1 else w2) % htWordRadix l k := by
  have hpos : ∀ b ∈ htWordBases l k, 0 < b := by
    intro b hb
    simp only [htWordBases, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨j, _, rfl⟩; exact htBase_pos l _
  have hlen0 : (unpackBases (htWordBases l 0) (w0 % htWordRadix l 0)).length = htCnt0 l := by
    simp [unpackBases_length, htWordBases]
  have hlen1 : (unpackBases (htWordBases l 1) (w1 % htWordRadix l 1)).length = htCnt1 l := by
    simp [unpackBases_length, htWordBases]
  have hlen2 : (unpackBases (htWordBases l 2) (w2 % htWordRadix l 2)).length = htCnt2 l := by
    simp [unpackBases_length, htWordBases]
  have hcnt := htCnt_sum l hl
  have hds :
      (List.range (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l)).map (fun j =>
        let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
        if h : start + j < htL l then (listToWotsDigits l w0 w1 w2 ⟨start + j, h⟩).val else 0) =
      unpackBases (htWordBases l k) ((if k = 0 then w0 else if k = 1 then w1 else w2) % htWordRadix l k) := by
    apply List.ext_getElem
    · simp [unpackBases_length, htWordBases]
    · intro j h1 h2
      have h1' : j < (if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l) := by
        simpa only [List.length_map, List.length_range] using h1
      rw [getElem_map_range]
      have hidx : (if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + j < htL l := by
        split_ifs at h1' ⊢ <;> omega
      rw [dif_pos hidx]
      simp only [listToWotsDigits, unpackWotsWords]
      have hlt_u := unpackBases_lt hpos ((if k = 0 then w0 else if k = 1 then w1 else w2) % htWordRadix l k) j
        h2 (by simp [htWordBases, h1'])
      have hbase_eq : (htWordBases l k)[j]'(by simp [htWordBases, h1']) =
          htBase l ((if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + j) := by
        simp [htWordBases]
      rw [hbase_eq] at hlt_u
      have hget : ((unpackBases (htWordBases l 0) (w0 % htWordRadix l 0) ++
          unpackBases (htWordBases l 1) (w1 % htWordRadix l 1)) ++
          unpackBases (htWordBases l 2) (w2 % htWordRadix l 2)).getD
            ((if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l) + j) 0 =
          (unpackBases (htWordBases l k)
            ((if k = 0 then w0 else if k = 1 then w1 else w2) % htWordRadix l k))[j]'h2 := by
        have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hk3 with rfl | rfl | rfl
        · simp only [↓reduceIte, Nat.zero_add] at h1' ⊢
          rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hlen0, hlen1]; omega),
              List.getElem?_append_left (by omega),
              List.getElem?_eq_getElem (by omega)]
          rfl
        · simp only [Nat.one_ne_zero, ↓reduceIte] at h1' ⊢
          rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp [hlen0, hlen1]; omega),
              List.getElem?_append_right (by omega), hlen0, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem (by omega)]
          rfl
        · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at h1' ⊢
          rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp [hlen0, hlen1]),
              List.length_append, hlen0, hlen1, Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem (by omega)]
          rfl
      rw [hget, Nat.mod_eq_of_lt hlt_u]
  dsimp only [packWotsWord]
  rw [hds, packBases_unpackBases, htWordBases_prod l k hl hk, Nat.mod_mod]

def wotsAcceptEquiv (l : Nat) (hl : l < D_LAYERS) :
    {a : BitVec 256 // (decodeHWots l a).isSome} ≃
      {d : WotsDigits l // ValidWots l d} × WotsFiber l where
  toFun a :=
    let w0 := ansWord a.1 0
    let w1 := ansWord a.1 1
    let w2 := ansWord a.1 2
    let w3 := ansWord a.1 3
    have hc : w3.toNat < htTHit l ∧ w0.toNat < htWordLim l 0 ∧
        w1.toNat < htWordLim l 1 ∧ w2.toNat < htWordLim l 2 ∧
        ValidWots l (listToWotsDigits l w0.toNat w1.toNat w2.toNat) := by
      have ha := a.2; unfold decodeHWots at ha; dsimp only at ha
      split_ifs at ha with h1 h2
      · exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩
      · simp at ha
      · simp at ha
    (⟨listToWotsDigits l w0.toNat w1.toNat w2.toNat, hc.2.2.2.2⟩,
     (⟨w0.toNat / htWordRadix l 0, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc.2.1)⟩,
      ⟨w1.toNat / htWordRadix l 1, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc.2.2.1)⟩,
      ⟨w2.toNat / htWordRadix l 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc.2.2.2.1)⟩,
      ⟨w3.toNat, hc.1⟩))
  invFun p :=
    let d := p.1.1; let q0 := p.2.1; let q1 := p.2.2.1; let q2 := p.2.2.2.1; let w3v := p.2.2.2.2
    let w0 : BitVec 64 := BitVec.ofNat 64 (q0.val * htWordRadix l 0 + packWotsWord l 0 d)
    let w1 : BitVec 64 := BitVec.ofNat 64 (q1.val * htWordRadix l 1 + packWotsWord l 1 d)
    let w2 : BitVec 64 := BitVec.ofNat 64 (q2.val * htWordRadix l 2 + packWotsWord l 2 d)
    let w3 : BitVec 64 := BitVec.ofNat 64 w3v.val
    let a : BitVec 256 := bitVec256Equiv4.symm (w0, w1, w2, w3)
    ⟨a, by
      have hr0 := packWotsWord_lt l 0 hl (by decide) d
      have hr1 := packWotsWord_lt l 1 hl (by decide) d
      have hr2 := packWotsWord_lt l 2 hl (by decide) d
      have hlim : ∀ k < 3, htWordLim l k ≤ 2 ^ 64 := fun k _ => by
        unfold htWordLim htWordQ; exact Nat.div_mul_le_self _ _
      have hw0_lt : q0.val * htWordRadix l 0 + packWotsWord l 0 d < htWordLim l 0 := by
        calc _ < (q0.val + 1) * htWordRadix l 0 := by linarith
          _ ≤ htWordQ l 0 * htWordRadix l 0 := Nat.mul_le_mul_right _ q0.isLt
      have hw1_lt : q1.val * htWordRadix l 1 + packWotsWord l 1 d < htWordLim l 1 := by
        calc _ < (q1.val + 1) * htWordRadix l 1 := by linarith
          _ ≤ htWordQ l 1 * htWordRadix l 1 := Nat.mul_le_mul_right _ q1.isLt
      have hw2_lt : q2.val * htWordRadix l 2 + packWotsWord l 2 d < htWordLim l 2 := by
        calc _ < (q2.val + 1) * htWordRadix l 2 := by linarith
          _ ≤ htWordQ l 2 * htWordRadix l 2 := Nat.mul_le_mul_right _ q2.isLt
      have hw3_lt : w3v.val < 2 ^ 64 := lt_trans w3v.isLt (htTHit_lt l hl)
      unfold decodeHWots
      rw [show ansWord a 0 = w0 from ansWord_symm_0 w0 w1 w2 w3,
          show ansWord a 1 = w1 from ansWord_symm_1 w0 w1 w2 w3,
          show ansWord a 2 = w2 from ansWord_symm_2 w0 w1 w2 w3,
          show ansWord a 3 = w3 from ansWord_symm_3 w0 w1 w2 w3]
      dsimp only
      have h0n : w0.toNat = q0.val * htWordRadix l 0 + packWotsWord l 0 d := by
        dsimp only [w0]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hw0_lt (hlim 0 (by decide)))]
      have h1n : w1.toNat = q1.val * htWordRadix l 1 + packWotsWord l 1 d := by
        dsimp only [w1]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hw1_lt (hlim 1 (by decide)))]
      have h2n : w2.toNat = q2.val * htWordRadix l 2 + packWotsWord l 2 d := by
        dsimp only [w2]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hw2_lt (hlim 2 (by decide)))]
      have h3n : w3.toNat = w3v.val := by
        dsimp only [w3]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw3_lt]
      rw [h0n, h1n, h2n, h3n, listToWotsDigits_pack l hl]
      simp [w3v.isLt, hw0_lt, hw1_lt, hw2_lt]; exact p.1.2⟩
  left_inv a := by
    apply Subtype.ext; apply bitVec256Equiv4.injective
    rw [bitVec256Equiv4.apply_symm_apply]
    simp only [bitVec256Equiv4, Equiv.coe_fn_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [packWotsWord_listToWotsDigits l 0 hl (by decide)]
      simp only [↓reduceIte, Nat.mul_comm _ (htWordRadix l 0), Nat.div_add_mod,
        Nat.mod_eq_of_lt (ansWord a.1 0).isLt]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [packWotsWord_listToWotsDigits l 1 hl (by decide)]
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_comm _ (htWordRadix l 1), Nat.div_add_mod,
        Nat.mod_eq_of_lt (ansWord a.1 1).isLt]
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
      rw [packWotsWord_listToWotsDigits l 2 hl (by decide)]
      simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
        Nat.mul_comm _ (htWordRadix l 2), Nat.div_add_mod,
        Nat.mod_eq_of_lt (ansWord a.1 2).isLt]
    · apply BitVec.eq_of_toNat_eq; simp
  right_inv p := by
    rcases p with ⟨⟨d, hd⟩, ⟨q0, q1, q2, w3v⟩⟩
    have hr0 := packWotsWord_lt l 0 hl (by decide) d
    have hr1 := packWotsWord_lt l 1 hl (by decide) d
    have hr2 := packWotsWord_lt l 2 hl (by decide) d
    have hlim : ∀ k < 3, htWordLim l k ≤ 2 ^ 64 := fun k _ => by
      unfold htWordLim htWordQ; exact Nat.div_mul_le_self _ _
    have hw0_lt : q0.val * htWordRadix l 0 + packWotsWord l 0 d < 2 ^ 64 :=
      lt_of_lt_of_le (by calc _ < (q0.val + 1) * htWordRadix l 0 := by linarith
        _ ≤ htWordQ l 0 * htWordRadix l 0 := Nat.mul_le_mul_right _ q0.isLt) (hlim 0 (by decide))
    have hw1_lt : q1.val * htWordRadix l 1 + packWotsWord l 1 d < 2 ^ 64 :=
      lt_of_lt_of_le (by calc _ < (q1.val + 1) * htWordRadix l 1 := by linarith
        _ ≤ htWordQ l 1 * htWordRadix l 1 := Nat.mul_le_mul_right _ q1.isLt) (hlim 1 (by decide))
    have hw2_lt : q2.val * htWordRadix l 2 + packWotsWord l 2 d < 2 ^ 64 :=
      lt_of_lt_of_le (by calc _ < (q2.val + 1) * htWordRadix l 2 := by linarith
        _ ≤ htWordQ l 2 * htWordRadix l 2 := Nat.mul_le_mul_right _ q2.isLt) (hlim 2 (by decide))
    have hw3_lt : w3v.val < 2 ^ 64 := lt_trans w3v.isLt (htTHit_lt l hl)
    have h0n : (ansWord (bitVec256Equiv4.symm
        (BitVec.ofNat 64 (q0.val * htWordRadix l 0 + packWotsWord l 0 d),
         BitVec.ofNat 64 (q1.val * htWordRadix l 1 + packWotsWord l 1 d),
         BitVec.ofNat 64 (q2.val * htWordRadix l 2 + packWotsWord l 2 d),
         BitVec.ofNat 64 w3v.val)) 0).toNat = q0.val * htWordRadix l 0 + packWotsWord l 0 d := by
      rw [ansWord_symm_0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw0_lt]
    have h1n : (ansWord (bitVec256Equiv4.symm
        (BitVec.ofNat 64 (q0.val * htWordRadix l 0 + packWotsWord l 0 d),
         BitVec.ofNat 64 (q1.val * htWordRadix l 1 + packWotsWord l 1 d),
         BitVec.ofNat 64 (q2.val * htWordRadix l 2 + packWotsWord l 2 d),
         BitVec.ofNat 64 w3v.val)) 1).toNat = q1.val * htWordRadix l 1 + packWotsWord l 1 d := by
      rw [ansWord_symm_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw1_lt]
    have h2n : (ansWord (bitVec256Equiv4.symm
        (BitVec.ofNat 64 (q0.val * htWordRadix l 0 + packWotsWord l 0 d),
         BitVec.ofNat 64 (q1.val * htWordRadix l 1 + packWotsWord l 1 d),
         BitVec.ofNat 64 (q2.val * htWordRadix l 2 + packWotsWord l 2 d),
         BitVec.ofNat 64 w3v.val)) 2).toNat = q2.val * htWordRadix l 2 + packWotsWord l 2 d := by
      rw [ansWord_symm_2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw2_lt]
    have h3n : (ansWord (bitVec256Equiv4.symm
        (BitVec.ofNat 64 (q0.val * htWordRadix l 0 + packWotsWord l 0 d),
         BitVec.ofNat 64 (q1.val * htWordRadix l 1 + packWotsWord l 1 d),
         BitVec.ofNat 64 (q2.val * htWordRadix l 2 + packWotsWord l 2 d),
         BitVec.ofNat 64 w3v.val)) 3).toNat = w3v.val := by
      rw [ansWord_symm_3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw3_lt]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply Subtype.ext; dsimp only; rw [h0n, h1n, h2n, listToWotsDigits_pack l hl]
    · apply Fin.ext; dsimp only; rw [h0n, Nat.mul_comm q0.val _,
        Nat.mul_add_div (htWordRadix_pos l 0 hl (by decide)), Nat.div_eq_of_lt hr0, Nat.add_zero]
    · apply Fin.ext; dsimp only; rw [h1n, Nat.mul_comm q1.val _,
        Nat.mul_add_div (htWordRadix_pos l 1 hl (by decide)), Nat.div_eq_of_lt hr1, Nat.add_zero]
    · apply Fin.ext; dsimp only; rw [h2n, Nat.mul_comm q2.val _,
        Nat.mul_add_div (htWordRadix_pos l 2 hl (by decide)), Nat.div_eq_of_lt hr2, Nat.add_zero]
    · apply Fin.ext; dsimp only; rw [h3n]

theorem wotsAcceptEquiv_fst (l : Nat) (hl : l < D_LAYERS)
    (a : {a : BitVec 256 // (decodeHWots l a).isSome}) :
    decodeHWots l a.1 = some (wotsAcceptEquiv l hl a).1.1 := by
  have ha := a.2
  unfold decodeHWots at ha ⊢
  dsimp only [wotsAcceptEquiv, Equiv.coe_fn_mk] at ha ⊢
  split_ifs at ha ⊢ with h1 h2
  · rfl
  · simp at ha
  · simp at ha

/-! ### 5. Exact Valid WOTS+C Codeword Counts `N_HTX 0..3` via Fast Pure-`List` Sliding-Window DP -/

def N_HTX : Nat → Nat
  | 0 => 3844203776177791836036407927373648
  | 1 => 3052171143555791402038484106439171
  | 2 => 3134819283431693523402763143897146
  | _ => 3122067368059369496335793912477358

/-- Fast O(maxS) pure-`List` sliding-window convolution (matching `Bgs4/Codebook.lean`). -/
def convWinGo (rem pref : Nat) (front back : List Nat) (lag : Nat) (acc : List Nat) : List Nat :=
  match rem with
  | 0 => acc.reverse
  | rem + 1 =>
    let x := front.headD 0
    let p1 := pref + x
    if lag > 0 then
      convWinGo rem p1 front.tail back (lag - 1) (p1 :: acc)
    else
      let y := back.headD 0
      let p2 := p1 - y
      convWinGo rem p2 front.tail back.tail 0 (p2 :: acc)

def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    unfold convSpec; rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ k ∈ Finset.range w, (if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, Nat.zero_add]; rfl

theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else convSpec w f s + f (s + 1) - (if w ≤ s + 1 then f (s + 1 - w) else 0) := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, convSpec]
    have hbal :
        (∑ d ∈ Finset.range (w + 1), if d ≤ s + 1 then f (s + 1 - d) else 0) +
          (if w + 1 ≤ s + 1 then f (s + 1 - (w + 1)) else 0) =
        (∑ d ∈ Finset.range (w + 1), if d ≤ s then f (s - d) else 0) + f (s + 1) := by
      rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then f (s + 1 - d) else 0) (w + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl; intro d _
      by_cases hd : d ≤ s
      · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
      · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]
    omega

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0; rw [Nat.add_zero] at h; rw [← h]
  cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by rw [List.tail_drop]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc _ _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        simp only [show w - 0 > 0 by omega, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      have hlag' : w - k - 1 = w - (k + 1) := by omega
      rw [hback, hlag']
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w + 1) = cur.drop (k + 1 - w) := by
        rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      rw [hback]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

/-- Pure-`List` shift-subtract helper: `res[s] = a[s] - (if sh ≤ s then b[s - sh] else 0) + (if sh ≤ s then c[s - sh] else 0)`. -/
def shiftCombineGo (rem : Nat) (a b c : List Nat) (lag : Nat) (acc : List Nat) : List Nat :=
  match rem with
  | 0 => acc.reverse
  | rem + 1 =>
    let av := a.headD 0
    if lag > 0 then
      shiftCombineGo rem a.tail b c (lag - 1) (av :: acc)
    else
      let v := av - b.headD 0 + c.headD 0
      shiftCombineGo rem a.tail b.tail c.tail 0 (v :: acc)

def shiftCombine (sh maxS : Nat) (a b c : List Nat) : List Nat :=
  shiftCombineGo (maxS + 1) a b c sh []

private theorem shiftCombineGo_spec (sh : Nat) (a b c : List Nat) (fa fb fc : Nat → Nat)
    (ha : ∀ s, a.getD s 0 = fa s) (hb : ∀ s, b.getD s 0 = fb s) (hc : ∀ s, c.getD s 0 = fc s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 =
        if sh ≤ i then fa i - fb (i - sh) + fc (i - sh) else fa i) →
      let res := shiftCombineGo rem (a.drop k) (b.drop (k - sh)) (c.drop (k - sh)) (sh - k) acc
      res.length = k + rem ∧
      ∀ i < k + rem, res.getD i 0 =
        if sh ≤ i then fa i - fb (i - sh) + fc (i - sh) else fa i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc
    simp only [shiftCombineGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc
    simp only [shiftCombineGo, headD_drop, tail_drop, ha, hb, hc]
    have hacc' : ∀ (v : Nat),
        v = (if sh ≤ k then fa k - fb (k - sh) + fc (k - sh) else fa k) →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 =
          if sh ≤ i then fa i - fb (i - sh) + fc (i - sh) else fa i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq; simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : sh - k > 0
    · simp only [hlag, ↓reduceIte]
      have hb1 : b.drop (k - sh) = b.drop (k + 1 - sh) := by
        rw [show k - sh = 0 by omega, show k + 1 - sh = 0 by omega]
      have hc1 : c.drop (k - sh) = c.drop (k + 1 - sh) := by
        rw [show k - sh = 0 by omega, show k + 1 - sh = 0 by omega]
      rw [hb1, hc1, show sh - k - 1 = sh - (k + 1) by omega]
      have hres := ih (k + 1) (fa k :: acc) (by simp [hlen])
        (hacc' _ (by simp [show ¬ sh ≤ k by omega]))
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte]
      have hb1 : b.drop (k - sh + 1) = b.drop (k + 1 - sh) := by rw [show k - sh + 1 = k + 1 - sh by omega]
      have hc1 : c.drop (k - sh + 1) = c.drop (k + 1 - sh) := by rw [show k - sh + 1 = k + 1 - sh by omega]
      rw [hb1, hc1]
      have hres := ih (k + 1) ((fa k - fb (k - sh) + fc (k - sh)) :: acc) (by simp [hlen])
        (hacc' _ (by simp [show sh ≤ k by omega]))
      rw [show sh - (k + 1) = 0 by omega] at hres
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem shiftCombine_spec (sh maxS : Nat) (a b c : List Nat) (fa fb fc : Nat → Nat)
    (ha : ∀ s ≤ maxS, a.getD s 0 = fa s) (ha0 : ∀ s > maxS, a.getD s 0 = 0)
    (hb : ∀ s ≤ maxS, b.getD s 0 = fb s) (hb0 : ∀ s > maxS, b.getD s 0 = 0)
    (hc : ∀ s ≤ maxS, c.getD s 0 = fc s) (hc0 : ∀ s > maxS, c.getD s 0 = 0) :
    (shiftCombine sh maxS a b c).length = maxS + 1 ∧
      ∀ s ≤ maxS, (shiftCombine sh maxS a b c).getD s 0 =
        if sh ≤ s then fa s - fb (s - sh) + fc (s - sh) else fa s := by
  let ga s := if s ≤ maxS then fa s else 0
  let gb s := if s ≤ maxS then fb s else 0
  let gc s := if s ≤ maxS then fc s else 0
  have hga : ∀ s, a.getD s 0 = ga s := fun s => by
    by_cases h : s ≤ maxS
    · rw [ha s h]; simp [ga, h]
    · rw [ha0 s (by omega)]; simp [ga, h]
  have hgb : ∀ s, b.getD s 0 = gb s := fun s => by
    by_cases h : s ≤ maxS
    · rw [hb s h]; simp [gb, h]
    · rw [hb0 s (by omega)]; simp [gb, h]
  have hgc : ∀ s, c.getD s 0 = gc s := fun s => by
    by_cases h : s ≤ maxS
    · rw [hc s h]; simp [gc, h]
    · rw [hc0 s (by omega)]; simp [gc, h]
  have hgo := shiftCombineGo_spec sh a b c ga gb gc hga hgb hgc (maxS + 1) 0 [] rfl (by intro i hi; cases hi)
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [shiftCombine, hgo.2 s (by omega)]
  by_cases hsh : sh ≤ s
  · simp [hsh, ga, gb, gc, hs, show s - sh ≤ maxS by omega]
  · simp [hsh, ga, hs]

/-- Pure-`List` DP step for one heterogeneous WOTS chain of base `b ≥ 2`. -/
def stepWotsList (b maxS : Nat) (p0 p1 : List Nat) : List Nat × List Nat :=
  let c0 := convWin b maxS p0
  let c1 := convWin b maxS p1
  let n0 := shiftCombine (b - 2) maxS c0 p0 []
  let n1 := shiftCombine (b - 2) maxS c1 p1 p0
  (n0, n1)

def wotsDpList (l maxS : Nat) : Nat → List Nat × List Nat
  | 0 => ([1] ++ List.replicate maxS 0, [1] ++ List.replicate maxS 0)
  | k + 1 =>
    let (p0, p1) := wotsDpList l maxS k
    stepWotsList (htBase l k) maxS p0 p1

def wotsSpecCount (l k s : Nat) (allowOne : Bool) : Nat :=
  (Finset.univ.filter fun d : (i : Fin k) → Fin (htBase l i.val) =>
    (∑ i : Fin k, (d i).val) = s ∧
    (Finset.univ.filter fun i : Fin k => (d i).val = htBase l i.val - 2).card ≤
      if allowOne then 1 else 0).card

private theorem wotsSpecCount_zero (l s : Nat) (allowOne : Bool) :
    wotsSpecCount l 0 s allowOne = if s = 0 then 1 else 0 := by
  unfold wotsSpecCount
  by_cases hs : s = 0
  · subst hs; simp [Finset.filter_true_of_mem]
  · simp [hs, Ne.symm hs]

private theorem wotsSpecCount_succ (l k s : Nat) (hb : 2 ≤ htBase l k) :
    wotsSpecCount l (k + 1) s false =
      convSpec (htBase l k) (fun t => wotsSpecCount l k t false) s -
        (if htBase l k - 2 ≤ s then wotsSpecCount l k (s - (htBase l k - 2)) false else 0) ∧
    wotsSpecCount l (k + 1) s true =
      convSpec (htBase l k) (fun t => wotsSpecCount l k t true) s -
        (if htBase l k - 2 ≤ s then wotsSpecCount l k (s - (htBase l k - 2)) true else 0) +
        (if htBase l k - 2 ≤ s then wotsSpecCount l k (s - (htBase l k - 2)) false else 0) := by
  let e : ((i : Fin (k + 1)) → Fin (htBase l i.val)) ≃
      ((i : Fin k) → Fin (htBase l i.val)) × Fin (htBase l k) :=
    { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun f => by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by ext <;> simp }
  have hcard_split : ∀ (allowOne : Bool),
      wotsSpecCount l (k + 1) s allowOne =
        ∑ d : Fin (htBase l k),
          if d.val = htBase l k - 2 then
            if allowOne then (if d.val ≤ s then wotsSpecCount l k (s - d.val) false else 0) else 0
          else
            if d.val ≤ s then wotsSpecCount l k (s - d.val) allowOne else 0 := by
    intro allowOne; unfold wotsSpecCount
    rw [← Finset.card_map e.toEmbedding]
    have hmap :
        (Finset.univ.filter fun f : (i : Fin (k + 1)) → Fin (htBase l i.val) =>
          (∑ i : Fin (k + 1), (f i).val) = s ∧
          (Finset.univ.filter fun i : Fin (k + 1) => (f i).val = htBase l i.val - 2).card ≤
            if allowOne then 1 else 0).map e.toEmbedding =
        Finset.univ.biUnion fun d : Fin (htBase l k) =>
          (Finset.univ.filter fun g : (i : Fin k) → Fin (htBase l i.val) =>
            (∑ i : Fin k, (g i).val) + d.val = s ∧
            (Finset.univ.filter fun i : Fin k => (g i).val = htBase l i.val - 2).card +
              (if d.val = htBase l k - 2 then 1 else 0) ≤ if allowOne then 1 else 0).map
            ⟨fun g => (g, d), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨g, d⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨f, ⟨hsum, hcnt⟩, hf⟩
        have hfg : (fun i : Fin k => f i.castSucc) = g := (Prod.mk.inj hf).1
        have hfd : f (Fin.last k) = d := (Prod.mk.inj hf).2
        refine ⟨d, g, ⟨?_, ?_⟩, rfl⟩
        · rw [Fin.sum_univ_castSucc] at hsum; rw [← hfg, ← hfd]; exact hsum
        · have hfc : (Finset.univ.filter fun i : Fin (k + 1) => (f i).val = htBase l i.val - 2).card =
              (Finset.univ.filter fun i : Fin k => (g i).val = htBase l i.val - 2).card +
              (if d.val = htBase l k - 2 then 1 else 0) := by
            rw [← hfg, ← hfd, Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; simp
          omega
      · rintro ⟨d', g', ⟨hsum, hcnt⟩, hgd⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgd
        refine ⟨e.symm (g', d'), ⟨?_, ?_⟩, e.apply_symm_apply (g', d')⟩
        · rw [Fin.sum_univ_castSucc]; simpa [e] using hsum
        · rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; simpa [e] using hcnt
    rw [hmap, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro d _; rw [Finset.card_map]
      by_cases hd : d.val = htBase l k - 2
      · simp only [hd, ↓reduceIte]
        cases allowOne
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro g _; omega
        · simp only [↓reduceIte]
          by_cases hle : htBase l k - 2 ≤ s
          · simp only [hle, ↓reduceIte]; congr 1; ext g
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [hle, ↓reduceIte]; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro g _; omega
      · simp only [hd, ↓reduceIte]
        by_cases hle : d.val ≤ s
        · simp only [hle, ↓reduceIte]; congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [hle, ↓reduceIte]; apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro g _; omega
    · intro d1 _ d2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).2.symm
  have hconv_split : ∀ (f : Nat → Nat),
      convSpec (htBase l k) f s =
        (∑ d ∈ (Finset.univ : Finset (Fin (htBase l k))).filter (fun d => d.val ≠ htBase l k - 2),
          if d.val ≤ s then f (s - d.val) else 0) +
        (if htBase l k - 2 ≤ s then f (s - (htBase l k - 2)) else 0) := by
    intro f; unfold convSpec; rw [← Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin (htBase l k) => d.val ≠ htBase l k - 2)]
    congr 1
    have hsing : Finset.univ.filter (fun d : Fin (htBase l k) => ¬ d.val ≠ htBase l k - 2) =
        {⟨htBase l k - 2, by omega⟩} := by ext d; simp [Fin.ext_iff]
    rw [hsing, Finset.sum_singleton]
  constructor
  · rw [hcard_split false, hconv_split, Nat.add_sub_cancel]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin (htBase l k) => d.val ≠ htBase l k - 2)]
    have hzero : ∑ d ∈ Finset.univ.filter (fun d : Fin (htBase l k) => ¬ d.val ≠ htBase l k - 2),
        (if d.val = htBase l k - 2 then
          if false = true then (if d.val ≤ s then wotsSpecCount l k (s - d.val) false else 0) else 0
        else (if d.val ≤ s then wotsSpecCount l k (s - d.val) false else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      have : d.val = htBase l k - 2 := by simpa using (Finset.mem_filter.mp hd).2
      simp [this]
    rw [hzero, Nat.add_zero]
    apply Finset.sum_congr rfl; intro d hd
    simp [(Finset.mem_filter.mp hd).2]
  · rw [hcard_split true, hconv_split, Nat.add_sub_cancel]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin (htBase l k) => d.val ≠ htBase l k - 2)]
    congr 1
    · apply Finset.sum_congr rfl; intro d hd; simp [(Finset.mem_filter.mp hd).2]
    · have hsing : Finset.univ.filter (fun d : Fin (htBase l k) => ¬ d.val ≠ htBase l k - 2) =
          {⟨htBase l k - 2, by omega⟩} := by ext d; simp [Fin.ext_iff]
      rw [hsing, Finset.sum_singleton]; simp

theorem wotsDpList_spec (l maxS : Nat) :
    ∀ k, (wotsDpList l maxS k).1.length = maxS + 1 ∧
         (wotsDpList l maxS k).2.length = maxS + 1 ∧
         (∀ s ≤ maxS, (wotsDpList l maxS k).1.getD s 0 = wotsSpecCount l k s false) ∧
         (∀ s ≤ maxS, (wotsDpList l maxS k).2.getD s 0 = wotsSpecCount l k s true) := by
  intro k
  induction k with
  | zero =>
    have hz : ∀ s ≤ maxS, (([1] ++ List.replicate maxS 0) : List Nat).getD s 0 = if s = 0 then 1 else 0 := by
      intro s hs; cases s with
      | zero => simp
      | succ s' =>
        simp [List.getD_eq_getElem?_getD, show s' < maxS by omega]
    refine ⟨by simp [wotsDpList], by simp [wotsDpList],
      fun s hs => by rw [wotsSpecCount_zero]; exact hz s hs,
      fun s hs => by rw [wotsSpecCount_zero]; exact hz s hs⟩
  | succ k ih =>
    obtain ⟨hl0, hl1, h0, h1⟩ := ih
    have h0_out : ∀ s > maxS, (wotsDpList l maxS k).1.getD s 0 = 0 := fun s hs => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (wotsDpList l maxS k).1.length ≤ s)]
    have h1_out : ∀ s > maxS, (wotsDpList l maxS k).2.getD s 0 = 0 := fun s hs => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (wotsDpList l maxS k).2.length ≤ s)]
    have hb := htBase_ge_two l k
    have hc0 := convWin_spec (htBase l k) maxS (htBase_pos l k) (wotsDpList l maxS k).1 _ h0 h0_out
    have hc1 := convWin_spec (htBase l k) maxS (htBase_pos l k) (wotsDpList l maxS k).2 _ h1 h1_out
    have hc0_out : ∀ s > maxS, (convWin (htBase l k) maxS (wotsDpList l maxS k).1).getD s 0 = 0 := fun s hs => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (convWin (htBase l k) maxS (wotsDpList l maxS k).1).length ≤ s)]
    have hc1_out : ∀ s > maxS, (convWin (htBase l k) maxS (wotsDpList l maxS k).2).getD s 0 = 0 := fun s hs => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (convWin (htBase l k) maxS (wotsDpList l maxS k).2).length ≤ s)]
    have hn0 := shiftCombine_spec (htBase l k - 2) maxS
      (convWin (htBase l k) maxS (wotsDpList l maxS k).1) (wotsDpList l maxS k).1 []
      _ _ (fun _ => 0) hc0.2 hc0_out h0 h0_out (fun _ _ => rfl) (fun _ _ => rfl)
    have hn1 := shiftCombine_spec (htBase l k - 2) maxS
      (convWin (htBase l k) maxS (wotsDpList l maxS k).2) (wotsDpList l maxS k).2 (wotsDpList l maxS k).1
      _ _ _ hc1.2 hc1_out h1 h1_out h0 h0_out
    refine ⟨hn0.1, hn1.1, fun s hs => ?_, fun s hs => ?_⟩
    · simp only [wotsDpList, stepWotsList]
      rw [hn0.2 s hs, (wotsSpecCount_succ l k s hb).1]
      split_ifs <;> omega
    · simp only [wotsDpList, stepWotsList]
      rw [hn1.2 s hs, (wotsSpecCount_succ l k s hb).2]
      split_ifs <;> omega

theorem wotsDpList_eval_eq (l : Nat) (hl : l < D_LAYERS) :
    (wotsDpList l (htV l) (htL l)).2.getD (htV l) 0 = N_HTX l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide +kernel

theorem card_validWots (l : Nat) (hl : l < D_LAYERS) :
    Fintype.card {d : WotsDigits l // ValidWots l d} = N_HTX l := by
  rw [Fintype.card_subtype]
  change wotsSpecCount l (htL l) (htV l) true = N_HTX l
  rw [← (wotsDpList_spec l (htV l) (htL l)).2.2.2 (htV l) le_rfl]
  exact wotsDpList_eval_eq l hl

theorem card_decodeHWots_some (l : Nat) (hl : l < D_LAYERS) :
    Fintype.card {a : BitVec 256 // (decodeHWots l a).isSome} = N_HTX l * htFiber l := by
  rw [Fintype.card_congr (wotsAcceptEquiv l hl), Fintype.card_prod, card_validWots l hl]
  simp only [WotsFiber, Fintype.card_prod, Fintype.card_fin, htFiber]
  ring

def hmsgOutEquiv : HMsgOut ≃ Fin HT_INST × BitVec PATH_BITS × (Fin R_MID → Fin N_MID) × Fin N_TERM where
  toFun o := (o.pos, o.path53, o.midRanks, o.termRank)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

instance : Fintype HMsgOut := Fintype.ofEquiv _ hmsgOutEquiv.symm

theorem card_decodeHMsg_some :
    Fintype.card {a : BitVec 256 // (decodeHMsg a).isSome} =
      HT_INST * 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM * T_GATE * Q2_HMSG * Q3_HMSG := by
  rw [Fintype.card_congr hmsgAcceptEquiv, Fintype.card_prod]
  have hout : Fintype.card HMsgOut = HT_INST * 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM := by
    rw [Fintype.card_congr hmsgOutEquiv]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bitVec]
    ring
  rw [hout]
  simp only [HMsgFiber, Fintype.card_prod, Fintype.card_fin]
  ring

end ShrincsGolfCandidate.Cubic3S.Codebook
