import ShrincsGolfCandidate.Wct5.Machine.UnpackWords
import ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackFields
open RiscvZkvm.Rv64 ShrincsGolfCandidate.Wct5
set_option maxRecDepth 12000

private theorem slice {w : Nat} (b : BitVec w) (s n t k : Nat) (h : t+k ≤ n) :
    (b.extractLsb' s n).extractLsb' t k = b.extractLsb' (s+t) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show t+i<n by omega, Nat.add_assoc]

private def top (a : Word) := a.extractLsb' 19 45

private theorem quot0 (a : Word) : (Unpack.hiQuot a 0).toNat = (top a).toNat := by
  unfold Unpack.hiQuot top
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  rw [Nat.mod_eq_of_lt]
  exact BitVec.toNat_ushiftRight_lt a 19 (by decide)

private theorem quotS (a : Word) (k : Nat) : (Unpack.hiQuot a (k+1)).toNat = (Unpack.hiQuot a k).toNat / 120 := by
  simp [Unpack.hiQuot, rv64_divu]

private theorem digitNat (a : Word) (k : Nat) : (Unpack.hiDigit a k).toNat = (Unpack.hiQuot a k).toNat % 120 := by
  simp [Unpack.hiDigit, rv64_remu]

private theorem parts {w : Nat} (hw : w = 8 ∨ w = 12) (hi : Nat) (lo : BitVec 16) :
    BitVec.ofNat (w+16) (lo.toNat + 65536*hi) = BitVec.ofNat w hi ++ lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.pow_add]
  rcases hw with rfl | rfl <;> omega

private theorem ftsWord (a : Word) (lo : BitVec 16) :
    R117CounterCodec.ftsFrom (top a) lo = (Unpack.hiQuot a 5).setWidth 12 ++ lo := by
  change BitVec.ofNat 28 (lo.toNat + 65536 * ((((((top a).toNat / 120) / 120) / 120) / 120) / 120)) = _
  rw [← quot0, ← quotS, ← quotS, ← quotS, ← quotS, ← quotS]
  exact parts (Or.inr rfl) _ lo

private theorem htWord (a : Word) (lo : Fin 5 → BitVec 16) (l : Fin 5) :
    R117CounterCodec.htFrom (top a) lo l = (Unpack.hiDigit a l.val).setWidth 8 ++ lo l := by
  fin_cases l
  · change BitVec.ofNat 24 ((lo 0).toNat + 65536 * ((top a).toNat % 120)) = _
    calc
      _ = BitVec.ofNat 24 ((lo 0).toNat + 65536 * (Unpack.hiDigit a 0).toNat) := by
        simp only [digitNat, quot0]
      _ = _ := parts (Or.inl rfl) _ (lo 0)
  · change BitVec.ofNat 24 ((lo 1).toNat + 65536 * (((top a).toNat / 120) % 120)) = _
    calc
      _ = BitVec.ofNat 24 ((lo 1).toNat + 65536 * (Unpack.hiDigit a 1).toNat) := by
        simp only [digitNat, quotS, quot0]
      _ = _ := parts (Or.inl rfl) _ (lo 1)
  · change BitVec.ofNat 24 ((lo 2).toNat + 65536 * ((((top a).toNat / 120) / 120) % 120)) = _
    calc
      _ = BitVec.ofNat 24 ((lo 2).toNat + 65536 * (Unpack.hiDigit a 2).toNat) := by
        simp only [digitNat, quotS, quot0]
      _ = _ := parts (Or.inl rfl) _ (lo 2)
  · change BitVec.ofNat 24 ((lo 3).toNat + 65536 * (((((top a).toNat / 120) / 120) / 120) % 120)) = _
    calc
      _ = BitVec.ofNat 24 ((lo 3).toNat + 65536 * (Unpack.hiDigit a 3).toNat) := by
        simp only [digitNat, quotS, quot0]
      _ = _ := parts (Or.inl rfl) _ (lo 3)
  · change BitVec.ofNat 24 ((lo 4).toNat + 65536 * ((((((top a).toNat / 120) / 120) / 120) / 120) % 120)) = _
    calc
      _ = BitVec.ofNat 24 ((lo 4).toNat + 65536 * (Unpack.hiDigit a 4).toNat) := by
        simp only [digitNat, quotS, quot0]
      _ = _ := parts (Or.inl rfl) _ (lo 4)

private theorem shortDigit (a : Word) (l : Nat) :
    Unpack.hiDigit a l = ((Unpack.hiDigit a l).setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, digitNat]
  omega

private theorem shortQuot (a : Word) :
    Unpack.hiQuot a 5 = ((Unpack.hiQuot a 5).setWidth 12).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, quotS, quot0]
  have h := (top a).isLt
  omega

theorem low19_legacy0 (a m : Word) :
    (Unpack.legacy0 a m).extractLsb' 0 19 = a.extractLsb' 0 19 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Unpack.legacy0, Unpack.lowBits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.zero_add]
  interval_cases i <;> norm_num

private def raw0 (a m : Word) (q : BitVec 12) : Word :=
  Unpack.lowBits a 19 ||| ((Unpack.lowBits m 16) <<< 19) ||| ((q.setWidth 64) <<< 35) ||| ((m >>> 16) <<< 48)
private def raw1 (m n : Word) (d : Fin 5 → BitVec 8) : Word :=
  ((d 0).setWidth 64) ||| (Unpack.lowBits (m >>> 32) 16 <<< 8) ||| (((d 1).setWidth 64) <<< 24) |||
    ((m >>> 48) <<< 32) ||| (((d 2).setWidth 64) <<< 48) ||| (n <<< 56)
private def raw2 (n : Word) (d : Fin 5 → BitVec 8) : Word :=
  Unpack.lowBits (n >>> 8) 8 ||| (((d 3).setWidth 64) <<< 8) ||| (Unpack.lowBits (n >>> 16) 16 <<< 16) ||| (((d 4).setWidth 64) <<< 32)


private def digits (a : Word) (i : Fin 5) : BitVec 8 := (Unpack.hiDigit a i.val).setWidth 8

private theorem raw0_eq (a m : Word) : Unpack.legacy0 a m = raw0 a m ((Unpack.hiQuot a 5).setWidth 12) := by
  simp only [Unpack.legacy0, raw0, ← shortQuot]
private theorem raw1_eq (a m n : Word) : Unpack.legacy1 a m n = raw1 m n (digits a) := by
  simp only [Unpack.legacy1, raw1, digits, ← shortDigit]; rfl
private theorem raw2_eq (a n : Word) : Unpack.legacy2 a n = raw2 n (digits a) := by
  simp only [Unpack.legacy2, raw2, digits, ← shortDigit]; rfl

private def low (m n : Word) (l : Fin 5) : BitVec 16 :=
  match l.val with
  | 0 => m.extractLsb' 16 16
  | 1 => m.extractLsb' 32 16
  | 2 => m.extractLsb' 48 16
  | 3 => n.extractLsb' 0 16
  | _ => n.extractLsb' 16 16

private theorem raw_f (a m : Word) (q : BitVec 12) :
    (raw0 a m q).extractLsb' 19 28 = q ++ m.extractLsb' 0 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [raw0, Unpack.lowBits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp

private theorem raw_h (a m n : Word) (q : BitVec 12) (d : Fin 5 → BitVec 8)
    (l : Fin 5) (j : Nat) (hj : j < 3) :
    let v := 6 + 3*l.val + j
    (if v<8 then raw0 a m q else if v<16 then raw1 m n d else raw2 n d).extractLsb' (8*(v%8)) 8 =
    (d l ++ low m n l).extractLsb' (8*j) 8 := by
  have hd (i : Fin 5) : d i = (if i.val = 0 then d 0 else if i.val = 1 then d 1 else
      if i.val = 2 then d 2 else if i.val = 3 then d 3 else d 4) := by fin_cases i <;> rfl
  dsimp only
  conv_rhs => rw [hd l]
  fin_cases l <;> interval_cases j <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [raw0, raw1, raw2, low, Unpack.lowBits, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;>
    interval_cases i <;> first | rfl | simp


private theorem public_low (b : R117SignatureCodec.PublicWire) (m n : Word)
    (hm : m = b.extractLsb' 27392 64)
    (hn : n.extractLsb' 0 32 = b.extractLsb' 27456 32) :
    R117SignatureCodec.publicHtLow b = low m n := by
  funext l
  fin_cases l
  · change b.extractLsb' 27408 16 = m.extractLsb' 16 16
    rw [hm, slice _ _ _ _ _ (by decide)]
  · change b.extractLsb' 27424 16 = m.extractLsb' 32 16
    rw [hm, slice _ _ _ _ _ (by decide)]
  · change b.extractLsb' 27440 16 = m.extractLsb' 48 16
    rw [hm, slice _ _ _ _ _ (by decide)]
  · change b.extractLsb' 27456 16 = n.extractLsb' 0 16
    rw [← BitVec.extractLsb'_extractLsb'_of_le (len' := 32) (by decide : 0+16≤32), hn, slice _ _ _ _ _ (by decide)]
  · change b.extractLsb' 27472 16 = n.extractLsb' 16 16
    rw [← BitVec.extractLsb'_extractLsb'_of_le (len' := 32) (by decide : 16+16≤32), hn, slice _ _ _ _ _ (by decide)]

theorem ctrFts (b : R117SignatureCodec.PublicWire) (a m n : Word)
    (ha : a = b.extractLsb' 27328 64) (hm : m = b.extractLsb' 27392 64)
    (_hn : n.extractLsb' 0 32 = b.extractLsb' 27456 32) (p : Scheme.ParsedSig)
    (hd : Scheme.decodeSig b = some p) :
    (Unpack.legacy0 a m).extractLsb' 19 28 = p.ctrFts := by
  unfold Scheme.decodeSig at hd
  injection hd with hp
  subst p
  change _ = R117CounterCodec.ftsFrom (R117SignatureCodec.publicHigh b) (R117SignatureCodec.publicFtsLow b)
  have h : top a = R117SignatureCodec.publicHigh b := by rw [ha, top, slice _ _ _ _ _ (by decide)]; rfl
  have f : m.extractLsb' 0 16 = R117SignatureCodec.publicFtsLow b := by rw [hm, slice _ _ _ _ _ (by decide)]; rfl
  rw [raw0_eq, raw_f, ← h, ← f, ftsWord]

theorem ctrHt (b : R117SignatureCodec.PublicWire) (a m n : Word)
    (ha : a = b.extractLsb' 27328 64) (hm : m = b.extractLsb' 27392 64)
    (hn : n.extractLsb' 0 32 = b.extractLsb' 27456 32) (p : Scheme.ParsedSig)
    (hd : Scheme.decodeSig b = some p) (l : Fin 5) (j : Nat) (hj : j < 3) :
    let v := 6 + 3*l.val + j
    (if v<8 then Unpack.legacy0 a m else if v<16 then Unpack.legacy1 a m n else Unpack.legacy2 a n).extractLsb' (8*(v%8)) 8 =
    (p.ctrsHt l).extractLsb' (8*j) 8 := by
  unfold Scheme.decodeSig at hd
  injection hd with hp
  subst p
  dsimp only
  have h : top a = R117SignatureCodec.publicHigh b := by rw [ha, top, slice _ _ _ _ _ (by decide)]; rfl
  change _ = (R117CounterCodec.htFrom (R117SignatureCodec.publicHigh b) (R117SignatureCodec.publicHtLow b) l).extractLsb' (8*j) 8
  rw [raw0_eq, raw1_eq, raw2_eq, ← h, public_low b m n hm hn, htWord]
  exact raw_h a m n _ (digits a) l j hj

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
