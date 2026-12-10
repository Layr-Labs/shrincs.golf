import ShrincsGolfCandidate.Match.Machine.CodeWDigA

/-! # `decode_hmsg_fields` with weighted rounds 0, 1 and middle words (`CodeWDigB.lean`), from `DigHead`, `DigLoops`, `DigFields` -/

namespace ShrincsGolfCandidate.CodeW.Dig
variable {p : Par}
def Pos.leafAt (x : Pos p) : Nat → Nat | 0 => x.lf0.val | 1 => x.lf1.val | 2 => x.lf2.val | _ => x.lf3.val
def Pos.nat (x : Pos p) : Nat := x.lf0.val + x.lf1.val * 2 ^ 9 + x.lf2.val * 2 ^ 19 + x.lf3.val * 2 ^ 28
def Pos.uLog (x : Pos p) : Nat := 4 + x.sh
def Pos.U (x : Pos p) : Nat := 2 ^ x.uLog
def Good.owner (g : Good p) (r : Nat) : Nat := CodeW.owner g.pos.U g.ch r
end ShrincsGolfCandidate.CodeW.Dig

namespace ShrincsGolfCandidate.CodeW.Dig.M

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)

set_option maxRecDepth 8000

/-- Eight bytes of the round-0, round-1 and middle tables. -/
def r0Word (i : Nat) : Nat := (List.range 8).foldr (fun j x => r0Tab.getD (8 * i + j) 0 + 256 * x) 0
def r1Word (i : Nat) : Nat := (List.range 8).foldr (fun j x => r1Tab.getD (8 * i + j) 0 + 256 * x) 0
def tabWord (i : Nat) : Nat := (List.range 8).foldr (fun j x => midTab.getD (8 * i + j) 0 + 256 * x) 0
/-- **The rank tables of the digest decoder**: round 0 (`0xfff570`, 512 B), round 1 (`0xfff770`, 512 B), and middle rounds (`0xfff970`, 255 B + 0). -/
def R0TabAt (s : MachineState) : Prop := ∀ i < 64, s.getMem (BitVec.ofNat 64 (0xfff570 + 8 * i)) = BitVec.ofNat 64 (r0Word i)
def R1TabAt (s : MachineState) : Prop := ∀ i < 64, s.getMem (BitVec.ofNat 64 (0xfff770 + 8 * i)) = BitVec.ofNat 64 (r1Word i)
def MidTabAt (s : MachineState) : Prop := ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = BitVec.ofNat 64 (tabWord i)

theorem R0TabAt.keep {s t : MachineState} (h : R0TabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : R0TabAt t :=
  fun i hi => (hm _ (by omega) (by omega)).trans (h i hi)

theorem R1TabAt.keep {s t : MachineState} (h : R1TabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : R1TabAt t :=
  fun i hi => (hm _ (by omega) (by omega)).trans (h i hi)

theorem MidTabAt.keep {s t : MachineState} (h : MidTabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : MidTabAt t :=
  fun i hi => (hm _ (by omega) (by omega)).trans (h i hi)

/-- The digest in memory (`Defs.DigestInMem`); weighted rounds hold numbers of plain words, so `unrank_cw` stays as it is. -/
structure DigestInMem (s : MachineState) (g : Good p60) : Prop where
  pos : s.getMem 0x10e0#64 = BitVec.ofNat 64 g.pos.nat
  leaf : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (g.pos.leafAt l)
  own0 : s.getMem 0x1110#64 = BitVec.ofNat 64 (g.owner 0)
  uLog : s.getMem 0x1118#64 = BitVec.ofNat 64 g.pos.uLog
  leaves : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (g.ch.leaf r)
  owners : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (g.owner r)
  words : ∀ r : Fin 15, s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = BitVec.ofNat 64 (plainNo r.val (g.ch.wd r).val)
def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]

abbrev dgPos (a : BitVec 256) : Pos p60 := Dig.pos ok60 a
abbrev dgChoice (a : BitVec 256) : Choice := choice p60 a
/-- Place of the leaf of round `r` in the raw bits. -/
def leafBit (r : Nat) : Nat := if r < 2 then 35 + 4 * r else 43 + 3 * (r - 2)
theorem leaf_val (a : BitVec 256) {r : Nat} (hr : r < 15) : (dgChoice a).leaf r = dgRaw a / 2 ^ leafBit r % 2 ^ roundL r := by
  rw [Choice.leaf, dif_pos hr]
  change dgRaw a / 2 ^ 29 / 2 ^ Dig.leafBit r % 2 ^ roundL r = _
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 29 + Dig.leafBit r = leafBit r by unfold Dig.leafBit leafBit; split_ifs <;> omega]

theorem leaf_mod81 (n r : Nat) (hr : r < 15) : n % 2 ^ 81 / 2 ^ leafBit r % 2 ^ roundL r = n / 2 ^ leafBit r % 2 ^ roundL r := by
  have hle : leafBit r + roundL r ≤ 81 := by unfold leafBit roundL; split_ifs <;> omega
  have e1 : 2 ^ 81 = 2 ^ leafBit r * (2 ^ roundL r * 2 ^ (81 - (leafBit r + roundL r))) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : n = n % 2 ^ 81 + 2 ^ 81 * (n / 2 ^ 81) := (Nat.mod_add_div n (2 ^ 81)).symm
  conv_rhs => rw [e2, e1, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left, ← e1]

/-- The shift pair that moves the low 17 bits to bit 29. -/
theorem hi_bits (x : Word) : x <<< 47 >>> 18 = (x &&& BitVec.ofNat 64 (2 ^ 17 - 1)) <<< 29 := by
  have h := x.isLt
  have e : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have m := and_nat 17 (by decide) h
  rw [← e] at m
  rw [m, shl_nat 29 (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private def dhA : List (BitVec 32) := CODE_decode_hmsg_fields.take 18
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 18).take 3
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 21).take 2
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 23).take 29
private def dhC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 52).take 4
shrincs_block dhSymA := symRun {} dhA 0x1000#64 50
shrincs_block dhSymA2 := symRun {} dhA2 0x1000#64 50
shrincs_block dhSymA3 := symRun {} dhA3 0x1000#64 50
shrincs_block dhSymB := symRun {} dhB 0x1000#64 50
shrincs_block dhSymC := symRun {} dhC 0x1000#64 50
private theorem dhIndA : allPcIndep dhA = true := rfl
private theorem dhIndA2 : allPcIndep dhA2 = true := rfl
private theorem dhIndA3 : allPcIndep dhA3 = true := rfl
private theorem dhIndB : allPcIndep dhB = true := rfl
private theorem dhIndC : allPcIndep dhC = true := rfl

/-! ### Values -/

theorem pos_lt (x : Pos p60) : x.lf0.val < 512 ∧ x.lf1.val < 992 ∧ x.lf2.val < 512 ∧ x.lf3.val < 412 := ⟨x.lf0.2, x.lf1.2, x.lf2.2, x.lf3.2⟩

theorem or_nat {A B : Nat} (k : Nat) (hk : k < 64) (hB : B < 2 ^ k) (h : A * 2 ^ k + B < 2 ^ 64) :
    BitVec.ofNat 64 B ||| BitVec.ofNat 64 A <<< k = BitVec.ofNat 64 (B + A * 2 ^ k) := by
  have h1 := nat_lor_eq_add_of_shift (b := A) hB
  rw [Nat.shiftLeft_eq] at h1
  rw [shl_nat k hk (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), h1]

theorem pos_val (a b c d : Nat) (ha : a < 512) (hb : b < 992) (hc : c < 512) (hd : d < 412) :
    ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< 9) ||| BitVec.ofNat 64 c <<< 19) ||| BitVec.ofNat 64 d <<< 28 =
      BitVec.ofNat 64 (a + b * 2 ^ 9 + c * 2 ^ 19 + d * 2 ^ 28) := by
  rw [or_nat 9 (by decide) (by omega) (by omega), or_nat 19 (by decide) (by omega) (by omega), or_nat 28 (by decide) (by omega) (by omega)]

/-- The number of round-0 owners, as a logarithm. -/
theorem uLog_val (b d : Nat) (hb : b < 992) (hd : d < 412) :
    6#64 - ((if (BitVec.ofNat 64 b).ult 960#64 = true then (1 : Word) else 0) + (if (BitVec.ofNat 64 d).ult 312#64 = true then (1 : Word) else 0)) =
      BitVec.ofNat 64 (4 + (shallow 960 b + shallow 312 d)) := by
  rw [show (BitVec.ofNat 64 b).ult 960#64 = decide (b < 960) from bv_ult_nat (by omega) (by decide),
    show (BitVec.ofNat 64 d).ult 312#64 = decide (d < 312) from bv_ult_nat (by omega) (by decide),
    show shallow 960 b = if 960 ≤ b then 1 else 0 from rfl, show shallow 312 d = if 312 ≤ d then 1 else 0 from rfl]
  have g1 : (if 960 ≤ b then 1 else 0) = if b < 960 then 0 else 1 := by split_ifs <;> omega
  have g2 : (if 312 ≤ d then 1 else 0) = if d < 312 then 0 else 1 := by split_ifs <;> omega
  rw [g1, g2]
  by_cases h1 : b < 960 <;> by_cases h2 : d < 312 <;> simp only [h1, h2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;> rfl

/-- The first owner. -/
theorem own0_val (w u : Nat) (hw : w < 2 ^ 64) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    BitVec.ofNat 64 w >>> 29 &&& (18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64) &&& 63#64 = BitVec.ofNat 64 (w / 2 ^ 29 % 2 ^ u) := by
  rw [shr_nat 29 hw]
  have e : 18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ u - 1) := by
    interval_cases u <;> decide
  rw [e, and_nat u (by omega) (by omega)]
  have hlt : w / 2 ^ 29 % 2 ^ u < 2 ^ 6 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) h6)
  refine (and_nat 6 (by decide) (by omega)).trans (congrArg _ (Nat.mod_eq_of_lt hlt))

/-! ### Blocks -/

/-- Registers with digest words, and the leaf of layer 1. -/
theorem dh_lf1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 23 ∧ cyc ≤ 29 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 23) ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 18 rfl (by decide) dhSymA dhIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by simp [Result.obligs, dhSymA.res, Oblig.all])
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 30) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := v1 _
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 30 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide),
      shl_nat 7 (by decide) (by omega), show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := v1 _
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 21 else 18) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1054#64 else 0x1048#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved [.x7, .x16, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x16 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a - if dgV1 a < 4800 then 0 else 4800) ∧ 0 < B ∧ B < 7 ∧ pick 960 (dgV1 a) = A + (dgV1 a - if dgV1 a < 4800 then 0 else 4800) / B := by
    have hpk : pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, e28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 18 3 rfl (by decide) dhSymA2 dhIndA2 rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 960, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 21 2 rfl (by decide) dhSymA3 dhIndA3 rfl rfl t2 p2
  replace r3 : RegsPreserved [.x16, .x28] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w0
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w1
  · have e : t3.getReg .x16 = t2.getReg .x16 + rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e16, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add, hval]

/-- What the first part stores. -/
structure HeadAt (t : MachineState) (P : Pos p60) (o : Nat) : Prop where
  pos : t.getMem 0x10e0#64 = BitVec.ofNat 64 P.nat
  leaf : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (P.leafAt l)
  own0 : t.getMem 0x1110#64 = BitVec.ofNat 64 o
  uLog : t.getMem 0x1118#64 = BitVec.ofNat 64 P.uLog

theorem leafAt_eq (P : Pos p60) : P.leafAt 0 = P.lf0.val ∧ P.leafAt 1 = P.lf1.val ∧ P.leafAt 2 = P.lf2.val ∧ P.leafAt 3 = P.lf3.val := ⟨rfl, rfl, rfl, rfl⟩

/-- The stores of the first part, and the 46 leaf bits. -/
theorem dh_store {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 23)) (a : BitVec 256)
    (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 33 33 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 56) ∧ RegsPreserved [.x6, .x7, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dgRaw a % 2 ^ 81 / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have s1 := symRun_reloc dhSymB dhIndB (CodeAt.sub hc 23 29 (by decide)) s hpc (by
    simp only [Result.obligs, dhSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 23) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h16', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dgRaw a % 2 ^ 81 / 2 ^ 35) := by
    have hEq : dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 17 * 2 ^ 29 = dgRaw a % 2 ^ 81 / 2 ^ 35 := by omega
    rw [← hEq, ← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 17 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
  have rd : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x31), BitVec.ofNat 64 off⟩ dhSymB.res.st.mem = some (v, []) →
      (dhSymB.res.st.toState s q1).getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x31 _ h, h31, ← bv_ofNat_add]
  have H : HeadAt (dhSymB.res.st.toState s q1) (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    refine ⟨(rd 0 rfl).trans ?_, fun l hl => ?_, (rd 48 rfl).trans e28, (rd 56 rfl).trans e7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← h16', ← h13, ← h12] at e
      rw [Pos.nat, ← e]
      simp only [E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    · interval_cases l
      · rw [show 0x10e8 + 8 * 0 = 0x10e0 + 8 from rfl, rd 8 rfl, (leafAt_eq _).1]; exact e511
      · rw [show 0x10e8 + 8 * 1 = 0x10e0 + 16 from rfl, rd 16 rfl, (leafAt_eq _).2.1]; exact h16'
      · rw [show 0x10e8 + 8 * 2 = 0x10e0 + 24 from rfl, rd 24 rfl, (leafAt_eq _).2.2.1]; exact h13
      · rw [show 0x10e8 + 8 * 3 = 0x10e0 + 32 from rfl, rd 32 rfl, (leafAt_eq _).2.2.2]; exact h12
  have m1 : MemEqOutside [(0x10e0, 0x1120)] s (dhSymB.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    simp only at h1
    simp only [dhSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h31] <;> lane_ne
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dhSymB.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 52) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  generalize dhSymB.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 52 4 rfl (by decide) dhSymC dhIndC rfl rfl t1 p1
  replace r2 : RegsPreserved [.x16, .x17, .x30] t1 t2 := r2 _ rfl
  refine ⟨t2, s1.trans s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval])), r1.trans r2 (by decide) (by decide), fun m hm => (m2 m).trans (m1 m hm),
    ⟨(m2 _).trans H.pos, fun l hl => (m2 _).trans (H.leaf l hl), (m2 _).trans H.own0, (m2 _).trans H.uLog⟩,
    (r2 _ (by decide)).trans e6, (r2 _ (by decide)).trans e28, v2 _, v2 _, v2 _⟩

private def dl4 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 56).take 9
private def dl3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 65).take 9
shrincs_block dlSym4 := symRun {} dl4 0x1000#64 50
shrincs_block dlSym3 := symRun {} dl3 0x1000#64 50
private theorem dlInd4 : allPcIndep dl4 = true := rfl
private theorem dlInd3 : allPcIndep dl3 = true := rfl

/-! ### Leaves and owners -/

/-- One turn of the loop for leaves of 4 bits. -/
theorem leaf_turn4 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 2) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 56)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 2 then 56 else 65) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 4) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 4 + T % 2 ^ 4) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 4) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym4 dlInd4 (CodeAt.sub hc 56 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym4.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 56) - 0x1000#64) = q1 at *
  have eT : s.getReg .x6 &&& 15#64 = BitVec.ofNat 64 (T % 2 ^ 4) := by rw [h6]; exact and_nat 4 (by decide) hT
  have hm : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → (dlSym4.res.st.toState s q1).getMem m = s.getMem m := fun m h1 h2 => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSym4.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, s1, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, hm⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSym4.res, E.eval, BinOp.eval, CmpOp.eval, e16, hB, bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 2 < 2 ^ 64), decide_eq_true_eq]
    by_cases h : r + 1 < 2
    · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [← shr_nat 4 hT, ← h6]; rfl
  · rw [show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm, ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm, ← eT, ← h28]; rfl
  · have h := read_reg dlSym4.res.st s q1 .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  · have h := read_reg dlSym4.res.st s q1 .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28

/-- One turn of the loop for leaves of 3 bits. -/
theorem leaf_turn3 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 65)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 65 else 74) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 3) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 3 + T % 2 ^ 3) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 3) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym3 dlInd3 (CodeAt.sub hc 65 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 65) - 0x1000#64) = q1 at *
  have eT : s.getReg .x6 &&& 7#64 = BitVec.ofNat 64 (T % 2 ^ 3) := by rw [h6]; exact and_nat 3 (by decide) hT
  have hm : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → (dlSym3.res.st.toState s q1).getMem m = s.getMem m := fun m h1 h2 => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSym3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, s1, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, hm⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSym3.res, E.eval, BinOp.eval, CmpOp.eval, e16, hB, bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
    by_cases h : r + 1 < 14
    · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [← shr_nat 3 hT, ← h6]; rfl
  · rw [show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm, ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm, ← eT, ← h28]; rfl
  · have h := read_reg dlSym3.res.st s q1 .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  · have h := read_reg dlSym3.res.st s q1 .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28

/-- Loop state: the rounds below `r` are stored. `X` is the low 81 raw bits of the digest and `O` the owners. -/
structure LeafInv (t : MachineState) (X : Nat) (O : Nat → Nat) (r : Nat) : Prop where
  x16 : t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)
  x6 : t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r)
  x28 : t.getReg .x28 = BitVec.ofNat 64 (O r)
  x17 : t.getReg .x17 = 0x1470#64
  x30 : r < 2 → t.getReg .x30 = 0x1410#64
  leaf : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1400 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ leafBit j % 2 ^ roundL j)
  own : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1480 + 8 * j)) = BitVec.ofNat 64 (O j)

/-- Where the loop for round `r` starts. -/
def leafPc (r : Nat) : Nat := if r < 2 then 56 else if r < 14 then 65 else 74

theorem leaf_step {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) (r : Nat) (hr : r < 14) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * leafPc r)) (hI : LeafInv s X O r) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInv t X O (r + 1) ∧
      MemEqOutside [(0x1400, 0x1500)] s t := by
  have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
  have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
    refine lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) ?_; omega
  have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
  have key : ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (X / 2 ^ leafBit r % 2 ^ roundL r) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (O r) ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
    by_cases h2 : r < 2
    · rw [leafPc, if_pos h2] at hpc
      have hl : roundL r = 4 := if_pos h2
      obtain ⟨t, st, pt, h⟩ := leaf_turn4 hc r _ (O r) h2 hT (hO r) s hpc hI.x16 (hI.x30 h2) hI.x6 hI.x28
      rw [← hl] at h
      refine ⟨t, st, ?_, h⟩
      rw [pt, leafPc, if_pos (by omega : r + 1 < 14)]
    · rw [leafPc, if_neg h2, if_pos hr] at hpc
      have hl : roundL r = 3 := (if_neg h2).trans (if_pos hr)
      obtain ⟨t, st, pt, h⟩ := leaf_turn3 hc r _ (O r) hr hT (hO r) s hpc hI.x16 hI.x17 hI.x6 hI.x28
      rw [← hl] at h
      refine ⟨t, st, ?_, h⟩
      rw [pt, leafPc, if_neg (by omega : ¬ r + 1 < 2)]
  obtain ⟨t, st, pt, rt, e16, e6, e28, w1, w2, mt⟩ := key
  refine ⟨t, st, pt, rt, ⟨e16, ?_, by rw [e28, hOs r hr], (rt _ (by decide)).trans hI.x17, fun h => (rt _ (by decide)).trans (hI.x30 (by omega)), fun j hj => ?_, fun j hj => ?_⟩, fun m hm => ?_⟩
  · rw [e6, Nat.div_div_eq_div_mul, ← pow_add, hbs]
  · by_cases h : j = r
    · rw [h, w1]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.leaf j (by omega)]
  · by_cases h : j = r
    · rw [h, w2]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.own j (by omega)]
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    apply mt
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega

theorem leaf_loop {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInv s X O r →
      ∃ t, Steps image s (9 * n) (9 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 74) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInv t X O 14 ∧
        MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI
    obtain rfl : r = 14 := hr
    exact ⟨s, Steps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI
    obtain ⟨t, st, pt, rt, It, mt⟩ := leaf_step hc X hX O hO hOs r (by omega) s hpc hI
    obtain ⟨u, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, mt.trans mu⟩

/-! ### Rank table byte lookups (`RO_R0`, `RO_R1`, `RO_MT`) -/

theorem r0_byte : ∀ k < 512, r0Word (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r0Tab.getD k 0 ∧ r0Word (k / 8) < 2 ^ 64 := by decide +kernel
theorem r1_byte : ∀ k < 512, r1Word (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r1Tab.getD k 0 ∧ r1Word (k / 8) < 2 ^ 64 := by decide +kernel
theorem tab_byte : ∀ k < 255, tabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = midTab.getD k 0 ∧ tabWord (k / 8) < 2 ^ 64 := by decide +kernel

theorem r0_tab_byte {s : MachineState} (h : R0TabAt s) {k : Nat} (hk : k < 512) : (s.getByte (BitVec.ofNat 64 (0xfff570 + k))).zeroExtend 64 = BitVec.ofNat 64 (r0Tab.getD k 0) := by
  have e1 : (BitVec.ofNat 64 0xfff570).toNat = 0xfff570 := rfl
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 0xfff570) (by omega) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by omega)
  obtain ⟨t1, t2⟩ := r0_byte k hk
  have t3 : r0Tab.getD k 0 < 256 := t1 ▸ Nat.mod_lt _ (by decide)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans t3 (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt t2, Nat.mul_comm (k % 8) 8]
  generalize 8 * (k % 8) = z at *
  generalize r0Word (k / 8) / 2 ^ z = y at *
  omega

theorem r1_tab_byte {s : MachineState} (h : R1TabAt s) {k : Nat} (hk : k < 512) : (s.getByte (BitVec.ofNat 64 (0xfff770 + k))).zeroExtend 64 = BitVec.ofNat 64 (r1Tab.getD k 0) := by
  have e1 : (BitVec.ofNat 64 0xfff770).toNat = 0xfff770 := rfl
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 0xfff770) (by omega) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by omega)
  obtain ⟨t1, t2⟩ := r1_byte k hk
  have t3 : r1Tab.getD k 0 < 256 := t1 ▸ Nat.mod_lt _ (by decide)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans t3 (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt t2, Nat.mul_comm (k % 8) 8]
  generalize 8 * (k % 8) = z at *
  generalize r1Word (k / 8) / 2 ^ z = y at *
  omega

theorem mt_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xfff970 + k))).zeroExtend 64 = BitVec.ofNat 64 (midTab.getD k 0) := by
  have e1 : (BitVec.ofNat 64 0xfff970).toNat = 0xfff970 := rfl
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 0xfff970) (by omega) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by omega)
  obtain ⟨t1, t2⟩ := tab_byte k hk
  have t3 : midTab.getD k 0 < 256 := t1 ▸ Nat.mod_lt _ (by decide)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, h _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans t3 (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt t2, Nat.mul_comm (k % 8) 8]
  generalize 8 * (k % 8) = z at *
  generalize tabWord (k / 8) / 2 ^ z = y at *
  omega

/-- The `lbu` of round 0 (`0xfff570`). -/
theorem lbu_r0 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 80)) (hr0 : R0TabAt s) {k : Nat} (hk : k < 512)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xfff000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 81) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r0Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x570#12 = BitVec.ofNat 64 (0xfff570 + k) := by
    rw [h28, show signExtend12 0x570#12 = BitVec.ofNat 64 0x570 from by decide, bv_ofNat_add]
    congr 1; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x570#12) ((CodeAt.fetch_at hc 80 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, r0_tab_byte hr0 hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

/-- The `lbu` of round 1 (`0xfff770`). -/
theorem lbu_r1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 93)) (hr1 : R1TabAt s) {k : Nat} (hk : k < 512)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xfff000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 94) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r1Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x770#12 = BitVec.ofNat 64 (0xfff770 + k) := by
    rw [h28, show signExtend12 0x770#12 = BitVec.ofNat 64 0x770 from by decide, bv_ofNat_add]
    congr 1; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x770#12) ((CodeAt.fetch_at hc 93 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, r1_tab_byte hr1 hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

/-! ### Word numbers of the middle rounds -/

private def dlK1 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 108).take 3
private def dlK2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 112).take 3
shrincs_block dlSymK1 := symRun {} dlK1 0x1000#64 50
shrincs_block dlSymK2 := symRun {} dlK2 0x1000#64 50
private theorem dlIndK1 : allPcIndep dlK1 = true := rfl
private theorem dlIndK2 : allPcIndep dlK2 = true := rfl

/-- The `lbu` of the loop: from a rank to a plain word number (`0xfff970`). -/
theorem lbu_mt {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 111)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0x1000000)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 112) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (midTab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x970#12 = BitVec.ofNat 64 (0xfff970 + k) := by
    rw [h28, show signExtend12 0x970#12 = BitVec.ofNat 64 (2 ^ 64 - 1680) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have st := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x970#12) ((CodeAt.fetch_at hc 111 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega))
  rw [hA, mt_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

theorem rk_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 108)) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64) (h29 : s.getReg .x29 = 0x1000000#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps image s 7 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 108 else 115) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (midTab.getD (T % 255) 0) ∧ ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 108 3 rfl (by decide) dlSymK1 dlIndK1 rfl rfl s hpc
  replace r1 : RegsPreserved [.x6, .x28] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    rw [← rv64_divu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; exact v1 _
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (T % 255 + 0x1000000) := by
    rw [← bv_ofNat_add, ← rv64_remu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7, ← h29]; exact v1 _
  obtain ⟨t2, s2, p2, r2, f28, m2⟩ := lbu_mt hc t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dlSymK1.res, E.eval]))) (fun i hi => (m1 _).trans (hro i hi)) (Nat.mod_lt _ (by decide)) e28
  have r02 : RegsPreserved [.x6, .x28] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have g16 := (r02 .x16 (by decide)).trans h16
  have g30 := (r02 .x30 (by decide)).trans h30
  have s3 := symRun_reloc dlSymK2 dlIndK2 (CodeAt.sub hc 112 3 (by decide)) t2 p2 (by
    simp only [Result.obligs, dlSymK2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16]
    lane_acc)
  generalize hq1 : dlSymK2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 112) - 0x1000#64) = q1 at *
  have e16 : t2.getReg .x16 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [g16]; exact bv_ofNat_add _ 8
  have r3 : RegsPreserved [.x16] t2 (dlSymK2.res.st.toState t2 q1) := SymState.regsPreserved rfl t2 _
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, (r02.mono (by decide)).trans r3 (c := [.x6, .x16, .x28]) (fun _ h => h) (by decide), e16, (r3 _ (by decide)).trans ((r2 _ (by decide)).trans e6), ?_, fun m h => ?_⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSymK2.res, E.eval, BinOp.eval, CmpOp.eval, e16, g30, bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · have h := read_reg dlSymK2.res.st t2 q1 .x16 0#64 rfl
    rw [BitVec.add_zero, g16] at h
    exact h.trans f28
  · rw [SymState.toState_getMem, memEval_eq_of_ne, m2, m1]
    intro kv hkv
    simp only [dlSymK2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, g16, BitVec.add_zero] using h

theorem rk_loop {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 108) → MidTabAt s → s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x29 = 0x1000000#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, Steps image s (7 * (n + 1)) (13 * (n + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 115) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (midTab.getD (T / 255 ^ j % 255) 0)) ∧ MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 h29 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 h29 h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl
      have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 h29 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 h29 h6
    rw [if_pos (by omega)] at pt
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt (hro.keep fun n h1 h2 => mt _ (adr_ne (by omega) (by omega) (by omega))) e16
      ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) ((rt _ (by decide)).trans h29) e6
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), f16, fun j hj => ?_, fun m hm => ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
      | succ j =>
        have h := wu j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show A + 8 + 8 * j = A + 8 * (j + 1) by omega] at h
        exact h
    · have h0 := hm _ (List.mem_singleton_self _)
      simp only at h0
      rw [mu, mt]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

private def dfM0 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 74).take 6
private def dfM1 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 81).take 12
private def dfM2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 94).take 9
private def dfB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 103).take 5
private def dfC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 115).take 3
shrincs_block dfSymM0 := symRun {} dfM0 0x1000#64 50
shrincs_block dfSymM1 := symRun { noAlias := true } dfM1 0x1000#64 50
shrincs_block dfSymM2 := symRun {} dfM2 0x1000#64 50
shrincs_block dfSymB := symRun {} dfB 0x1000#64 50
shrincs_block dfSymC := symRun {} dfC 0x1000#64 50
private theorem dfIndM0 : allPcIndep dfM0 = true := rfl
private theorem dfIndM1 : allPcIndep dfM1 = true := rfl
private theorem dfIndM2 : allPcIndep dfM2 = true := rfl
private theorem dfIndB : allPcIndep dfB = true := rfl
private theorem dfIndC : allPcIndep dfC = true := rfl

/-- Last leaf and owner, and the word numbers of rounds 0, 1 and 14 (caching `dw 2` in `x14` and `dw 3` in `x17`). -/
theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 74)) (a : BitVec 256)
    (hout : HoutAt s a) (hr0 : R0TabAt s) (hr1 : R1TabAt s) (h5 : s.getReg .x5 = 0x1040#64) (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1)) :
    ∃ t, Steps image s 29 35 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 103) ∧ RegsPreserved [.x6, .x7, .x14, .x16, .x17, .x28, .x29] s t ∧
      t.getReg .x16 = 0x1510#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 2) ∧ t.getReg .x17 = BitVec.ofNat 64 (dw a 3) ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (dw a 1 / 2 ^ 17 % 512) 0) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (dw a 1 / 2 ^ 26 % 16 + dw a 2 % 16 * 16 + dw a 3 % 2 * 256) 0) ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (dgF1 a / 5265 % 143) ∧
      MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s t := by
  obtain ⟨f1, -, -, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  -- Block 0: indices 74..79 (sd lf14, sd own14, compute r0_rank + 0xfff000)
  have s1 := symRun_reloc dfSymM0 dfIndM0 (CodeAt.sub hc 74 6 (by decide)) s hpc (by
    simp only [Result.obligs, dfSymM0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfSymM0.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 74) - 0x1000#64) = q1 at *
  have rd0 : ∀ (off : Word) {v : E}, readMem {} ⟨some (.reg .x16), off⟩ dfSymM0.res.st.mem = some (v, []) → (dfSymM0.res.st.toState s q1).getMem (0x1470#64 + off) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x16 _ h, h16]
  have w14_1 : (dfSymM0.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := rd0 0#64 rfl
  have o14_1 : (dfSymM0.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := rd0 128#64 rfl
  have r1 : RegsPreserved [.x28, .x29] s (dfSymM0.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have p1 : (dfSymM0.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 80) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymM0.res, E.eval]))
  have e29_1 : (dfSymM0.res.st.toState s q1).getReg .x29 = 0xfff000#64 := rfl
  have e28_1 : (dfSymM0.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 1 / 2 ^ 17 % 512 + 0xfff000) := by
    have e : (dfSymM0.res.st.toState s q1).getReg .x28 = (s.getReg .x15 >>> 17 &&& 511#64) + 0xfff000#64 := rfl
    rw [e, h15, shr_nat 17 l1, show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl, and_nat 9 (by decide) (by omega), bv_ofNat_add]; rfl
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x14f8)] s (dfSymM0.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfSymM0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  generalize dfSymM0.res.st.toState s q1 = t1 at *
  -- lbu_r0 at index 80
  have hr0_1 : R0TabAt t1 := hr0.keep fun n h1 h2 => m1 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega
  obtain ⟨t2, s2, p2, r2, e28_2, m2⟩ := lbu_r0 hc t1 p1 hr0_1 (Nat.mod_lt _ (by decide)) e28_1
  have r02 : RegsPreserved [.x28, .x29] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have g5_2 : t2.getReg .x5 = 0x1040#64 := (r02 .x5 (by decide)).trans h5
  have g15_2 : t2.getReg .x15 = BitVec.ofNat 64 (dw a 1) := (r02 .x15 (by decide)).trans h15
  have g16_2 : t2.getReg .x16 = 0x1470#64 := (r02 .x16 (by decide)).trans h16
  have g29_2 : t2.getReg .x29 = 0xfff000#64 := (r2 .x29 (by decide)).trans e29_1
  have w2_2 : t2.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (m2 _).trans ((m1 _ (by decide)).trans (hout_dw hout 2 (by decide)))
  have w3_2 : t2.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (m2 _).trans ((m1 _ (by decide)).trans (hout_dw hout 3 (by decide)))
  -- Block 1: indices 81..92 (sd wd0, load dw 2 -> x14, dw 3 -> x17, compute r1_rank + 0xfff000)
  have s3 := symRun_reloc dfSymM1 dfIndM1 (CodeAt.sub hc 81 12 (by decide)) t2 p2 (by
    simp only [Result.obligs, dfSymM1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5_2, g16_2]; decide)
  generalize hq3 : dfSymM1.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 81) - 0x1000#64) = q3 at *
  have rd1 : ∀ (off : Word) {v : E}, readMem {} ⟨some (.reg .x16), off⟩ dfSymM1.res.st.mem = some (v, []) → (dfSymM1.res.st.toState t2 q3).getMem (0x1470#64 + off) = v.eval t2 := fun off v h => by
    rw [← read_reg _ t2 q3 .x16 _ h, g16_2]
  have k0_3 : (dfSymM1.res.st.toState t2 q3).getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (dw a 1 / 2 ^ 17 % 512) 0) := (rd1 144#64 rfl).trans e28_2
  have e14_3 : (dfSymM1.res.st.toState t2 q3).getReg .x14 = BitVec.ofNat 64 (dw a 2) := by
    have e : (dfSymM1.res.st.toState t2 q3).getReg .x14 = t2.getMem (t2.getReg .x5 + 16#64) := rfl
    rw [e, g5_2]; exact w2_2
  have e17_3 : (dfSymM1.res.st.toState t2 q3).getReg .x17 = BitVec.ofNat 64 (dw a 3) := by
    have e : (dfSymM1.res.st.toState t2 q3).getReg .x17 = t2.getMem (t2.getReg .x5 + 24#64) := rfl
    rw [e, g5_2]; exact w3_2
  have e28_3 : (dfSymM1.res.st.toState t2 q3).getReg .x28 = BitVec.ofNat 64 ((dw a 1 / 2 ^ 26 % 16 + dw a 2 % 16 * 16 + dw a 3 % 2 * 256) + 0xfff000) := by
    have e : (dfSymM1.res.st.toState t2 q3).getReg .x28 =
        ((t2.getReg .x15 >>> 26 &&& 15#64) ||| (t2.getMem (t2.getReg .x5 + 16#64) &&& 15#64) <<< 4 |||
          (t2.getMem (t2.getReg .x5 + 24#64) &&& 1#64) <<< 8) + t2.getReg .x29 := rfl
    rw [e, g15_2, g5_2, g29_2, show t2.getMem (0x1040#64 + 16#64) = _ from w2_2, show t2.getMem (0x1040#64 + 24#64) = _ from w3_2,
      shr_nat 26 l1, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), and_nat 4 (by decide) l2,
      or_nat 4 (by decide) (by omega) (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_nat 1 (by decide) l3,
      or_nat 8 (by decide) (by omega) (by omega), bv_ofNat_add]; rfl
  have r3 : RegsPreserved [.x6, .x14, .x17, .x28] t2 (dfSymM1.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have p3 : (dfSymM1.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 93) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymM1.res, E.eval]))
  have m3 : MemEqOutside [(0x1500, 0x1508)] t2 (dfSymM1.res.st.toState t2 q3) := by
    refine SymState.memEqOutside t2 _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    simp only at h1
    simp only [dfSymM1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simp only [Addr.eval, E.eval, g16_2]; lane_ne
  generalize dfSymM1.res.st.toState t2 q3 = t3 at *
  -- lbu_r1 at index 93
  have hr1_3 : R1TabAt t3 := hr1.keep fun n h1 h2 => (m3 _ fun r hr => by
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2]; right; simp only; omega).trans ((m2 _).trans (m1 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega))
  obtain ⟨t4, s4, p4, r4, e28_4, m4⟩ := lbu_r1 hc t3 p3 hr1_3 (by omega) e28_3
  have g15_4 : t4.getReg .x15 = BitVec.ofNat 64 (dw a 1) := (r4 .x15 (by decide)).trans ((r3 .x15 (by decide)).trans g15_2)
  have g16_4 : t4.getReg .x16 = 0x1470#64 := (r4 .x16 (by decide)).trans ((r3 .x16 (by decide)).trans g16_2)
  have g14_4 : t4.getReg .x14 = BitVec.ofNat 64 (dw a 2) := (r4 .x14 (by decide)).trans e14_3
  have g17_4 : t4.getReg .x17 = BitVec.ofNat 64 (dw a 3) := (r4 .x17 (by decide)).trans e17_3
  -- Block 2: indices 94..102 (sd wd1, compute wd14 = dgF1 a / 5265 % 143, sd wd14, x16 := 0x1510)
  have s5 := symRun_reloc dfSymM2 dfIndM2 (CodeAt.sub hc 94 9 (by decide)) t4 p4 (by
    simp only [Result.obligs, dfSymM2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16_4]; decide)
  generalize hq5 : dfSymM2.res.pc.eval t4 + (p + BitVec.ofNat 64 (4 * 94) - 0x1000#64) = q5 at *
  have rd2 : ∀ (off : Word) {v : E}, readMem {} ⟨some (.reg .x16), off⟩ dfSymM2.res.st.mem = some (v, []) → (dfSymM2.res.st.toState t4 q5).getMem (0x1470#64 + off) = v.eval t4 := fun off v h => by
    rw [← read_reg _ t4 q5 .x16 _ h, g16_4]
  have g14_val : rv64_remu (rv64_divu (t4.getReg .x15 >>> 30) 5265#64) 143#64 = BitVec.ofNat 64 (dgF1 a / 5265 % 143) := by
    rw [g15_4, shr_nat 30 l1, ← f1, rv64_divu_ofNat _ 5265 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 143 (by omega) (by decide) (by decide)]
  have r5 : RegsPreserved [.x6, .x7, .x16, .x28] t4 (dfSymM2.res.st.toState t4 q5) := SymState.regsPreserved rfl t4 _
  have p5 : (dfSymM2.res.st.toState t4 q5).pc = p + BitVec.ofNat 64 (4 * 103) := hq5.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymM2.res, E.eval]))
  have m5 : MemEqOutside [(0x1508, 0x1510), (0x1570, 0x1578)] t4 (dfSymM2.res.st.toState t4 q5) := by
    refine SymState.memEqOutside t4 _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfSymM2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, g16_4] <;> lane_ne
  have e16_5 : (dfSymM2.res.st.toState t4 q5).getReg .x16 = 0x1510#64 := by
    simp only [SymState.toState_getReg, dfSymM2.res, RegFile.get, E.eval, BinOp.eval, g16_4, BitVec.reduceAdd]
  generalize dfSymM2.res.st.toState t4 q5 = t5 at *
  have r05 : RegsPreserved [.x6, .x7, .x14, .x16, .x17, .x28, .x29] s t5 :=
    (((r02.trans r3 (c := [.x6, .x14, .x17, .x28, .x29]) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (by decide) (by decide))
  refine ⟨t5, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, p5, r05, e16_5, (r5 .x14 (by decide)).trans g14_4, (r5 .x17 (by decide)).trans g17_4,
    (m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans w14_1))),
    (m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans o14_1))),
    (m5 _ (by decide)).trans ((m4 _).trans k0_3), (rd2 152#64 rfl).trans e28_4, (rd2 256#64 rfl).trans g14_val, ?_⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only at h1 h2 h3
    rw [m5 m, m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl <;> simp only <;> omega

/-- The word numbers of rounds 2 to 13, and the return. One loop runs twice. -/
theorem df_words {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 103)) (a : BitVec 256) (hro : MidTabAt s)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 2)) (h17 : s.getReg .x17 = BitVec.ofNat 64 (dw a 3)) (h16 : s.getReg .x16 = 0x1510#64) :
    ∃ t, Steps image s 96 168 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF2 a / 255 ^ j % 255) 0)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF3 a / 255 ^ j % 255) 0)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  obtain ⟨-, f2, f3, -⟩ := dg_fields a
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 103 5 rfl (by decide) dfSymB dfIndB rfl rfl s hpc
  replace r1 : RegsPreserved [.x6, .x7, .x29, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    have e : t1.getReg .x6 = s.getReg .x14 >>> 4 := v1 _
    rw [e, h14, shr_nat 4 l2, f2]
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    have e : t1.getReg .x30 = s.getReg .x16 + 48#64 := v1 _
    rw [e, h16]; rfl
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    have e : t1.getReg .x31 = s.getReg .x16 + 96#64 := v1 _
    rw [e, h16]; rfl
  have e7 : t1.getReg .x7 = 255#64 := v1 _
  have e29 : t1.getReg .x29 = 0x1000000#64 := v1 _
  have o1 : MidTabAt t1 := fun i hi => (m1 _).trans (hro i hi)
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hc 0x1540 (by decide) 5 0x1510 _ rfl rfl (by rw [f2]; omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))) o1
    ((r1 _ (by decide)).trans h16) e30 e7 e29 e6
  have g17 : t2.getReg .x17 = BitVec.ofNat 64 (dw a 3) := (r2 .x17 (by decide)).trans ((r1 .x17 (by decide)).trans h17)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 115 3 rfl (by decide) dfSymC dfIndC rfl rfl t2 p2
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    have e : t3.getReg .x6 = t2.getReg .x17 >>> 1 := v3 _
    rw [e, g17, shr_nat 1 l3, f3]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 108) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  have o3 : MidTabAt t3 := o1.keep fun n h1 h2 => (m3 _).trans (m2 _ fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2]; right; simp only; omega)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hc 0x1570 (by decide) 5 0x1540 _ rfl rfl (by rw [f3]; omega) t3 q3 o3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e29)) f6
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block hc 115 3 rfl (by decide) dfSymC dfIndC rfl rfl t4 p4
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 118) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x30, .x31] s t5 := (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (Steps.of_ret hc 118 rfl t5 q5)).of_eq rfl rfl, ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)

theorem owner_lt (U : Nat) (hU : U ≤ 512) (hU0 : 0 < U) (c : Choice) : ∀ r, owner U c r < 512
  | 0 => lt_of_lt_of_le (Nat.mod_lt _ hU0) hU
  | r + 1 => by rw [owner]; split_ifs; exacts [Nat.mod_lt _ (by decide), by decide]

/-- Word numbers of a digest. -/
theorem wd_val (a : BitVec 256) : word p60 a 0 % 512 = dw a 1 / 2 ^ 17 % 512 ∧
    word p60 a 1 % 512 = dw a 1 / 2 ^ 26 % 16 + dw a 2 % 16 * 16 + dw a 3 % 2 * 256 ∧
    word p60 a 14 = dgF1 a / 5265 ∧
    (∀ j < 6, word p60 a (2 + j) = dgF2 a / 255 ^ j) ∧ ∀ j < 6, word p60 a (8 + j) = dgF3 a / 255 ^ j := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  refine ⟨?_, ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩
  · change dgRaw a / 2 ^ 29 / 2 ^ 52 % 512 = _
    rw [Nat.div_div_eq_div_mul, ← pow_add]; omega
  · change dgRaw a / 2 ^ 29 / 2 ^ 61 % 512 = _
    rw [Nat.div_div_eq_div_mul, ← pow_add]; omega
  · rw [word, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  · rw [word, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl

theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hr0 : R0TabAt s) (hr1 : R1TabAt s) (hro : MidTabAt s) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : dgRaw a % 2 ^ 81 < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  -- owners
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + dgRaw a % 2 ^ 81 / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [leaf_mod81 _ r (by omega), owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1 hc s hpc a hout
  obtain ⟨t2, s2, p2, r2, m2, H2, e6, e28, e16, e17, e30⟩ := dh_store hc t1 p1 a g31 g14 g15 g16 ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop hc (dgRaw a % 2 ^ 81) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, e6, by rw [e28, hO0], e17, fun _ => e30, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  have M3 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1500)] s t3 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m3 m, m2 m, m1 m] <;> intro r hr <;> rw [List.mem_singleton.1 hr] <;> simp only <;> omega
  have hout3 : HoutAt t3 a := fun i hi => (M3 _ (by interval_cases i <;> decide)).trans (hout i hi)
  have hr0_3 : R0TabAt t3 := hr0.keep fun n h1 h2 => M3 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega
  have hr1_3 : R1TabAt t3 := hr1.keep fun n h1 h2 => M3 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega
  obtain ⟨t4, s4, p4, r4, h16, f14, f17, w14, o14, k0, k1', k14, m4⟩ := df_mid hc t3 p3 a hout3 hr0_3 hr1_3
    (by rw [r3 _ (by decide), r2 _ (by decide), g5]) I3.x16 (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hc t4 p4 a (hro.keep fun n h1 h2 => M4 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega) f14 f17 h16
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  -- words below the loops are kept to the end
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = t2.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := wd_val a
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      have hm := leaf_mod81 (dgRaw a) 14 (by decide)
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl] at hm ⊢
      omega
    · rw [mid _ (by omega) (by omega) (by omega), ← leaf_mod81 (dgRaw a) r hr]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = BitVec.ofNat 64 (plainNo r (word p60 a r % roundN r))
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [plainNo, if_pos rfl, show roundN 0 = 512 from rfl, q0]; exact (hi 0x1500#64 (by decide)).trans k0
    · rw [plainNo, if_neg (by decide), if_pos rfl, show roundN 1 = 512 from rfl, q1]; exact (hi 0x1508#64 (by decide)).trans k1'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q2 j (by omega), show roundN (2 + j) = 255 by unfold roundN; split_ifs <;> omega, ← w5 j (by omega)]; congr 2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q3 j (by omega), show roundN (8 + j) = 255 by unfold roundN; split_ifs <;> omega, ← w6 j (by omega)]; congr 2; omega
    · rw [plainNo, if_neg (by decide), if_neg (by decide), if_neg (by decide), show roundN 14 = 143 from rfl, q14]; exact (hi 0x1570#64 (by decide)).trans k14

end ShrincsGolfCandidate.CodeW.Dig.M
