-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Link layer-zero dispatch with both 366-word extensions.
-- Modified 2026-12-18 by Kasimir. Added the paired middle-rank
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.CodeWDigA
set_option debug.skipKernelTC true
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
def tabWordAt (tab : List Nat) (i : Nat) : Nat := (List.range 8).foldr (fun j x => tab.getD (8 * i + j) 0 + 256 * x) 0
def tabWord (i : Nat) : Nat := tabWordAt midTab i
def r0TabWord (i : Nat) : Nat := tabWordAt r0Tab i
def r1TabWord (i : Nat) : Nat := tabWordAt r1Tab i
def r14TabWord (i : Nat) : Nat := tabWordAt r14Tab i
structure MidTabAt (s : MachineState) : Prop where
  r0 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = BitVec.ofNat 64 (r0TabWord i)
  r1 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = BitVec.ofNat 64 (r1TabWord i)
  r14 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = BitVec.ofNat 64 (r14TabWord i)
  mid : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = BitVec.ofNat 64 (tabWord i)
theorem MidTabAt.keep {s t : MachineState} (h : MidTabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : MidTabAt t :=
  ⟨fun i hi => (hm _ (by omega) (by omega)).trans (h.r0 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r1 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r14 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.mid i hi)⟩
structure DigestInMem (s : MachineState) (g : Good p60) : Prop where
  pos : s.getMem 0x10e0#64 = BitVec.ofNat 64 g.pos.nat
  leaf : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (g.pos.leafAt l)
  own0 : s.getMem 0x1110#64 = BitVec.ofNat 64 (g.owner 0)
  uLog : s.getMem 0x1118#64 = BitVec.ofNat 64 g.pos.uLog
  leaves : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (g.ch.leaf r)
  owners : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (g.owner r)
  words : ∀ r : Fin 15, s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = BitVec.ofNat 64 (g.ch.wd r).val
def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]
abbrev dgPos (a : BitVec 256) : Pos p60 := Dig.pos ok60 a
abbrev dgChoice (a : BitVec 256) : Choice := choice p60 a
def leafBit (r : Nat) : Nat := if r < 2 then 35 + 4 * r else 43 + 3 * (r - 2)
def leafRaw (a : BitVec 256) : Nat := dgRaw a % 2^81
theorem leaf_val (a : BitVec 256) {r : Nat} (hr : r < 15) : (dgChoice a).leaf r = leafRaw a / 2 ^ leafBit r % 2 ^ roundL r := by
  have hl : leafBit r + roundL r ≤ 81 := by unfold leafBit roundL; split_ifs <;> omega
  rw [leafRaw, ← Nat.mod_mul_right_div_self, ← pow_add, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hl),
    pow_add, Nat.mod_mul_right_div_self]
  rw [Choice.leaf, dif_pos hr]
  change dgRaw a / 2 ^ 29 / 2 ^ Dig.leafBit r % 2 ^ roundL r = _
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 29 + Dig.leafBit r = leafBit r by unfold Dig.leafBit leafBit; split_ifs <;> omega]
theorem hi_bits (x : Word) : x <<< 47 >>> 18 = (x &&& BitVec.ofNat 64 (2 ^ 17 - 1)) <<< 29 := by
  have h := x.isLt
  have e : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have m := and_nat 17 (by decide) h
  rw [← e] at m
  rw [m, shl_nat 29 (by decide) (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
private def dhA : List (BitVec 32) := CODE_decode_hmsg_fields.take 17
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 17).take 3
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 20).take 2
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 22).take 28
private def dhC := (CODE_decode_hmsg_fields.drop 50).take 1
private def dhD := (CODE_decode_hmsg_fields.drop 58).take 3
shrincs_block dhSymD := symRun {} dhD 0x1000#64 3
shrincs_block finishSym := symRun {} finishCode 0x1000#64 7
private theorem finishInd : allPcIndep finishCode = true := rfl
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
theorem own0_val (w u : Nat) (hw : w < 2 ^ 64) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    BitVec.ofNat 64 w >>> 29 &&& (18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64) = BitVec.ofNat 64 (w / 2 ^ 29 % 2 ^ u) := by
  rw [shr_nat 29 hw]
  have e : 18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ u - 1) := by
    interval_cases u <;> decide
  rw [e, and_nat u (by omega) (by omega)]
def CODE_decode_hmsg_fields_vf : List (BitVec 32) := [0x0a028f93#32, 0x0002b703#32, 0x0082b783#32, 0x01a7d313#32, 0x02700393#32, 0x02737e33#32, 0x007e1e13#32, 0x01275e93#32, 0x07fefe93#32, 0x01de0e33#32, 0x00001eb7#32, 0x2c0e8e93#32, 0x00500393#32, 0x00000813#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x3c000813#32, 0x027e5e33#32, 0x01c80833#32, 0x1ff77393#32, 0x007fb423#32, 0x010fb823#32, 0x00dfbc23#32, 0x02cfb023#32, 0x00981e13#32, 0x01c3e3b3#32, 0x01369e13#32, 0x01c3e3b3#32, 0x01c61e13#32, 0x01c3e3b3#32, 0x007fb023#32, 0x3c083393#32, 0x13863e13#32, 0x01c383b3#32, 0x00600e13#32, 0x407e03b3#32, 0x027fbc23#32, 0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x03cfb823#32, 0x02375313#32, 0x02f79e93#32, 0x012ede93#32, 0x01d36333#32, 0x0117de93#32, 0x1ffefe93#32, 0x4dd2b023#32, 0x0102be83#32, 0x1ffefe93#32, 0x4dd2b423#32, 0x3c028813#32, 0x07080893#32, 0x01080f13#32, 0x01e833b3#32, 0x00339e93#32, 0x007e8e93#32, 0x01d37eb3#32, 0x00338393#32, 0x00735333#32, 0x01d83023#32, 0x09c83023#32, 0x007e1e33#32, 0x01de6e33#32, 0x1ffe7e13#32, 0x00880813#32, 0xfd1868e3#32, 0x00683023#32, 0x09c83023#32, 0x1980106f#32]
private def dhAVf : List (BitVec 32) := CODE_decode_hmsg_fields_vf.take 15
shrincs_block dhSymAVf := symRun {} dhAVf 0x1000#64 50
private theorem dhIndAVf : allPcIndep dhAVf = true := rfl
private def finishVfCode : List (BitVec 32) := finishCode.take 6
shrincs_block finishVfSym := symRun {} finishVfCode 0x1000#64 6
private theorem finishVfInd : allPcIndep finishVfCode = true := rfl
theorem dh_lf1_pre {image : Image} {p : Word} (hc : CodeAt image p (CODE_decode_hmsg_fields.take 50)) (s : MachineState) (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 22) ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 17 rfl (by decide) dhSymA dhIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by simp [Result.obligs, dhSymA.res, Oblig.all])
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 26) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := v1 _
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 26 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide),
      shl_nat 7 (by decide) (by omega), show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := v1 _
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 20 else 17) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1050#64 else 0x1044#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 20) ∧ RegsPreserved [.x7, .x16, .x28] t1 t2 ∧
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
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 17 3 rfl (by decide) dhSymA2 dhIndA2 rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 960, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 20 2 rfl (by decide) dhSymA3 dhIndA3 rfl rfl t2 p2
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
structure HeadAt (t : MachineState) (P : Pos p60) (o : Nat) : Prop where
  pos : t.getMem 0x10e0#64 = BitVec.ofNat 64 P.nat
  leaf : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (P.leafAt l)
  own0 : t.getMem 0x1110#64 = BitVec.ofNat 64 o
  uLog : t.getMem 0x1118#64 = BitVec.ofNat 64 P.uLog
theorem leafAt_eq (P : Pos p60) : P.leafAt 0 = P.lf0.val ∧ P.leafAt 1 = P.lf1.val ∧ P.leafAt 2 = P.lf2.val ∧ P.leafAt 3 = P.lf3.val := ⟨rfl, rfl, rfl, rfl⟩
theorem dh_lf1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 22) ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) :=
  dh_lf1_pre (by simpa only [List.drop_zero, show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] using CodeAt.sub hc 0 50 (by decide)) s hpc a hout
theorem dh_store_pre {image : Image} {p : Word} (hc : CodeAt image p (CODE_decode_hmsg_fields.take 50)) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 22)) (a : BitVec 256)
    (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 28 28 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 50) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (leafRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have s1 := symRun_reloc dhSymB dhIndB (CodeAt.sub hc 22 28 (by decide)) s hpc (by
    simp only [Result.obligs, dhSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 22) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h16', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 17 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 17 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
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
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 50) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  refine ⟨_, s1, p1, r1, m1, H, ?_, e28⟩
  rw [leafRaw, show 2^81 = 2^35 * 2^46 from rfl, Nat.mod_mul_right_div_self, digestLeafBits, e6]
theorem dh_store {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 22)) (a : BitVec 256)
    (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 28 28 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 50) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (leafRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) :=
  dh_store_pre (by simpa only [List.drop_zero, show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] using CodeAt.sub hc 0 50 (by decide)) s hpc a h31 h14 h15 h16 h13 h12
theorem dh_lf1_pre_vf {image : Image} {p : Word} (hc : CodeAt image p (CODE_decode_hmsg_fields_vf.take 48)) (s : MachineState) (hpc : s.pc = p)
    (h5 : s.getReg .x5 = 0x1040#64) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 20 ∧ cyc ≤ 26 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 20) ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  have hA : ((CODE_decode_hmsg_fields_vf.take 48).drop 0).take 15 = dhAVf := by decide +kernel
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 15 hA (by decide) dhSymAVf dhIndAVf rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp only [Result.obligs, dhSymAVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem (s.getReg .x5 + 8#64) >>> 26) 39#64 <<< 7 + (s.getMem (s.getReg .x5) >>> 18 &&& 127#64) := v1 _
    rw [e, h5, show (0x1040#64 : Word) + 8#64 = 0x1048#64 from rfl,
      show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 26 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide),
      shl_nat 7 (by decide) (by omega), show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := v1 _
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 18 else 15) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1048#64 else 0x103c#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 18) ∧ RegsPreserved [.x7, .x16, .x28] t1 t2 ∧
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
      have hA2 : ((CODE_decode_hmsg_fields_vf.take 48).drop 15).take 3 = dhA2 := by decide +kernel
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 15 3 hA2 (by decide) dhSymA2 dhIndA2 rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 960, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  have hA3 : ((CODE_decode_hmsg_fields_vf.take 48).drop 18).take 2 = dhA3 := by decide +kernel
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 18 2 hA3 (by decide) dhSymA3 dhIndA3 rfl rfl t2 p2
  replace r3 : RegsPreserved [.x16, .x28] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymAVf.res, dhSymA3.res]; omega
  · simp only [dhSymAVf.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide), v1 _]; exact h5
  · rw [r3 _ (by decide), r2 _ (by decide), v1 _]; change s.getReg .x5 + 160#64 = _; rw [h5]; rfl
  · rw [r3 _ (by decide), r2 _ (by decide), v1 _]; change s.getMem (s.getReg .x5) = _; rw [h5]; exact w0
  · rw [r3 _ (by decide), r2 _ (by decide), v1 _]; change s.getMem (s.getReg .x5 + 8#64) = _; rw [h5]; exact w1
  · have e : t3.getReg .x16 = t2.getReg .x16 + rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e16, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add, hval]

theorem dh_store_pre_vf {image : Image} {p : Word} (hc : CodeAt image p (CODE_decode_hmsg_fields_vf.take 48)) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 20)) (a : BitVec 256)
    (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 28 28 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 48) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (leafRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have hB : CodeAt image (p + BitVec.ofNat 64 (4 * 20)) dhB := by
    have h := CodeAt.sub hc 20 28 (by decide)
    rwa [show ((CODE_decode_hmsg_fields_vf.take 48).drop 20).take 28 = dhB from by decide +kernel] at h
  have s1 := symRun_reloc dhSymB dhIndB hB s hpc (by
    simp only [Result.obligs, dhSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 20) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h16', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 17 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 17 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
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
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 48) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  refine ⟨_, s1, p1, r1, m1, H, ?_, e28⟩
  rw [leafRaw, show 2^81 = 2^35 * 2^46 from rfl, Nat.mod_mul_right_div_self, digestLeafBits, e6]

theorem finish_digest_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 48)) (a : BitVec 256)
    (h5 : s.getReg .x5 = 0x1040#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (hw : s.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2)) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 57) ∧
      RegsPreserved [.x16,.x17,.x29,.x30] s t ∧ MemEqOutside [(0x1500,0x1510)] s t ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  have hf : CodeAt image (p + BitVec.ofNat 64 (4 * 48)) finishVfCode := by
    have h := CodeAt.sub hc 48 6 (by decide)
    rwa [show (CODE_decode_hmsg_fields_vf.drop 48).take 6 = finishVfCode from by decide +kernel] at h
  have sy := symRun_reloc finishVfSym finishVfInd hf s hpc (by
    simp only [Result.obligs, finishVfSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  generalize hq : finishVfSym.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 48) - 0x1000#64) = q at *
  have py : (finishVfSym.res.st.toState s q).pc = p + BitVec.ofNat 64 (4 * 54) :=
    hq.symm.trans (bv_reloc_off p _ _ _ (by simp [finishVfSym.res, E.eval]))
  have ry : RegsPreserved [.x29] s (finishVfSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have my : MemEqOutside [(0x1500,0x1510)] s (finishVfSym.res.st.toState s q) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h := hm _ (List.mem_singleton_self _)
    simp only at h
    simp only [finishVfSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h5] <;> lane_ne
  have k0 : (finishVfSym.res.st.toState s q).getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) := by
    have e := read_reg finishVfSym.res.st s q .x5 1216#64 rfl
    rw [h5] at e
    refine e.trans ?_
    change s.getReg .x15 >>> 17 &&& 511#64 = _
    rw [h15, shr_nat 17 (dw_lt a 1)]
    exact and_nat 9 (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) (dw_lt a 1))
  have k1 : (finishVfSym.res.st.toState s q).getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) := by
    have e := read_reg finishVfSym.res.st s q .x5 1224#64 rfl
    rw [h5] at e
    refine e.trans ?_
    change s.getMem (s.getReg .x5 + 16#64) &&& 511#64 = _
    rw [h5, show s.getMem (0x1040#64 + 16#64) = _ from hw]
    exact and_nat 9 (by decide) (dw_lt a 2)
  generalize finishVfSym.res.st.toState s q = y at *
  have hD : (CODE_decode_hmsg_fields_vf.drop 54).take 3 = dhD := by decide +kernel
  obtain ⟨t, st, vt, pt, rt, mt⟩ := plain_block hc 54 3 hD (by decide) dhSymD rfl rfl rfl y py
  replace rt : RegsPreserved [.x16,.x17,.x30] y t := rt _ rfl
  have y5 := (ry .x5 (by decide)).trans h5
  refine ⟨_, sy.trans st, pt.trans (bv_reloc_off p _ _ _ (by simp [dhSymD.res, E.eval])),
    ry.trans rt (by decide) (by decide),
    fun m h => (mt m).trans (my m h), (mt _).trans k0, (mt _).trans k1, ?_, ?_, ?_⟩
  all_goals rw [vt]; simp [dhSymD.res, RegFile.get, E.eval, BinOp.eval, y5]
theorem finish_digest {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hf : CodeAt image (p + 0x17e8#64) finishCode) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 50)) (a : BitVec 256)
    (h5 : s.getReg .x5 = 0x1040#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (hw : s.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2)) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = p + BitVec.ofNat 64 (4*61) ∧
      RegsPreserved [.x16,.x17,.x29,.x30] s t ∧ MemEqOutside [(0x1500,0x1510)] s t ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨x, sx, _, px, rx, mx⟩ := plain_block hc 50 1 rfl (by decide) dhSymC dhIndC rfl rfl s hpc
  replace rx : RegsPreserved [] s x := rx _ rfl
  have hp : x.pc = p + 0x17e8#64 := px.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval]))
  have g5 := (rx .x5 (by decide)).trans h5
  have g15 := (rx .x15 (by decide)).trans h15
  have sy := symRun_reloc finishSym finishInd hf x hp (by
    simp only [Result.obligs, finishSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  generalize hq : finishSym.res.pc.eval x + (p + 0x17e8#64 - 0x1000#64) = q at *
  have py : (finishSym.res.st.toState x q).pc = p + BitVec.ofNat 64 (4*58) :=
    hq.symm.trans (bv_reloc_off p _ _ _ (by simp [finishSym.res, E.eval]))
  have ry : RegsPreserved [.x29] x (finishSym.res.st.toState x q) := SymState.regsPreserved rfl x _
  have my : MemEqOutside [(0x1500,0x1510)] x (finishSym.res.st.toState x q) := by
    refine SymState.memEqOutside x _ fun kv hkv m hm => ?_
    have h := hm _ (List.mem_singleton_self _)
    simp only at h
    simp only [finishSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, g5] <;> lane_ne
  have k0 : (finishSym.res.st.toState x q).getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) := by
    have e := read_reg finishSym.res.st x q .x5 1216#64 rfl
    rw [g5] at e
    refine e.trans ?_
    change x.getReg .x15 >>> 17 &&& 511#64 = _
    rw [g15, shr_nat 17 (dw_lt a 1)]
    exact and_nat 9 (by decide) (lt_of_le_of_lt (Nat.div_le_self _ _) (dw_lt a 1))
  have k1 : (finishSym.res.st.toState x q).getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) := by
    have e := read_reg finishSym.res.st x q .x5 1224#64 rfl
    rw [g5] at e
    refine e.trans ?_
    change x.getMem (x.getReg .x5 + 16#64) &&& 511#64 = _
    rw [g5, mx, show s.getMem (0x1040#64 + 16#64) = _ from hw]
    exact and_nat 9 (by decide) (dw_lt a 2)
  generalize finishSym.res.st.toState x q = y at *
  obtain ⟨t, st, vt, pt, rt, mt⟩ := plain_block hc 58 3 rfl (by decide) dhSymD rfl rfl rfl y py
  replace rt : RegsPreserved [.x16,.x17,.x30] y t := rt _ rfl
  have y5 := (ry .x5 (by decide)).trans g5
  refine ⟨_, (sx.trans sy).trans st, pt.trans (bv_reloc_off p _ _ _ (by simp [dhSymD.res, E.eval])),
    (rx.trans ry (c := [.x29]) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun m h => (mt m).trans ((my m h).trans (mx m)), (mt _).trans k0, (mt _).trans k1, ?_, ?_, ?_⟩
  all_goals rw [vt]; simp [dhSymD.res, RegFile.get, E.eval, BinOp.eval, y5]
private def dl4 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 61).take 9
private def dl3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 70).take 9
shrincs_block dlSym4 := symRun {} dl4 0x1000#64 50
shrincs_block dlSym3 := symRun {} dl3 0x1000#64 50
private theorem dlInd4 : allPcIndep dl4 = true := rfl
private theorem dlInd3 : allPcIndep dl3 = true := rfl
theorem leaf_turn4 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 2) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 61)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 2 then 61 else 70) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 4) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 4 + T % 2 ^ 4) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 4) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym4 dlInd4 (CodeAt.sub hc 61 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym4.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 61) - 0x1000#64) = q1 at *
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
theorem leaf_turn3 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 70)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 70 else 79) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 3) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 3 + T % 2 ^ 3) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 3) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym3 dlInd3 (CodeAt.sub hc 70 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 70) - 0x1000#64) = q1 at *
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
structure LeafInv (t : MachineState) (X : Nat) (O : Nat → Nat) (r : Nat) : Prop where
  x16 : t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)
  x6 : t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r)
  x28 : t.getReg .x28 = BitVec.ofNat 64 (O r)
  x17 : t.getReg .x17 = 0x1470#64
  x30 : r < 2 → t.getReg .x30 = 0x1410#64
  leaf : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1400 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ leafBit j % 2 ^ roundL j)
  own : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1480 + 8 * j)) = BitVec.ofNat 64 (O j)
def leafPc (r : Nat) : Nat := if r < 2 then 61 else if r < 14 then 70 else 79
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
      ∃ t, Steps image s (9 * n) (9 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 79) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInv t X O 14 ∧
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
private def dlVf := (CODE_decode_hmsg_fields_vf.drop 57).take 13
shrincs_block dlSymVf := symRun {} dlVf 0x1000#64 13
private theorem dlIndVf : allPcIndep dlVf = true := rfl
def leafPcVf (r : Nat) : Nat := if r < 14 then 57 else 70
theorem leaf_turn_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 57)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 57 else 70) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSymVf dlIndVf (CodeAt.sub hc 57 13 (by decide)) s hpc (by
    simp only [Result.obligs, dlSymVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSymVf.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 57) - 0x1000#64) = q1 at *
  have hult : (s.getReg .x16).ult (s.getReg .x30) = decide (r < 2) := by
    rw [h16, h30, bv_ult_nat (by omega : 0x1400 + 8 * r < 2 ^ 64) (by omega : 0x1400 + 8 * 2 < 2 ^ 64)]
    simp only [decide_eq_decide]; omega
  have hm : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → (dlSymVf.res.st.toState s q1).getMem m = s.getMem m := fun m h1 h2 => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSymVf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, s1, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, hm⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSymVf.res, E.eval, BinOp.eval, CmpOp.eval, e16, h17, bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
    by_cases h : r + 1 < 14
    · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · simp only [SymState.toState_getReg, RegFile.get, dlSymVf.res, E.eval, BinOp.eval, CmpOp.eval, hult, decide_eq_true_eq]
    by_cases h2 : r < 2
    · rw [if_pos h2, show roundL r = 4 from if_pos h2, h6,
        show ((1 : Word) + 3#64).toNat % 64 = 4 from rfl]
      exact shr_nat 4 hT
    · rw [if_neg h2, show roundL r = 3 from (if_neg h2).trans (if_pos hr), h6,
        show ((0 : Word) + 3#64).toNat % 64 = 3 from rfl]
      exact shr_nat 3 hT
  · simp only [SymState.toState_getReg, RegFile.get, dlSymVf.res, E.eval, BinOp.eval, CmpOp.eval, hult, decide_eq_true_eq]
    by_cases h2 : r < 2
    · rw [if_pos h2, show roundL r = 4 from if_pos h2, h6, h28,
        show (1 : Word) <<< ((3#64 : Word).toNat % 64) + 7#64 = 15#64 from rfl,
        show ((1 : Word) + 3#64).toNat % 64 = 4 from rfl]
      have eT : BitVec.ofNat 64 T &&& 15#64 = BitVec.ofNat 64 (T % 2 ^ 4) := and_nat 4 (by decide) hT
      rw [eT, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm,
        ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
    · rw [if_neg h2, show roundL r = 3 from (if_neg h2).trans (if_pos hr), h6, h28,
        show (0 : Word) <<< ((3#64 : Word).toNat % 64) + 7#64 = 7#64 from rfl,
        show ((0 : Word) + 3#64).toNat % 64 = 3 from rfl]
      have eT : BitVec.ofNat 64 T &&& 7#64 = BitVec.ofNat 64 (T % 2 ^ 3) := and_nat 3 (by decide) hT
      rw [eT, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega), Nat.add_comm,
        ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
  · have h := read_reg dlSymVf.res.st s q1 .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h
    refine h.trans ?_
    simp only [E.eval, BinOp.eval, CmpOp.eval, hult, h6, decide_eq_true_eq]
    by_cases h2 : r < 2
    · rw [if_pos h2, show roundL r = 4 from if_pos h2,
        show (1 : Word) <<< ((3#64 : Word).toNat % 64) + 7#64 = 15#64 from rfl]
      exact and_nat 4 (by decide) hT
    · rw [if_neg h2, show roundL r = 3 from (if_neg h2).trans (if_pos hr),
        show (0 : Word) <<< ((3#64 : Word).toNat % 64) + 7#64 = 7#64 from rfl]
      exact and_nat 3 (by decide) hT
  · have h := read_reg dlSymVf.res.st s q1 .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28
theorem leaf_step_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) (r : Nat) (hr : r < 14) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * leafPcVf r)) (hI : LeafInv s X O r) (h30 : s.getReg .x30 = 0x1410#64) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPcVf (r + 1)) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29] s t ∧ LeafInv t X O (r + 1) ∧
      t.getReg .x30 = 0x1410#64 ∧ MemEqOutside [(0x1400, 0x1500)] s t := by
  have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
  have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
    refine lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) ?_; omega
  have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
  rw [leafPcVf, if_pos hr] at hpc
  obtain ⟨t, st, pt, rt, e16, e6, e28, w1, w2, mt⟩ :=
    leaf_turn_vf hc r _ (O r) hr hT (hO r) s hpc hI.x16 hI.x17 h30 hI.x6 hI.x28
  refine ⟨t, st, by rw [pt, leafPcVf], rt,
    ⟨e16, ?_, by rw [e28, hOs r hr], (rt _ (by decide)).trans hI.x17, fun _ => (rt _ (by decide)).trans h30, fun j hj => ?_, fun j hj => ?_⟩,
    (rt _ (by decide)).trans h30, fun m hm => ?_⟩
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
theorem leaf_loop_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPcVf r) → LeafInv s X O r → s.getReg .x30 = 0x1410#64 →
      ∃ t, Steps image s (13 * n) (13 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 70) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29] s t ∧ LeafInv t X O 14 ∧
        MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI _
    obtain rfl : r = 14 := hr
    exact ⟨s, Steps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI h30
    obtain ⟨t, st, pt, rt, It, t30, mt⟩ := leaf_step_vf hc X hX O hO hOs r (by omega) s hpc hI h30
    obtain ⟨u, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It t30
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, mt.trans mu⟩
theorem owner_lt (U : Nat) (hU : U ≤ 512) (hU0 : 0 < U) (c : Choice) : ∀ r, owner U c r < 512
  | 0 => lt_of_lt_of_le (Nat.mod_lt _ hU0) hU
  | r + 1 => by rw [owner]; split_ifs; exacts [Nat.mod_lt _ (by decide), by decide]
private def rkCut (i n : Nat) := (ranksCode.drop i).take n
shrincs_block rkSym := symRun {} (rkCut 12 5) 0x1000#64 5
private theorem rkInd : allPcIndep (rkCut 12 5) = true := rfl
theorem rk_turn {image : Image} {p : Word} (hc : CodeAt image p ranksCode) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 12))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps image s 5 11 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 12 else 17) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (T % 255) ∧ ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have st := symRun_reloc rkSym rkInd (CodeAt.sub hc 12 5 (by decide)) s hpc (by
    simp only [Result.obligs, rkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
    lane_acc)
  generalize hq : rkSym.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 12) - 0x1000#64) = q at *
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [h16]; exact bv_ofNat_add _ 8
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, fun m h => ?_⟩
  · rw [SymState.toState_pc, ← hq]
    simp only [rkSym.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · rw [← rv64_divu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; rfl
  · have e := read_reg rkSym.res.st s q .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at e
    rw [e, ← rv64_remu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; rfl
  · rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [rkSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h16, BitVec.add_zero] using h
theorem rk_loop {image : Image} {p : Word} (hc : CodeAt image p ranksCode) (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 12) → s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, Steps image s (5 * (n + 1)) (11 * (n + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 17) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (T / 255 ^ j % 255)) ∧ MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc h16 h30 h7 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc h16 h30 h7 h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl
      have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc h16 h30 h7 h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc A Q T h8 (by omega) hE hT s hpc h16 h30 h7 h6
    rw [if_pos (by omega)] at pt
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt e16
      ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) e6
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
private def dfA := (CODE_decode_hmsg_fields.drop 79).take 3
shrincs_block dfJump := symRun {} dfA 0x1000#64 3
private theorem dfInd : allPcIndep dfA = true := rfl
shrincs_block dfLast := symRun {} (rkCut 0 7) 0x1000#64 7
private theorem dfLastInd : allPcIndep (rkCut 0 7) = true := rfl
theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hr : CodeAt image (p + 0x1804#64) ranksCode) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79)) (W : Nat) (hW : W < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, Steps image s 10 16 t ∧ t.pc = p + 0x1804#64 + BitVec.ofNat 64 (4 * 7) ∧
      RegsPreserved [.x6,.x7,.x28] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (W / 2^26 / 5265 % 255) ∧
      MemEqOutside [(0x1470,0x1478), (0x14f0,0x14f8), (0x1570,0x1578)] s t := by
  have s1 := symRun_reloc dfJump dfInd (CodeAt.sub hc 79 3 (by decide)) s hpc (by
    simp only [Result.obligs, dfJump.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfJump.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 79) - 0x1000#64) = q1 at *
  have p1 : (dfJump.res.st.toState s q1).pc = p + 0x1804#64 := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfJump.res, E.eval]))
  have r1 : RegsPreserved [] s (dfJump.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x14f8), (0x1570, 0x1578)] s (dfJump.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfJump.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfJump.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfJump.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfJump.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfJump.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  generalize dfJump.res.st.toState s q1 = x at *
  have g16 := (r1 .x16 (by decide)).trans h16
  have g15 := (r1 .x15 (by decide)).trans h15
  have st := symRun_reloc dfLast dfLastInd (CodeAt.sub hr 0 7 (by decide)) x
    (p1.trans (BitVec.add_zero _).symm) (by
      simp only [Result.obligs, dfLast.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16]; decide)
  generalize hq : dfLast.res.pc.eval x + (p + 0x1804#64 + BitVec.ofNat 64 (4*0) - 0x1000#64) = q at *
  have mt (m : Word) (h : m ≠ 0x1570#64) : (dfLast.res.st.toState x q).getMem m = x.getMem m := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dfLast.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, g16]
    exact h
  have rt : RegsPreserved [.x6,.x7,.x28] x (dfLast.res.st.toState x q) := SymState.regsPreserved rfl x _
  refine ⟨_, s1.trans st, hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [dfLast.res, E.eval])),
    r1.trans rt (by decide) (by decide), rfl, (mt _ (by decide)).trans w14, (mt _ (by decide)).trans o14, ?_, ?_⟩
  · have e := read_reg dfLast.res.st x q .x16 256#64 rfl
    rw [g16] at e
    refine e.trans ?_
    change rv64_remu (rv64_divu (x.getReg .x15 >>> 26) 5265#64) 255#64 = _
    rw [g15, shr_nat 26 hW, rv64_divu_ofNat _ 5265 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  · intro m hm
    refine (mt m ?_).trans (m1 m hm)
    rintro rfl
    exact (by decide : ¬((0x1570#64 : Word).toNat < 0x1570 ∨ 0x1578 ≤ (0x1570#64 : Word).toNat))
      (hm (0x1570,0x1578) (by simp))
shrincs_block dfSymB := symRun {} (rkCut 7 5) 0x1000#64 5
shrincs_block dfSymC := symRun {} (rkCut 17 3) 0x1000#64 3
private theorem dfIndB : allPcIndep (rkCut 7 5) = true := rfl
private theorem dfIndC : allPcIndep (rkCut 17 3) = true := rfl
theorem df_words {image : Image} {p : Word} (hc : CodeAt image p ranksCode) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 7)) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, Steps image s 72 144 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (dw a 2 / 2^9 / 255 ^ j % 255)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (dw a 3 / 255 ^ j % 255)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 7 5 rfl (by decide) dfSymB dfIndB rfl s hpc (by
    simp only [Result.obligs, dfSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  replace r1 : RegsPreserved [.x6, .x16, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dw a 2 / 2^9) := by
    have e : t1.getReg .x6 = s.getMem (s.getReg .x5 + 16#64) >>> 9 := v1 _
    rw [e, h5, show s.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 9 l2]
  have e16a : t1.getReg .x16 = 0x1510#64 := by
    have e : t1.getReg .x16 = s.getReg .x16 + 160#64 := v1 _
    rw [e, h16]; rfl
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1 .x7 (by decide)).trans h7
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hc 0x1540 (by decide) 5 0x1510 _ rfl rfl (by omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval])))
    e16a e30 e7 e6
  have g5 : t2.getReg .x5 = 0x1040#64 := (r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans h5)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 17 3 rfl (by decide) dfSymC dfIndC rfl t2 p2 (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dw a 3) := by
    have e : t3.getReg .x6 = t2.getMem (t2.getReg .x5 + 24#64) := v3 _
    rw [e, g5, m2 _ (by decide), m1, show s.getMem (0x1040#64 + 24#64) = _ from hout_dw hout 3 (by decide)]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 12) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hc 0x1570 (by decide) 5 0x1540 _ rfl rfl l3 t3 q3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) f6
  have k5 : t4.getReg .x5 = 0x1040#64 := (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans g5)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hc 17 3 rfl (by decide) dfSymC dfIndC rfl t4 p4 (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k5]; decide)
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 20) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t5 := (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (Steps.of_ret hc 20 rfl t5 q5)).of_eq rfl rfl, ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)
theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hf : CodeAt image (p + 0x17e8#64) finishCode) (hrk : CodeAt image (p + 0x1804#64) ranksCode)
    (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 269 ∧ cyc ≤ 353 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : leafRaw a < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + leafRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1 hc s hpc a hout
  obtain ⟨x, sx, px, rx, mx, H2, e6, e28⟩ := dh_store hc t1 p1 a g31 g14 g15 g16
    ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t2, sf, p2, rf, mf, k0, k1', e16, e17, e30⟩ := finish_digest hc hf x px a
    ((rx _ (by decide)).trans g5) ((rx _ (by decide)).trans g15)
    ((mx _ (by decide)).trans ((m1 _).trans (hout_dw hout 2 (by decide))))
  have s2 := sx.trans sf
  have r2 : RegsPreserved [.x6,.x7,.x16,.x17,.x28,.x29,.x30] t1 t2 := rx.trans rf (by decide) (by decide)
  have m2 : MemEqOutside [(0x10e0,0x1120),(0x1500,0x1510)] t1 t2 := fun m hm =>
    (mf m (fun r h => hm r (List.mem_cons_of_mem _ h))).trans
      (mx m (fun r h => hm r (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self ..)))
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop hc (leafRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, (rf _ (by decide)).trans e6, by rw [rf _ (by decide), e28, hO0], e17, fun _ => e30,
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k14, m4⟩ := df_mid hc hrk t3 p3 (dw a 1) l1 I3.x16
    (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hrk t4 p4 a hout4
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) h7 ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = x.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3, mf] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := digestRanks a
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
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8*r)) = BitVec.ofNat 64 ((dgChoice a).wd ⟨r, hr⟩).val
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · exact (hi 0x1500#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k0.trans (congrArg (BitVec.ofNat 64) q0.symm))))
    · exact (hi 0x1508#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k1'.trans (congrArg (BitVec.ofNat 64) q1.symm))))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [show 0x1500 + 8*(2+j) = 0x1510 + 8*j by omega, w5 j (by omega), ← q2 j (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [show 0x1500 + 8*(8+j) = 0x1540 + 8*j by omega, w6 j (by omega), ← q3 j (by omega)]
    · exact (hi 0x1570#64 (by decide)).trans (k14.trans (congrArg (BitVec.ofNat 64) q14.symm))
end ShrincsGolfCandidate.CodeW.Dig.M
-- 2026-12-18, Kasimir. Paired input in the four-word machine view.
-- SkelCodec in PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (answerE allowed readAll out)
open CodeW.Dig.M (dgRaw dgF1 dgF2 dgF3 dgV1 dgV3 dg_fields dw dw_lt)
open PairedVerify (Item)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def joint (a : BitVec 256) := dgF1 a / 1342575 * 65536 + dgF3 a / 281474976710656
def good (a : BitVec 256) := dgF1 a < 274877462925 ∧ joint a < 13288016000
def item (a : BitVec 256) (h : allowed a) : Item :=
  ⟨(out (readAll a h)).1,(readAll a h).2.1⟩
theorem fields (a : BitVec 256) :
    (answerE a).1.val = dgRaw a ∧ (answerE a).2.val.x = dgF1 a ∧
    (answerE a).2.val.y = dgF2 a ∧ (answerE a).2.val.z = dgF3 a := by
  obtain ⟨x,y,z,t⟩ := dg_fields a
  rw [x,y,z,t]
  let n := a.toNat
  have hn : n < 2^256 := a.isLt
  change n%2^64 + 2^64 * (n/2^64%2^26 + 2^26*(n/2^64/2^26/2^38%2^9)) = _ ∧
    n/2^64/2^26%2^38 = _ ∧ n/2^64/2^26/2^38/2^9%2^55 = _ ∧
    n/2^64/2^26/2^38/2^9/2^55 = _
  simp only [dw,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.reduceMul,
    Nat.reducePow,Nat.div_one]
  unfold n at *
  omega
theorem allowed_iff (a : BitVec 256) : allowed a ↔ good a := by
  have valid := (answerE a).2.property
  obtain ⟨-,x,_,z⟩ := fields a
  unfold allowed SelectorGate.accept
  rw [and_iff_right valid,SelectorGate.gate,x,z]
  rfl
theorem carry (a : BitVec 256) (h : allowed a) :
    (out (readAll a h)).2.2.val = joint a % 98000 := by
  obtain ⟨-,x,_,z⟩ := fields a
  change SelectorGate.gate (answerE a).2.val % 98000 = _
  rw [SelectorGate.gate,x,z]; rfl
private theorem same_pos (x y : HTPos)
    (a : x.lf0.val = y.lf0.val) (b : x.lf1.val = y.lf1.val)
    (c : x.lf2.val = y.lf2.val) (d : x.lf3.val = y.lf3.val) : x = y := by
  cases x; cases y
  rw [HTPos.mk.injEq]
  exact ⟨Fin.ext a, Fin.ext b, Fin.ext c, Fin.ext d⟩
theorem saved_position (a : BitVec 256) (h : allowed a) :
    (item a h).pos = dgPos a := by
  have base := fields a
  let n := (answerE a).1.val
  let x := (answerE a).2.val.x
  have hn : n = dgRaw a := base.1
  have hx : x = dgF1 a := base.2.1
  have v1 : n/512/512%128 + 128*(x % 1342575 % 39) = dgV1 a := by
    rw [hn,hx,dgV1]; omega
  have v3 : n/512/512/128%16 + 16*(x % 1342575 / 39 % 135) = dgV3 a := by
    rw [hn,hx,dgV3]; omega
  apply same_pos
  · exact congrArg (· % 512) hn
  · exact congrArg (pickLeaf 1) v1
  · exact congrArg (fun y => y / 512 % 512) hn
  · exact congrArg (pickLeaf 3) v3
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. The paired ranks change no owner or leaf bit.
-- The old leaf extractor remains justified by CodeWDigB from PR 1008.
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (allowed answerE leaves_at start)
open CodeW.Dig.M (dgRaw)
open PairedVerify (Item)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
theorem same_u (a : BitVec 256) (h : allowed a) : (item a h).ch.u = (dgChoice a).u := by
  apply Fin.ext
  change (answerE a).1.val / 512 / 512 / 128 / 16 % 64 = dgRaw a / 2^29 % 64
  rw [(fields a).1]; omega
private def packed (n i : Nat) :=
  n / 512 / 512 / 128 / 16 / 64 / 16 / 16 % (64^6) / 64^i % 64
private theorem pair (a : BitVec 256) (h : allowed a) (i : Nat) (hi : i < 6) :
    (item a h).ch.leaf (2+2*i) = (dgChoice a).leaf (2+2*i) ∧
    (item a h).ch.leaf (3+2*i) = (dgChoice a).leaf (3+2*i) := by
  have e := leaves_at (item a h).c ⟨i,hi⟩
  have b : (item a h).ch.leaf (2+2*i) = packed (answerE a).1.val i % 8 := e.1
  have d : (item a h).ch.leaf (3+2*i) = packed (answerE a).1.val i / 8 := by
    rw [show 3+2*i = (2+2*i)+1 by omega]; exact e.2
  rw [b,d,(fields a).1]
  rw [CodeW.Choice.leaf, CodeW.Choice.leaf, dif_pos (show 2+2*i < 15 by omega),
    dif_pos (show 3+2*i < 15 by omega)]
  change _ = dgRaw a / 2^29 / 2^CodeW.Dig.leafBit (2+2*i) % 2^CodeW.roundL (2+2*i) ∧
    _ = dgRaw a / 2^29 / 2^CodeW.Dig.leafBit (3+2*i) % 2^CodeW.roundL (3+2*i)
  unfold packed CodeW.Dig.leafBit CodeW.roundL
  interval_cases i <;> norm_num <;> omega
theorem same_leaf (a : BitVec 256) (h : allowed a) (r : Nat) (hr : r < 15) :
    (item a h).ch.leaf r = (dgChoice a).leaf r := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 14 ∨ 2 ≤ r ∧ r < 14 by omega) with rfl|rfl|rfl|hm
  · change (answerE a).1.val / 512 / 512 / 128 / 16 / 64 % 16 = dgRaw a / 2^29 / 2^6 % 16
    rw [(fields a).1]; omega
  · change (answerE a).1.val / 512 / 512 / 128 / 16 / 64 / 16 % 16 = dgRaw a / 2^29 / 2^10 % 16
    rw [(fields a).1]; omega
  · change (answerE a).1.val / 512 / 512 / 128 / 16 / 64 / 16 / 16 / (64^6) % 4 =
      dgRaw a / 2^29 / 2^50 % 4
    rw [(fields a).1]; omega
  obtain ⟨x,y⟩ := pair a h ((r-2)/2) (by omega)
  rcases (show r = 2+2*((r-2)/2) ∨ r = 3+2*((r-2)/2) by omega) with e|e
  · rw [e]; exact x
  · rw [e]; exact y
theorem same_owner (a : BitVec 256) (h : allowed a) (r : Nat) :
    (item a h).owner r = CodeW.owner (dgPos a).U (dgChoice a) r := by
  unfold Item.owner
  rw [saved_position]
  induction r with
  | zero => rw [CodeW.owner, CodeW.owner,same_u]
  | succ r ih =>
    rw [CodeW.owner, CodeW.owner]
    by_cases hr : r < 15
    · have e := same_leaf a h r hr
      simp only [CodeW.Choice.leaf,dif_pos hr] at e
      simp only [dif_pos hr,ih,e]
    · simp only [dif_neg hr]
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. Paired nine-bit indices from four digest words.
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (answerE allowed readAll out)
open CodeW.Dig.M (dgRaw dgF1 dgF2 dgF3 dg_fields dw dw_lt)
open PairedVerify (Item weight pickMid midRank)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def evenRow (y sel : Nat) := (sel % 2)*256 + y % 256
def oddRow (z sel : Nat) := (1 - sel % 2)*256 + z % 256
theorem pair_slots (g : Item) (j : Fin 6) :
    let p := g.c.mid j
    index g (2+2*j.val) = p.1.val * 256 + p.2.1.2.val ∧
    index g (3+2*j.val) = (1-p.1.val) * 256 + p.2.2.2.val := by
  have a : 2 ≤ 2+2*j.val ∧ 2+2*j.val < 14 := by omega
  have b : 2 ≤ 3+2*j.val ∧ 3+2*j.val < 14 := by omega
  have c : (2+2*j.val) % 2 ≠ 1 := by omega
  have d : (3+2*j.val) % 2 = 1 := by omega
  have x : Fin.ofNat 6 ((2 + 2*j.val - 2)/2) = j := by
    apply Fin.ext; change _ % 6 = _; omega
  have y : Fin.ofNat 6 ((3 + 2*j.val - 2)/2) = j := by
    apply Fin.ext; change _ % 6 = _; omega
  simp only [index,slot,weight,pickMid,midRank,CodeW.Paired.energy,if_pos a,if_pos b,
    if_neg c,if_pos d,decide_eq_false c,decide_eq_true d,x,y,if_true,Bool.false_eq_true,if_false]
  omega
private theorem chunks_bit (b : Nat) (i : Nat) (hi : i < 6) :
    b % 64 / 2^i % 2 = b / 2^i % 2 := by
  interval_cases i <;> norm_num <;> omega
private theorem chunks_byte (b : Nat) (i : Nat) (hi : i < 6) :
    b % 281474976710656 / 256^i % 256 = b / 256^i % 256 := by
  interval_cases i <;> norm_num <;> omega
theorem paired_ranks (a : BitVec 256) (h : allowed a) (i : Nat) (hi : i < 6) :
    let g := item a h
    let y := dw a 2 / 2^9
    let z := dw a 3
    let sel := y / 2^48 / 2^i
    index g (2+2*i) = evenRow (y/256^i) sel ∧
    index g (3+2*i) = oddRow (z/256^i) sel := by
  obtain ⟨-,_,hy,hz⟩ := fields a
  obtain ⟨-,ey,ez,_⟩ := dg_fields a
  let f := (answerE a).2.val
  have b : ((item a h).c.mid ⟨i,hi⟩).1.val = f.y / 2^48 % 64 / 2^i % 2 := rfl
  have y : ((item a h).c.mid ⟨i,hi⟩).2.1.2.val = f.y % 281474976710656 / 256^i % 256 := rfl
  have z : ((item a h).c.mid ⟨i,hi⟩).2.2.2.val = f.z % 281474976710656 / 256^i % 256 := rfl
  have e := pair_slots (item a h) ⟨i,hi⟩
  dsimp only at e
  rw [b,y,z,chunks_bit _ i hi,chunks_byte _ i hi,chunks_byte _ i hi] at e
  unfold f at e
  rw [hy,hz,ey,ez,pow_zero,Nat.div_one] at e
  exact e
theorem edge_ranks (a : BitVec 256) (h : allowed a) :
    index (item a h) 0 = dw a 1 / 2^17 % 512 ∧
    index (item a h) 1 = dw a 2 % 512 ∧
    index (item a h) 14 = dw a 1 / 2^26 / 5265 % 255 := by
  obtain ⟨h0,h1,h14,_,_⟩ := CodeW.Dig.M.digestRanks a
  obtain ⟨hn,hx,_,_⟩ := fields a
  let n := (answerE a).1.val
  let t := n/512/512/128/16/64/16/16/(64^6)/4
  have e : t < 512*512 := by
    have l : n < 2^99 := (answerE a).1.isLt
    unfold t; omega
  refine ⟨?_,?_,?_⟩
  · rw [← h0]
    change t % 512 = dgRaw a / 2^29 / 2^52 % 512
    unfold t n; rw [hn]; omega
  · rw [← h1]
    change t / 512 = dgRaw a / 2^29 / 2^61 % 512
    unfold t n at e ⊢
    omega
  · rw [← h14]
    change (answerE a).2.val.x % 1342575 / 39 / 135 = dgF1 a / 5265 % 255
    rw [hx]; omega
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. Paired input acceptance at the unchanged entry PC.
-- Reuse the leaf-position and return proofs from CodeWDigA in PR 1008,
-- 95b69c39d6fd (PiHiker from matejbester PR 974). All second and third
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Gate
open CodeW.Dig (pick)
open CodeW.Dig.M (dgRaw dgF1 dgF3 dgV3 dgV3_lt dg_fields dw dw_lt hout_dw
  read_block shr_nat shl_nat and_nat)
open CodeW.Paired (allowed readAll out)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
def CODE_check_hmsg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x00ff2337#32, 0x56830313#32, 0x0082b703#32, 0x01a75713#32, 0x00033383#32,
  0x08777263#32, 0x0182b803#32, 0x00833383#32, 0x02775e33#32, 0x010e1e13#32, 0x03085e93#32, 0x01de0e33#32,
  0x01033383#32, 0x067e7263#32, 0x01833383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32,
  0x02700393#32, 0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32,
  0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x00000613#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32,
  0x13800613#32, 0x027e5e33#32, 0x01c60633#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]
abbrev HMSG_BASE : Nat := 1342575
abbrev HMSG_Q1 : Nat := 204739
abbrev HMSG_K : Nat := 135592
abbrev HMSG_T : Nat := 98000
def ConstAt (s : MachineState) : Prop :=
  s.getMem 0xff2568#64 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) ∧
  s.getMem 0xff2570#64 = BitVec.ofNat 64 HMSG_BASE ∧
  s.getMem 0xff2578#64 = BitVec.ofNat 64 (HMSG_K * HMSG_T) ∧
  s.getMem 0xff2580#64 = BitVec.ofNat 64 HMSG_T
private def ckA : List (BitVec 32) := CODE_check_hmsg.take 8
private def ckD : List (BitVec 32) := (CODE_check_hmsg.drop 8).take 8
private def ckE : List (BitVec 32) := (CODE_check_hmsg.drop 16).take 17
private def ckF : List (BitVec 32) := (CODE_check_hmsg.drop 33).take 3
private def ckG : List (BitVec 32) := (CODE_check_hmsg.drop 36).take 3
private def ckH : List (BitVec 32) := (CODE_check_hmsg.drop 40).take 1
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
shrincs_block ckSymH := symRun {} ckH 0x1000#64 30
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl
private theorem ckIndH : allPcIndep ckH = true := rfl
theorem ck_fail {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 40)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) : ∃ u, Steps image t 2 2 u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 0#64 := by
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 40 1 rfl (by decide) ckSymH ckIndH rfl rfl t hpc
  replace r1 : RegsPreserved [.x10] t t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 41) := p1.trans (bv_reloc_off p _ _ _ (by simp [ckSymH.res, E.eval]))
  have r2 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (by decide)
  refine ⟨_, s1.trans (Steps.of_ret hc 41 rfl t1 p1), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r2 r h), fun m _ => (m1 m).trans (hm m)⟩, ?_⟩
  · change t1.getReg .x1 &&& ~~~1#64 = _
    rw [r2 _ (by decide)]
  · exact MachineState.getReg_setPC.trans (v1 _)
def CODE_check_hmsg_vf : List (BitVec 32) := [0x00060293#32, 0x00ff2337#32, 0x0082b703#32, 0x01a75713#32, 0x56833383#32, 0x08777063#32, 0x0182b803#32, 0x57033383#32, 0x02775e33#32, 0x010e1e13#32, 0x03085e93#32, 0x01de0e33#32, 0x57833383#32, 0x067e7063#32, 0x58033383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32, 0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x00000613#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x13800613#32, 0x027e5e33#32, 0x01c60633#32, 0x00008067#32, 0xdfdff06f#32]
theorem ck_good_pre {image : Image} {p : Word} (hc : CodeAt image p (CODE_check_hmsg.take 40)) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 16)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xff2568#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 16 17 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, h5, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 36 else 33) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 36) ∧ RegsPreserved [.x7, .x12, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 33 3 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 312, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1560 := v1 _
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 36 3 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 39) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (Steps.of_ret hc 39 rfl t3 p3), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact MachineState.getReg_setPC.trans (v3 _)
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]
theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 16)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xff2568#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) :=
  ck_good_pre (by simpa only [List.drop_zero, show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] using CodeAt.sub hc 0 40 (by decide)) s t hpc hr hm a G hG hro hout h5 h6 h14 h28
theorem checkHmsg_run {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 42 ∧ cyc ≤ 58 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match CodeW.Paired.decode a with
      | none => t.getReg .x10 = 0#64
      | some (pos, _, tag) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 tag.val ∧ t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 16 → cyc ≤ 34 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 40) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ good a →
      ∃ t k cyc, k ≤ 42 ∧ cyc ≤ 58 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match CodeW.Paired.decode a with
        | none => t.getReg .x10 = 0#64
        | some (pos, _, tag) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 tag.val ∧ t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail hc s t pt rt mt
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [CodeW.Paired.decode, dif_neg fun h => hno ((allowed_iff a).1 h)]; exact vu
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 8 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp [Result.obligs, ckSymA.res, Oblig.all])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := v1 _
  have g6 : t1.getReg .x6 = 0xff2568#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 8 else 40) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10a0#64 else 0x1020#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 8 8 rfl (by decide) ckSymD ckIndD rfl t1 p1' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5,g6]; decide)
  replace r4 : RegsPreserved [.x7, .x16, .x28, .x29] t1 t4 := r4 _ rfl
  have hG : joint a < 2 ^ 64 := by unfold joint; omega
  have d3 : s.getMem 0x1058#64 = BitVec.ofNat 64 (dgF3 a) := by
    rw [f3, pow_zero, Nat.div_one]; exact hout_dw hout 3 (by decide)
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (joint a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g5, g6, BitVec.reduceAdd, m1, c2, e14, d3,
      BitVec.reduceToNat,Nat.reduceMod]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide),
      shl_nat 16 (by decide) (by unfold HMSG_BASE; omega), shr_nat 48 (by omega),bv_ofNat_add]
    rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m1]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if joint a < HMSG_K * HMSG_T then 16 else 40) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (joint a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1080#64 else 0x1020#64) + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : joint a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r1.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m1 m)
  have s04 := s1.trans s4
  by_cases h4 : joint a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good hc s t4 p4' r04 m04 a (joint a) hG hro hout ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [ckSymA.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymD.res]; omega
  · have hh := (allowed_iff a).2 ⟨h1,h4⟩
    rw [CodeW.Paired.decode, dif_pos hh]
    change _ ∧ _ = BitVec.ofNat 64 (out (readAll a hh)).2.2.val ∧
      _ = BitVec.ofNat 64 (item a hh).pos.lf3.val ∧
      _ = BitVec.ofNat 64 (item a hh).pos.lf2.val
    rw [carry,saved_position]
    exact ⟨e10,e11,e12,e13⟩
private def ckAVf : List (BitVec 32) := CODE_check_hmsg_vf.take 6
private def ckDVf : List (BitVec 32) := (CODE_check_hmsg_vf.drop 6).take 8
private def ckEVf : List (BitVec 32) := (CODE_check_hmsg_vf.drop 14).take 17
private def ckFVf : List (BitVec 32) := (CODE_check_hmsg_vf.drop 31).take 3
private def ckGVf : List (BitVec 32) := (CODE_check_hmsg_vf.drop 34).take 2
shrincs_block ckSymAVf := symRun {} ckAVf 0x1000#64 30
shrincs_block ckSymDVf := symRun {} ckDVf 0x1000#64 30
shrincs_block ckSymEVf := symRun {} ckEVf 0x1000#64 30
shrincs_block ckSymFVf := symRun {} ckFVf 0x1000#64 30
shrincs_block ckSymGVf := symRun {} ckGVf 0x1000#64 30
private theorem ckIndAVf : allPcIndep ckAVf = true := rfl
private theorem ckIndDVf : allPcIndep ckDVf = true := rfl
private theorem ckIndEVf : allPcIndep ckEVf = true := rfl
private theorem ckIndFVf : allPcIndep ckFVf = true := rfl
private theorem ckIndGVf : allPcIndep ckGVf = true := rfl

theorem ck_good_pre_vf {image : Image} {p : Word} (hc : CodeAt image p (CODE_check_hmsg_vf.take 37)) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 14)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xff2000#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 23 ∧ cyc ≤ 35 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x5 = 0x1040#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  have hE : ((CODE_check_hmsg_vf.take 37).drop 14).take 17 = ckEVf := by decide +kernel
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 14 17 hE (by decide) ckSymEVf ckIndEVf rfl t hpc (by
    simp only [Result.obligs, ckSymEVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymEVf.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymEVf.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, h5, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 34 else 31) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymEVf.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  have e5_1 : t1.getReg .x5 = 0x1040#64 := (v1 _).trans h5
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 34) ∧ RegsPreserved [.x7, .x12, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      have hF : ((CODE_check_hmsg_vf.take 37).drop 31).take 3 = ckFVf := by decide +kernel
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 31 3 hF (by decide) ckSymFVf ckIndFVf rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymFVf.res, E.eval])), r2 _ rfl, m2, 312, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1560 := v1 _
      rw [v2]; simp only [ckSymFVf.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  have hG' : ((CODE_check_hmsg_vf.take 37).drop 34).take 2 = ckGVf := by decide +kernel
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 34 2 hG' (by decide) ckSymGVf ckIndGVf rfl rfl t2 p2
  replace r3 : RegsPreserved [.x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 36) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymGVf.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (Steps.of_ret hc 36 rfl t3 p3), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymEVf.res, ckSymGVf.res]; omega
  · simp only [ckSymEVf.res, ckSymGVf.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e5_1]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [ckSymGVf.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]

theorem ck_fail_vf {image : Image} (hc : CodeAt image Survive.VF_PC_check_hmsg CODE_check_hmsg_vf)
    (s t : MachineState) (hpc : t.pc = Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 37))
    (hr : RegsPreserved leafClob s t) (hm : ∀ m, t.getMem m = s.getMem m) :
    ∃ u, Steps image t 1 1 u ∧ u.pc = Survive.VF_PC_vf_fail ∧ RegsPreserved leafClob s u ∧ ∀ m, u.getMem m = s.getMem m := by
  have hsite : CodeAt image (Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 37)) [0xdfdff06f#32] := by
    have h := CodeAt.sub hc 37 1 (by decide)
    rwa [show (CODE_check_hmsg_vf.drop 37).take 1 = [0xdfdff06f#32] from by decide] at h
  have hf := (CodeAt.fetch_at hsite 0 0xdfdff06f#32 rfl t (by simpa using hpc)).trans
    (rfl : decodeInstruction 0xdfdff06f#32 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-516)))))
  have hs : ordinaryStep t (.base (.JAL .x0 (BitVec.ofInt 21 (-516)))) = some (t.setPC Survive.VF_PC_vf_fail) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hpc]
    exact congrArg t.setPC (by decide)
  exact ⟨t.setPC Survive.VF_PC_vf_fail, Steps.step hf hs (Steps.refl _), rfl,
    fun r h => MachineState.getReg_setPC.trans (hr r h), fun m => hm m⟩

theorem checkHmsg_vf_run {image : Image} (hc : CodeAt image Survive.VF_PC_check_hmsg CODE_check_hmsg_vf)
    (s : MachineState) (hpc : s.pc = Survive.VF_PC_check_hmsg)
    (h12 : s.getReg .x12 = 0x1040#64)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 52 ∧ Steps image s k cyc t ∧
      match CodeW.Paired.decode a with
      | none => t.pc = Survive.VF_PC_vf_fail ∧ RegsPreserved leafClob s t ∧ ∀ m, t.getMem m = s.getMem m
      | some (pos, _, tag) => Ret s t leafClob [] ∧ t.getReg .x5 = 0x1040#64 ∧
          t.getReg .x11 = BitVec.ofNat 64 tag.val ∧ t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
  have hc37 : CodeAt image Survive.VF_PC_check_hmsg (CODE_check_hmsg_vf.take 37) := by
    have h := CodeAt.sub hc 0 37 (by decide)
    rwa [show Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 0) = Survive.VF_PC_check_hmsg from by decide,
      List.drop_zero] at h
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 14 → cyc ≤ 20 → Steps image s k cyc t → t.pc = Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 37) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ good a →
      ∃ t k cyc, k ≤ 37 ∧ cyc ≤ 52 ∧ Steps image s k cyc t ∧
        match CodeW.Paired.decode a with
        | none => t.pc = Survive.VF_PC_vf_fail ∧ RegsPreserved leafClob s t ∧ ∀ m, t.getMem m = s.getMem m
        | some (pos, _, tag) => Ret s t leafClob [] ∧ t.getReg .x5 = 0x1040#64 ∧
            t.getReg .x11 = BitVec.ofNat 64 tag.val ∧ t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧
            t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨u, su, pu, ru, mu⟩ := ck_fail_vf hc s t pt rt mt
    refine ⟨u, _, _, by omega, by omega, st.trans su, ?_⟩
    rw [CodeW.Paired.decode, dif_neg fun h => hno ((allowed_iff a).1 h)]
    exact ⟨pu, ru, mu⟩
  have hA : ((CODE_check_hmsg_vf.take 37).drop 0).take 6 = ckAVf := by decide +kernel
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc37 0 6 hA (by decide) ckSymAVf ckIndAVf rfl s (hpc.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, ckSymAVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide)
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1]; simp only [ckSymAVf.res, RegFile.get, E.eval, BinOp.eval, h12, BitVec.reduceAdd]
    rw [f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := (v1 _).trans h12
  have g6 : t1.getReg .x6 = 0xff2000#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 6 else 37) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x1094#64 else 0x1018#64) + (Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off _ _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off _ _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  have hD : ((CODE_check_hmsg_vf.take 37).drop 6).take 8 = ckDVf := by decide +kernel
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc37 6 8 hD (by decide) ckSymDVf ckIndDVf rfl t1 p1' (by
    simp only [Result.obligs, ckSymDVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x16, .x28, .x29] t1 t4 := r4 _ rfl
  have hG : joint a < 2 ^ 64 := by unfold joint; omega
  have d3 : s.getMem 0x1058#64 = BitVec.ofNat 64 (dgF3 a) := by
    rw [f3, pow_zero, Nat.div_one]; exact hout_dw hout 3 (by decide)
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (joint a) := by
    rw [v4]; simp only [ckSymDVf.res, RegFile.get, E.eval, BinOp.eval, g5, g6, BitVec.reduceAdd, m1, c2, e14, d3,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide),
      shl_nat 16 (by decide) (by unfold HMSG_BASE; omega), shr_nat 48 (by omega), bv_ofNat_add]
    rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m1]; simp only [ckSymDVf.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * if joint a < HMSG_K * HMSG_T then 14 else 37) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (joint a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x107c#64 else 0x1020#64) + (Survive.VF_PC_check_hmsg + BitVec.ofNat 64 (4 * 6) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : joint a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off _ _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off _ _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r1.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m1 m)
  have s04 := s1.trans s4
  by_cases h4 : joint a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e5, e11, e12, e13⟩ := ck_good_pre_vf hc37 s t4 p4' r04 m04 a (joint a) hG hro hout ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ?_⟩
  · simp only [ckSymAVf.res, ckSymDVf.res]; omega
  · simp only [ckSymAVf.res, ckSymDVf.res]; omega
  · have hh := (allowed_iff a).2 ⟨h1, h4⟩
    rw [CodeW.Paired.decode, dif_pos hh]
    change _ ∧ _ ∧ _ = BitVec.ofNat 64 (out (readAll a hh)).2.2.val ∧
      _ = BitVec.ofNat 64 (item a hh).pos.lf3.val ∧
      _ = BitVec.ofNat 64 (item a hh).pos.lf2.val
    rw [carry, saved_position]
    exact ⟨ru, e5, e11, e12, e13⟩
end ShrincsGolfCandidate.S2769.Machine.Mid.Gate
-- 2026-12-18, Kasimir. One selector bit per pair of rank bytes.
-- from PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat shl_nat and_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def code : List (BitVec 32) := [
  0x0a080813#32, 0x0102b303#32, 0x00935313#32, 0x0182b383#32, 0x03035e13#32, 0x06080f13#32,
  0x10000f93#32, 0x001e7e93#32, 0x008e9e93#32, 0x0ff37293#32, 0x005e82b3#32, 0x00583023#32,
  0x41df8eb3#32, 0x0ff3f293#32, 0x005e82b3#32, 0x00583423#32, 0x001e5e13#32, 0x00835313#32,
  0x0083d393#32, 0x01080813#32, 0xfde866e3#32, 0x00008067#32]
private def initCode := code.take 7
private def stepCode := (code.drop 7).take 14
shrincs_block initSym := symRun {} initCode 0x1000#64 7
shrincs_block stepSym := symRun {} stepCode 0x1000#64 14
private theorem initInd : allPcIndep initCode = true := rfl
private theorem stepInd : allPcIndep stepCode = true := rfl
abbrev W := BitVec.ofNat 64
def writes : List Reg := [.x5,.x6,.x7,.x16,.x28,.x29]
theorem single {image : Image} {p : Word} (hc : CodeAt image p code)
    (A Y Z B : Nat) (hA8 : A % 8 = 0) (hA : A < 0x1570)
    (hy : Y < 2^64) (hz : Z < 2^64) (hb : B < 2^64)
    (s : MachineState) (hpc : s.pc = p + W (4*7))
    (h16 : s.getReg .x16 = W A) (h30 : s.getReg .x30 = 0x1570#64)
    (h31 : s.getReg .x31 = 256#64) (h28 : s.getReg .x28 = W B)
    (h6 : s.getReg .x6 = W Y) (h7 : s.getReg .x7 = W Z) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = p + W (4 * if A+16 < 0x1570 then 7 else 21) ∧
      RegsPreserved writes s t ∧ t.getReg .x16 = W (A+16) ∧
      t.getReg .x6 = W (Y/256) ∧ t.getReg .x7 = W (Z/256) ∧ t.getReg .x28 = W (B/2) ∧
      t.getMem (W A) = W (evenRow Y B) ∧ t.getMem (W (A+8)) = W (oddRow Z B) ∧
      ∀ m, m ≠ W A → m ≠ W (A+8) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2^24 := rfl
  have st := symRun_reloc stepSym stepInd (CodeAt.sub hc 7 14 (by decide)) s hpc (by
    simp only [Result.obligs,stepSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h16]
    refine ⟨?_,?_⟩ <;> lane_acc)
  generalize hq : stepSym.res.pc.eval s + (p + W (4*7) - 0x1000#64) = q at *
  have e16 : s.getReg .x16 + 16#64 = W (A + 16) := by rw [h16]; exact bv_ofNat_add _ 16
  have es : (s.getReg .x28 &&& 1#64) <<< 8 = W (B%2*256) := by
    rw [h28,show (1#64 : Word) = W (2^1-1) from rfl, and_nat 1 (by decide) hb,
      shl_nat 8 (by decide) (by omega)]
    rfl
  have ez : s.getReg .x31 - ((s.getReg .x28 &&& 1#64) <<< 8) = W ((1-B%2)*256) := by
    rw [h31,es,show (256#64 : Word) = W 256 from rfl,bv_ofNat_sub (by omega) (by omega)]
    congr 1; omega
  have x : s.getReg .x6 &&& 255#64 = W (Y%256) := by rw [h6]; exact and_nat 8 (by decide) hy
  have y : s.getReg .x7 &&& 255#64 = W (Z%256) := by rw [h7]; exact and_nat 8 (by decide) hz
  have add8 : W A + 8#64 = W (A+8) := bv_ofNat_add _ 8
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, e16, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc, ← hq]
    simp only [stepSym.res,E.eval,BinOp.eval,CmpOp.eval,e16,h30,
      show (0x1570#64 : Word) = W 0x1570 from rfl,
      bv_ult_nat (by omega : A+16 < 2^64) (by decide : 0x1570 < 2^64),decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · exact (congrArg (fun w : Word => w >>> 8) h6).trans (shr_nat 8 hy)
  · exact (congrArg (fun w : Word => w >>> 8) h7).trans (shr_nat 8 hz)
  · exact (congrArg (fun w : Word => w >>> 1) h28).trans (shr_nat 1 hb)
  · have e := read_reg stepSym.res.st s q .x16 0#64 rfl
    rw [BitVec.add_zero,h16] at e
    exact e.trans ((congrArg₂ (· + ·) es x).trans (bv_ofNat_add _ _))
  · have e := read_reg stepSym.res.st s q .x16 8#64 rfl
    rw [h16,add8] at e
    exact e.trans ((congrArg₂ (· + ·) ez y).trans (bv_ofNat_add _ _))
  · intro m h1 h2
    rw [SymState.toState_getMem,memEval_eq_of_ne]
    intro kv hkv
    simp only [stepSym.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
    rcases hkv with rfl|rfl <;> simp only [Addr.eval,E.eval,h16,add8,BitVec.add_zero]
    · exact h2
    · exact h1
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Six pairs and their precise write footprint.
-- Adapted from CodeWDigB.rk_loop in PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def Pairs (s : MachineState) (A Y Z B n : Nat) :=
  ∀ i ≤ n, s.getMem (W (A+16*i)) = W (evenRow (Y/256^i) (B/2^i)) ∧
    s.getMem (W (A+16*i+8)) = W (oddRow (Z/256^i) (B/2^i))
theorem scan {image : Image} {p : Word} (hc : CodeAt image p code) :
    ∀ n A Y Z B, A+16*(n+1) = 0x1570 → A%8 = 0 → Y < 2^64 → Z < 2^64 → B < 2^64 →
    ∀ s : MachineState, s.pc = p + W (4*7) → s.getReg .x16 = W A →
      s.getReg .x30 = 0x1570#64 → s.getReg .x31 = 256#64 →
      s.getReg .x28 = W B → s.getReg .x6 = W Y → s.getReg .x7 = W Z →
    ∃ t, Steps image s (14*(n+1)) (14*(n+1)) t ∧ t.pc = p + W (4*21) ∧
      RegsPreserved writes s t ∧ Pairs t A Y Z B n ∧ MemEqOutside [(A,0x1570)] s t := by
  intro n
  induction n with
  | zero =>
    intro A Y Z B hA h8 hy hz hb s pc a q c b y z
    obtain ⟨t,st,pt,rt,_,_,_,_,x0,x1,mt⟩ :=
      single hc A Y Z B h8 (by omega) hy hz hb s pc a q c b y z
    rw [if_neg (by omega)] at pt
    refine ⟨t,st,pt,rt,fun j hj => ?_,fun m hm => mt m ?_ ?_⟩
    · obtain rfl : j = 0 := by omega
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,Nat.div_one]
      exact ⟨x0,x1⟩
    all_goals
      rintro rfl
      have h := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      simp only at h; omega
  | succ n ih =>
    intro A Y Z B hA h8 hy hz hb s pc a q c b y z
    obtain ⟨t,st,pt,rt,ta,ty,tz,tb,x0,x1,mt⟩ :=
      single hc A Y Z B h8 (by omega) hy hz hb s pc a q c b y z
    rw [if_pos (by omega)] at pt
    obtain ⟨u,su,pu,ru,wu,mu⟩ := ih (A+16) (Y/256) (Z/256) (B/2) (by omega) (by omega)
      (by omega) (by omega) (by omega) t pt ta ((rt _ (by decide)).trans q)
      ((rt _ (by decide)).trans c) tb ty tz
    refine ⟨u,(st.trans su).of_eq (by omega) (by omega),pu,
      rt.trans ru (fun _ h => h) (fun _ h => h),fun i hi => ?_,fun m hm => ?_⟩
    · cases i with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero,pow_zero,Nat.div_one]
        rw [mu,mu]
        · exact ⟨x0,x1⟩
        all_goals
          intro r hr
          rw [List.mem_singleton.1 hr,bv_ofNat_toNat_of_lt (by omega)]
          left; simp only; omega
      | succ i =>
        have e := wu i (by omega)
        simp only [Nat.div_div_eq_div_mul,← pow_succ',
          show A+16+16*i = A+16*(i+1) by omega] at e
        exact e
    · have h := hm _ (List.mem_singleton_self _)
      simp only at h
      rw [mu,mt]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Reach the paired scan through a single jump.
-- CodeWDigB.df_words (PR 1008, 95b69c39d6fd) is the source of the
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def Link (image : Image) (pc : Word) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧
    CodeAt image (pc + signExtend21 off) code
private def setup := code.take 7
shrincs_block setupSym := symRun {} setup 0x1000#64 7
private theorem setupInd : allPcIndep setup = true := rfl
theorem call {image : Image} {pc : Word} (hl : Link image pc)
    (s : MachineState) (hp : s.pc = pc) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, Steps image s 93 93 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      Pairs t 0x1510 (dw a 2/2^9) (dw a 3) (dw a 2/2^9/2^48) 5 ∧
      MemEqOutside [(0x1510,0x1570)] s t := by
  obtain ⟨w,off,site,dec,hc⟩ := hl
  have hf := (CodeAt.fetch_at site 0 w rfl s (by simpa using hp)).trans dec
  let p := pc + signExtend21 off
  have jump : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp,p]
  have first := Steps.step hf jump (Steps.refl _)
  let u := s.setPC p
  have g5 : u.getReg .x5 = 0x1040#64 := h5
  have g16 : u.getReg .x16 = 0x1470#64 := h16
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨v,st,vv,pv,rv,mv⟩ := read_block hc 0 7 rfl (by decide)
    setupSym setupInd rfl u (BitVec.add_zero p).symm (by
      simp only [Result.obligs,setupSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,g5]; decide)
  replace rv : RegsPreserved leafClob u v := rv _ rfl
  have e6 : v.getReg .x6 = W (dw a 2/2^9) := by
    have e : v.getReg .x6 = u.getMem (u.getReg .x5 + 16#64) >>> 9 := vv _
    rw [e,g5,show u.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide),shr_nat 9 l2]
  have e7 : v.getReg .x7 = W (dw a 3) := by
    have e : v.getReg .x7 = u.getMem (u.getReg .x5 + 24#64) := vv _
    rw [e,g5]; exact hout_dw hout 3 (by decide)
  have e28 : v.getReg .x28 = W (dw a 2/2^9/2^48) := by
    have e : v.getReg .x28 = v.getReg .x6 >>> 48 := by rw [vv,vv]; rfl
    rw [e,e6,shr_nat 48 (by omega)]
  have e16 : v.getReg .x16 = 0x1510#64 := by
    have e : v.getReg .x16 = u.getReg .x16 + 160#64 := vv _
    rw [e,g16]; rfl
  have e30 : v.getReg .x30 = 0x1570#64 := by
    rw [vv]; simp only [setupSym.res,RegFile.get,E.eval,BinOp.eval,g16]; decide
  have e31 : v.getReg .x31 = 256#64 := vv _
  obtain ⟨t,run,pt,rt,rows,mt⟩ := scan hc 5 0x1510 (dw a 2/2^9) (dw a 3) (dw a 2/2^9/2^48)
    rfl rfl (by omega) l3 (by omega) v
    (pv.trans (bv_reloc_off _ _ _ _ (by simp [setupSym.res,E.eval]))) e16 e30 e31 e28 e6 e7
  have regs : RegsPreserved leafClob u t := rv.trans rt (fun _ h => h) (by decide)
  refine ⟨_,((first.trans st).trans run).trans (Steps.of_ret hc 21 rfl t pt),?_,
    fun r hr => MachineState.getReg_setPC.trans (regs r hr),rows,fun m hm => (mt m hm).trans (mv m)⟩
  change t.getReg .x1 &&& ~~~1#64 = _
  rw [regs _ (by decide)] <;> rfl
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Select the clipped HT0 catalogue and arrange
-- Uses wotsMetaAddress from PR 1008, 95b69c39d6fd, and the register
-- convention of PiHiker's UOne adapted from matejbester PR 974.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Sg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.WDp.Dual
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev sgCore : List (BitVec 32) := Survive.unrankCoreSg
def entrySg : List (BitVec 32) := WDp.Dual.entry27With 0x2d0000ef#32
structure SgAt (image : Image) : Prop where
  divmod_128_64 : CodeAt image 0x1994#64 CODE_divmod_128_64
  unrank_wots : CodeAt image 0x1dc0#64 Survive.unrankCoreSg
  unrank_half : CodeAt image 0x1d18#64 Survive.halfCode
  core_head : CodeAt image 0x19dc#64 Survive.sgCoreHead
  core_tail : CodeAt image 0x1a18#64 Survive.sgCoreTail
open ShrincsGolfCandidate.S2769.Machine.WDp (br_pc sub_imm valid8 ofNat_ult ofNat_ne ofNat_add)
private def uwP : List (BitVec 32) := sgCore.take 6
private abbrev uwQ : List (BitVec 32) := (Survive.sgCoreHead.drop 4).take 11
private def uwA : List (BitVec 32) := (sgCore.drop 17).take 7
private def uwD : List (BitVec 32) := (sgCore.drop 24).take 5
private def uwF : List (BitVec 32) := (sgCore.drop 31).take 3
private def uwG : List (BitVec 32) := (sgCore.drop 35).take 5
private def uwH : List (BitVec 32) := (sgCore.drop 41).take 4
private def uwR : List (BitVec 32) := (sgCore.drop 46).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block sgDJ6 := symRun {} [0xc05ff06f#32] 0x1dd8#64 4
shrincs_block sgDH0 := symRun {} (Survive.sgCoreHead.take 2) 0x19dc#64 6
shrincs_block sgDHD := symRun {} uwQ 0x19ec#64 20
shrincs_block sgDJ45 := symRun {} [0xba5ff06f#32] 0x1e74#64 4
shrincs_block sgDT0 := symRun {} (Survive.sgCoreTail.take 2) 0x1a18#64 6
shrincs_block sgDTD := symRun {} ((Survive.sgCoreTail.drop 2).take 5) 0x1a20#64 12
shrincs_block sgDTRet := symRun {} [0x4400006f#32] 0x1a38#64 4
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b sgCore) (s : MachineState)
include hc
theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
    t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
    t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧ t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧
    t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧ t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_reloc uwPs uwPi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]
theorem uwQ_run (hb : b = 0x1dc0#64) (hhead : CodeAt image 0x19dc#64 Survive.sgCoreHead)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (u : Bool)
    (h10 : s.getReg .x10 = packed u) : ∃ t, Steps image s 14 14 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (HT0.len u) ∧
    t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
    t.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (addr (side u) (HT0.len u) 0) ∧
    RegsPreserved [.x5, .x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  subst hb
  have hj6c : CodeAt image 0x1dd8#64 [0xc05ff06f#32] := by
    have hs := CodeAt.sub hc 6 1 (by decide)
    have heq : (sgCore.drop 6).take 1 = [0xc05ff06f#32] := by decide
    rwa [heq, show (0x1dc0#64 : Word) + BitVec.ofNat 64 (4 * 6) = 0x1dd8#64 from by decide] at hs
  have st0 := symRun_sound sgDJ6 hj6c s (hpc.trans (by decide)) (by simp [Result.obligs, sgDJ6.res, Oblig.all])
  let u0 := sgDJ6.res.toState s
  have r0 : RegsPreserved [] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have st1 := symRun_sound sgDH0 (by simpa using CodeAt.sub hhead 0 2 (by decide)) u0 rfl
    (by simp [Result.obligs, sgDH0.res, Oblig.all])
  let u1 := sgDH0.res.toState u0
  have r1 : RegsPreserved [.x5] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have p1 : u1.pc = 0x19ec#64 := by
    have u0_10 : u0.getReg .x10 = packed u := (r0 .x10 (by decide)).trans h10
    simp only [u1, Result.toState_pc, sgDH0.res, E.eval, CmpOp.eval, BinOp.eval, u0_10]
    cases u <;> decide
  have hcD : CodeAt image 0x19ec#64 uwQ := by
    simpa only [show (0x19dc#64 : Word) + BitVec.ofNat 64 (4 * 4) = 0x19ec#64 from by decide] using
      CodeAt.sub hhead 4 11 (by decide)
  have st2 := symRun_sound sgDHD hcD u1 p1 (by simp [Result.obligs, sgDHD.res, Oblig.all])
  let u2 := sgDHD.res.toState u1
  have r2 : RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have u1_10 : u1.getReg .x10 = packed u := (r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10)
  have r02 : RegsPreserved [.x5, .x8, .x9, .x16, .x17, .x18, .x30, .x31] s u2 :=
    (r0.trans r1 (c := [.x5, .x8, .x9, .x16, .x17, .x18, .x30, .x31]) (by decide) (by decide)).trans r2 (by decide) (by decide)
  refine ⟨u2, (st0.trans st1).trans st2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r02,
    fun a => (m2 a).trans ((m1 a).trans (m0 a))⟩ <;>
    simp only [u2, Result.toState_getReg, sgDHD.res, RegFile.get, E.eval, BinOp.eval, u1_10] <;>
    clear st0 st1 st2 u1_10 h10 <;> cases u <;> decide
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64) ∧
      t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hP_hi : x * y / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 17 7 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) +
          (if (s.getReg .x11).ult (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) then 1#64 else 0#64))) = true
      then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
    br_pc (x := 4152#64) (y := 4124#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g29 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x29 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) +
      (if (s.getReg .x11).ult (s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9)) then 1#64 else 0#64) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28, .x29] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hst : uwAs.res.steps = 7 ∧ uwAs.res.cycles = 13 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e7, e28, h11] at g29
  rw [h9] at g15
  rw [h8, h9, e7, e28, h11, h12] at p
  have hult : ((BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64))) = decide (r < x * y) := by
    set P := x * y
    have hlow : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) = decide (r % 2 ^ 64 < P % 2 ^ 64) := by
      simp [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlow]
    by_cases hlt : r % 2 ^ 64 < P % 2 ^ 64
    · rw [if_pos (decide_eq_true hlt), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        bv_ofNat_add, ofNat_ult (by omega) hP_hi]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
    · rw [if_neg (by rw [decide_eq_false hlt]; decide), BitVec.add_zero, ofNat_ult (by omega) (by omega)]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
  rw [hult] at p
  simp only [decide_eq_true_eq] at p
  exact ⟨t, 7, 13, le_rfl, le_rfl, h, p, g7, g29, g15, rp, mp⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (P / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) then 1#64 else 0#64)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 24 5 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h12, h29]
    rw [sub_add_eq_sub_sub]
    exact hs.2

theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 31)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 31 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 35 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 45) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
    t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
    RegsPreserved [.x10, .x11, .x14, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 41 4 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 46)) {S : Nat} (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (CodeAt.sub hc 46 6 (by decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := Steps.of_ret hc 52 rfl (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end
theorem core_run {image : Image} {b : Word} (hc : CodeAt image b sgCore) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a29, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h9]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a29
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
-- Adapted 2026-12-18 by Kasimir from WotsDpUnrank in PR 1008, 95b69c39d6fd.
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]
def midClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]
def result (u : Bool) (rk : Nat) :=
  let v := Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk
  v.1 ++ v.2
theorem sg_unrank_run {image : Image} (hW : SgAt image) (s : MachineState)
    (hpc : s.pc = 0x1dc0#64) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (hlo : (s.getReg .x2).toNat ≤ base)
    (hdp : Table s .left) (hdr : Table s (side u)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10808 ∧ cyc ≤ 723 + 34 * (11 + HT0.len u) + 25 * HT0.target u ∧
      Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (result u rk) (11 + HT0.len u) ∧
      t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * (11 + HT0.len u)) ∧ t.getReg .x31 = 53#64 := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by
    intro j
    refine (count_le ..).trans_lt ?_
    cases u <;> decide
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {a : Side} (h : Table s a) : Table t0 a := by
    intro k hk x hx
    obtain ⟨_,hsi,_,hV,_⟩ := limits a k hk
    have low : base ≤ start a k := by unfold start; omega
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold addr; omega)]
      simp only; unfold addr; omega)]
    exact h k hk x hx
  have d0 := keep hdp
  have dr := keep hdr
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 rfl hW.core_head p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := core_run hc u (HT0.target u + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0xb4dff0ef#32) (by decide) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0xeb9ff0ef#32) (by decide) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide .left (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run hh .left 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (by decide)) (by decide) (by decide)
    (by decide) (by change x.1 ≤ 448; omega) (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
    b16' b30' b31'
  rw [n1, bv_ret_align hc] at p8
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, r9, m9⟩ := uwH_run hc t8 p8
  have hj45c : CodeAt image 0x1e74#64 [0xba5ff06f#32] := by
    have hs := CodeAt.sub hc 45 1 (by decide)
    have heq : (sgCore.drop 45).take 1 = [0xba5ff06f#32] := by decide
    rwa [heq, show (0x1dc0#64 : Word) + BitVec.ofNat 64 (4 * 45) = 0x1e74#64 from by decide] at hs
  have st10a := symRun_sound sgDJ45 hj45c t9 (p9.trans (by decide)) (by simp [Result.obligs, sgDJ45.res, Oblig.all])
  let t10a := sgDJ45.res.toState t9
  have r10a : RegsPreserved [] t9 t10a := SymState.regsPreserved rfl t9 _
  have m10a : ∀ a, t10a.getMem a = t9.getMem a := SymState.memEq_of_nil rfl t9 _
  have st10b := symRun_sound sgDT0 (by simpa using CodeAt.sub hW.core_tail 0 2 (by decide)) t10a rfl
    (by simp [Result.obligs, sgDT0.res, Oblig.all])
  let t10b := sgDT0.res.toState t10a
  have r10b : RegsPreserved [.x5] t10a t10b := SymState.regsPreserved rfl t10a _
  have m10b : ∀ a, t10b.getMem a = t10a.getMem a := SymState.memEq_of_nil rfl t10a _
  have t10a_31 : t10a.getReg .x31 = 52#64 :=
    (r10a _ (by decide)).trans ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans b31'))
  have p10b : t10b.pc = 0x1a20#64 := by
    simp only [t10b, Result.toState_pc, sgDT0.res, E.eval, CmpOp.eval, BinOp.eval, t10a_31]; decide
  have hcTD : CodeAt image 0x1a20#64 ((Survive.sgCoreTail.drop 2).take 5) := by
    simpa only [show (0x1a18#64 : Word) + BitVec.ofNat 64 (4 * 2) = 0x1a20#64 from by decide] using
      CodeAt.sub hW.core_tail 2 5 (by decide)
  have st10c := symRun_sound sgDTD hcTD t10b p10b (by simp [Result.obligs, sgDTD.res, Oblig.all])
  let t10c := sgDTD.res.toState t10b
  have r10c : RegsPreserved [.x30, .x31] t10b t10c := SymState.regsPreserved rfl t10b _
  have m10c : ∀ a, t10c.getMem a = t10b.getMem a := SymState.memEq_of_nil rfl t10b _
  have t10b_18 : t10b.getReg .x18 = BitVec.ofNat 64 (HT0.len u) :=
    (r10b _ (by decide)).trans ((r10a _ (by decide)).trans ((r9 _ (by decide)).trans k18))
  have u30 : t10c.getReg .x30 = BitVec.ofNat 64 (slide (side u) (HT0.len u - 1)) := by
    simp only [t10c, Result.toState_getReg, sgDTD.res, RegFile.get, E.eval, BinOp.eval, t10b_18]
    clear st10c t10b_18 k18; cases u <;> decide
  have u31 : t10c.getReg .x31 = BitVec.ofNat 64 (mult (side u)) := by
    simp only [t10c, Result.toState_getReg, sgDTD.res, RegFile.get, E.eval, BinOp.eval]
    cases u <;> decide
  obtain ⟨t10, st10d, p10, v1, r10d, m10d⟩ := call_run hW.core_tail 7 (w := 0x2e4000ef#32) (by decide) rfl t10c rfl
  have st10a' : Steps image t9 1 1 t10a := st10a
  have st10b' : Steps image t10a 2 2 t10b := st10b
  have st10c' : Steps image t10b 5 8 t10c := st10c
  have s10 : Steps image t9 9 12 t10 := ((st10a'.trans st10b').trans st10c').trans st10d
  have r10 : RegsPreserved [.x1, .x5, .x30, .x31] t9 t10 :=
    ((r10a.trans r10b (c := [.x1, .x5, .x30, .x31]) (by decide) (by decide)).trans r10c (c := [.x1, .x5, .x30, .x31]) (by decide) (by decide)).trans r10d (by decide) (by decide)
  have m10 : ∀ a, t10.getMem a = t9.getMem a := fun a => (m10d a).trans ((m10c a).trans ((m10b a).trans (m10a a)))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have o30' := (r10d .x30 (by decide)).trans u30
  have o31' := (r10d .x31 (by decide)).trans u31
  have noSlide (x : Nat) : cursor (side u) (HT0.len u) x = addr (side u) (HT0.len u) x := by
    have e : slide (side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (cursor (side u) (HT0.len u) 0) := by
    rw [noSlide]
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, o13', -, r11, m11, dg11⟩ := half_run hh (side u) (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (by decide)) (by omega) (by omega) hl.ge (by omega)
    (fun k hk y hy => by
      obtain ⟨hpl,hsi,_,hV,_⟩ := limits (side u) k hk
      rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold addr; omega)]; unfold addr; omega)]
      exact dr k hk y hy) (by rw [hp,hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19))
    (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' o30' o31'
  rw [hp] at dg11
  have p11' : t11.pc = 0x1a38#64 := p11.trans (by rw [v1]; decide)
  have hretc : CodeAt image 0x1a38#64 [0x4400006f#32] := by
    have hs := CodeAt.sub hW.core_tail 8 1 (by decide)
    have heq : (Survive.sgCoreTail.drop 8).take 1 = [0x4400006f#32] := by decide
    rwa [heq, show (0x1a18#64 : Word) + BitVec.ofNat 64 (4 * 8) = 0x1a38#64 from by decide] at hs
  have st11r : Steps image t11 1 1 (sgDTRet.res.toState t11) :=
    symRun_sound sgDTRet hretc t11 p11' (by simp [Result.obligs, sgDTRet.res, Oblig.all])
  let t11r := sgDTRet.res.toState t11
  have r11r : RegsPreserved [] t11 t11r := SymState.regsPreserved rfl t11 _
  have m11r : ∀ a, t11r.getMem a = t11.getMem a := SymState.memEq_of_nil rfl t11 _
  have p11r : t11r.pc = 0x1dc0#64 + BitVec.ofNat 64 (4 * 46) := by
    change (0x1e78#64 : Word) = _; decide
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11r.getMem a = t0.getMem a := fun a ha => by
    rw [m11r, m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11r :=
    (((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (c := midClob) (fun _ h => h) (by decide)).trans r11r (c := midClob) (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11r p11r (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, ((((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans st11r).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, m11r, result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show plain Side.left = 0 from rfl] at dg8
    dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        show 0x1260 + 8 * (11 + j) = 0x1260 + 8 * 11 + 8 * j by omega]
      exact dg11 j (by omega)
  · rw [r12 .x13 (by decide), r11r .x13 (by decide), o13']
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [r12 .x31 (by decide), r11r .x31 (by decide), r11 .x31 (by decide), o31']
    cases u <;> rfl
theorem sg_invoke {image : Image} (hc : CodeAt image 0x1abc#64 entrySg)
    (s : MachineState) (hpc : s.pc = 0x1abc#64 + BitVec.ofNat 64 (4 * 13)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x1dc0#64 ∧
      t.getReg .x1 = 0x1abc#64 + BitVec.ofNat 64 (4 * 14) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,h,p,a,r,m⟩ := call_run hc 13 (w := 0x2d0000ef#32) (by decide) rfl s hpc
  exact ⟨t,h,p.trans (by decide),a,r,m⟩
theorem sg_decoded {image : Image}
    (hW : SgAt image) (hc : CodeAt image 0x1abc#64 entrySg)
    (s : MachineState) (hpc : s.pc = 0x1abc#64)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : Survive.DataAt metadata metaBase s) (hdata : Survive.DataAt block base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10868 ∧ cyc ≤ 13656 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨s0,S,hS,e0,p0,a2,r0,m0,saved⟩ := push27_run hc s hpc hsp
  obtain ⟨halign,hs,hm⟩ := hsp
  have keep (d : List Byte) (z : Nat) (hz : metaBase ≤ z) (hd : z + d.length ≤ 2^24)
      (loaded : Survive.DataAt d z s) : Survive.DataAt d z s0 := by
    intro j hj
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq,bv_ofNat_toNat_of_lt (by omega)]
      simp only; omega)]
    exact loaded _ hj
  have hparams := meta_ok (keep _ _ le_rfl (by rw [metadata_len]; decide) hmeta)
  have blk := keep _ _ (by decide : metaBase ≤ base) (by rw [block_len]; decide) hdata
  obtain ⟨s1,k1,hk1,e1,p1,t10,t11,t12,r1,m1⟩ := select27_run hc s0 p0 i hi hparams
    ((r0 _ (by decide)).trans h11) ((r0 _ (by decide)).trans h12)
  obtain ⟨s2,e2,p2,u1,r2,m2⟩ := sg_invoke hc s1 p1
  have u2 : s2.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r2 .x2 (by decide), r1 .x2 (by decide), a2]
  have sp2 : (s2.getReg .x2).toNat = S := by
    rw [u2,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
  have ds : Survive.DataAt block base s2 := by
    intro j hj
    rw [m2,m1]
    exact blk j hj
  obtain ⟨s3,k3,c3,hk3,hc3,e3,⟨p3,r3,m3⟩,hd3,s3_13,s3_31⟩ := sg_unrank_run hW s2 p2 (tailRank i)
    (localRank i) (local_valid i hi) (by exact le_trans (show (s2.getReg .x2).toNat ≤ metaBase by omega) (by decide))
    (table_of_bytes ds _) (table_of_bytes ds _)
    (by unfold StackOK; rw [sp2]; omega)
    ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1, bv_ret_align hc] at p3
  obtain ⟨s4,k4,hk4,e4,p4,h4⟩ := finish27_run hc (tailRank i) s3 p3 s3_13 s3_31
  have hd4 := restored27 i hi h4 hd3
  obtain ⟨r4,m4,-⟩ := h4
  have h2 : s4.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r4 .x2 (by decide), r3 .x2 (by decide), u2]
  obtain ⟨s5,e5,p5,v2,r5,m5⟩ := pop27_run hc s4 p4 S h2 (by omega) (by omega)
  have hg := (dims (tailRank i)).2.2.2.2
  have frame (a : Word) (ha : a.toNat < 0x1260 ∨ 0x1308 ≤ a.toNat)
      (hb : a.toNat < S-48 ∨ S ≤ a.toNat) :
      s4.getMem a = s0.getMem a := by
    rw [m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha),
        m3 _ (fun q hq => by
          rcases List.mem_cons.1 hq with rfl|hq
          · simp only; omega
          · rw [List.mem_singleton.1 hq]; simp only [stk,sp2]; exact hb),m2,m1]
  refine ⟨s5,_,_,?_,?_,((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
      ⟨?_,fun a ha => ?_,fun a ha => ?_⟩,fun j hj => ?_⟩
  · omega
  · omega
  · rw [p5,frame _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega),saved]
  · by_cases h : a = .x2
    · rw [h,v2,← hS]
      exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have na : a ∉ [.x5,.x7,.x13,.x31] := fun e => ha (by simp [callerClob] at e ⊢; tauto)
    have nb : a ∉ preClob := fun e => ha (by simp [callerClob,preClob] at e ⊢; tauto)
    rw [r5 a (by simp [h,n]),r4 a na,r3 a ha,r2 a (by simp [n]), r1 a nb,r0 a (by simp [h])]
  · have out := ha _ List.mem_cons_self
    have st := ha (stk s 64) (by simp)
    simp only [stk,hS] at st
    rw [m5,frame _ out (by omega),m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq]; simp only; omega)]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Sg
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Clip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit)
open WDp (ofNat_add ofNat_ult)
open WDp.Dual (low high entryPC)
open Survive (wotsMetaAddress)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev pc : Word := 0x25b0#64
abbrev resume : Word := 0x18f8#64
abbrev refuse : Word := 0x195c#64
def code : List (BitVec 32) := [
  0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0x805ff06f#32,
  0x00ff22b7#32, 0x5882b303#32, 0x5902b383#32, 0x0065be33#32,
  0x01c383b3#32, 0x00766463#32, 0x06408093#32, 0xce0ff06f#32]
def constants := Survive.wordsLE [goodLimit, goodLimit / 2^64]
def Loaded (s : MachineState) := s.getMem 0xff2588#64 = low goodLimit ∧
  s.getMem 0xff2590#64 = high goodLimit
theorem const_len : constants.length = 16 := by rw [constants, Survive.wordsLE_length]; rfl
theorem loaded {s : MachineState} (h : Survive.DataAt constants 0xff2588 s) : Loaded s :=
  ⟨h 0 (by rw [const_len]; decide), h 1 (by rw [const_len]; decide)⟩
theorem rank_test (i : Nat) (hi : i < N_HTX 0) :
    (high i).ult (high goodLimit +
      (if (low i).ult (low goodLimit) = true then (1:Word) else 0)) = decide (i < goodLimit) := by
  have sm := hi.trans (show N_HTX 0 < 2 ^ 127 by decide)
  have cut : goodLimit < 2 ^ 127 := by decide
  unfold high low
  have e : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 goodLimit) =
      decide (i%2^64 < goodLimit%2^64) := rfl
  rw [e]
  simp only [decide_eq_true_eq]
  split_ifs with hlt
  · change (BitVec.ofNat 64 (i/2^64)).ult
      (BitVec.ofNat 64 (goodLimit/2^64) + BitVec.ofNat 64 1) = _
    rw [ofNat_add, ofNat_ult (by omega) (by omega)]
    by_cases h : i < goodLimit
    · rw [decide_eq_true h,decide_eq_true (by omega)]
    · rw [decide_eq_false h,decide_eq_false (by omega)]
  · rw [add_zero, ofNat_ult (by omega) (by omega)]
    by_cases h : i < goodLimit
    · rw [decide_eq_true h,decide_eq_true (by omega)]
    · rw [decide_eq_false h,decide_eq_false (by omega)]
abbrev atP (n : Nat) := pc + BitVec.ofNat 64 (4*n)
abbrev frag (a b : Nat) := (code.drop a).take b
shrincs_block first3 := symRun {} (frag 0 3) (atP 0) 12
shrincs_block normal := symRun {} (frag 3 1) (atP 3) 12
shrincs_block cmp6 := symRun {} (frag 4 6) (atP 4) 12
shrincs_block extra2 := symRun {} (frag 10 2) (atP 10) 12
shrincs_block end1 := symRun {} (frag 11 1) (atP 11) 12
def clob : List Reg := [.x1,.x5,.x6,.x7,.x28]
section
variable {image : Image} (hc : CodeAt image pc code)
include hc
theorem layer (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = (if l.val = 0 then atP 4 else atP 3) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound first3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs,first3.res,Oblig.all])
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc,first3.res,E.eval,CmpOp.eval,hx]
  fin_cases l <;> decide
theorem higher (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hl : l.val ≠ 0) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = 0x1994#64 + WOTS_unrank_wots ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,h,p,r,m⟩ := layer hc s hp l hx
  rw [if_neg hl] at p
  have f := symRun_sound normal (CodeAt.sub hc 3 1 (by decide)) u p
    (by simp only [Result.obligs,normal.res,Oblig.all])
  have rr : RegsPreserved [.x5] u (normal.res.toState u) := SymState.regsPreserved rfl u _
  exact ⟨_,h.trans f,rfl,fun x a => (rr x a).trans (r x a),
    fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
theorem check (s : MachineState) (hp : s.pc = atP 4)
    (i : Nat) (hi : i < N_HTX 0) (hm : Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = (if i < goodLimit then atP 11 else atP 10) ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound cmp6 (CodeAt.sub hc 4 6 (by decide)) s hp
    (by simp only [Result.obligs,cmp6.res,Oblig.all])
  refine ⟨_,h,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  change (if (s.getReg .x12).ult (s.getMem 0xff2590#64 +
      (if (s.getReg .x11).ult (s.getMem 0xff2588#64) = true then (1:Word) else 0))
        = true then atP 11 else atP 10) = _
  simp only [h12,h11,hm.1,hm.2,rank_test i hi,decide_eq_true_eq]
theorem clipped (s : MachineState) (hp : s.pc = pc) (h1 : s.getReg .x1 = resume)
    (hx : s.getReg .x10 = wotsMetaAddress 0)
    (i : Nat) (hi : i < N_HTX 0) (hm : Loaded s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = 0x1abc#64 ∧
      t.getReg .x1 = (if i < goodLimit then resume else refuse) ∧
      RegsPreserved clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨a,sa,pa,ra,ma⟩ := layer hc s hp 0 hx
  change a.pc = atP 4 at pa
  obtain ⟨b,sb,pb,rb,mb⟩ := check hc a pa i hi
    ⟨(ma _).trans hm.1,(ma _).trans hm.2⟩
    ((ra _ (by decide)).trans h11) ((ra _ (by decide)).trans h12)
  have b1 := (rb .x1 (by decide)).trans ((ra _ (by decide)).trans h1)
  have r : RegsPreserved clob s b := ra.trans rb (by decide) (by decide)
  by_cases e : i < goodLimit
  · rw [if_pos e] at pb
    have sc := symRun_sound end1 (CodeAt.sub hc 11 1 (by decide)) b pb
      (by simp only [Result.obligs,end1.res,Oblig.all])
    have rc : RegsPreserved clob b (end1.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_,10,by decide,(sa.trans sb).trans sc,rfl,?_,fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_pos e]
    exact b1
  · rw [if_neg e] at pb
    have sc := symRun_sound extra2 (CodeAt.sub hc 10 2 (by decide)) b pb
      (by simp only [Result.obligs,extra2.res,Oblig.all])
    have rc : RegsPreserved clob b (extra2.res.toState b) := SymState.regsPreserved rfl b _
    refine ⟨_,11,by decide,(sa.trans sb).trans sc,rfl,?_,fun x h => (rc x h).trans (r x h),
      fun z => ((SymState.memEq_of_nil rfl b _ z).trans (mb z)).trans (ma z)⟩
    rw [if_neg e]
    change b.getReg .x1 + 100#64 = _
    rw [b1]; rfl
end
end ShrincsGolfCandidate.S2769.Machine.Mid.Clip
-- 2026-12-18, Kasimir. Dispatch all four verifier decoders.
-- Keep PiHiker's WotsDp convention from PR 1008, 95b69c39d6fd.

namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Vf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.WDp.Dual
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev vfCore : List (BitVec 32) := Survive.unrankCoreVf
def entryVfHead18 : List (BitVec 32) := [0x00008d93#32, 0x00fea2b7#32, 0x4c028293#32, 0x0002b303#32, 0x0082b383#32, 0x0065be33#32, 0x01c383b3#32, 0x0102b503#32, 0x00766863#32, 0x406585b3#32, 0x40760633#32, 0x0182b503#32, 0xf70fe0ef#32, 0x0086f393#32, 0x407686b3#32, 0xf6038ee3#32, 0xfc068293#32, 0xf61ff06f#32]
def entryVfTail7 : List (BitVec 32) := [0x0002bf83#32, 0x0082b383#32, 0x0072b023#32, 0x00828293#32, 0xfed29ae3#32, 0x01f6b023#32, 0x000d8067#32]
structure VfAt (image : Image) : Prop where
  divmod_128_64 : CodeAt image 0x10ac#64 CODE_divmod_128_64
  unrank_wots : CodeAt image 0x14a4#64 Survive.unrankCoreVf
  unrank_half : CodeAt image 0x13dc#64 Survive.halfCodeVf
  core_head : CodeAt image 0x1478#64 Survive.vfCoreHead
  core_tail : CodeAt image 0x2ce0#64 Survive.vfCoreTail
open ShrincsGolfCandidate.S2769.Machine.WDp (br_pc sub_imm valid8 ofNat_ult ofNat_ne ofNat_add)
private def uhA : List (BitVec 32) := (Survive.halfCodeVf.drop 0).take 17
private def uhZ : List (BitVec 32) := (Survive.halfCodeVf.drop 17).take 1
private def uhSkip : List (BitVec 32) := (Survive.halfCodeVf.drop 18).take 2
private def uhM : List (BitVec 32) := (Survive.halfCodeVf.drop 20).take 2
private def uhV : List (BitVec 32) := (Survive.halfCodeVf.drop 22).take 2
private def uhC : List (BitVec 32) := (Survive.halfCodeVf.drop 24).take 3
private def uhB : List (BitVec 32) := (Survive.halfCodeVf.drop 27).take 2
private def uhD : List (BitVec 32) := (Survive.halfCodeVf.drop 29).take 9
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhZs := symRun {} uhZ 0x1000#64 30
shrincs_block uhSkips := symRun {} uhSkip 0x1000#64 30
shrincs_block uhMs := symRun {} uhM 0x1000#64 30
shrincs_block uhVs := symRun {} uhV 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhZi : allPcIndep uhZ = true := rfl
private theorem uhSkipi : allPcIndep uhSkip = true := rfl
private theorem uhMi : allPcIndep uhM = true := rfl
private theorem uhVi : allPcIndep uhV = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl
private def rowD (a w c : Word) : Word :=
  (a + 18446744073709551615#64) * w - (if (0#64).ult c then 1 else 0)
private def rowBytes (d : Word) : Word :=
  (((d >>> 1) + 1#64) <<< 3) + ((0#64 - (d >>> 9)) &&& 1424#64)
section
variable {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf) (s : MachineState)
include hc
private theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Steps image s 17 20 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x28 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x16 = (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    t.getReg .x12 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) ∧
    t.getReg .x15 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) + (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x15, .x16, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (CodeAt.sub hc 0 17 (by decide)) s hpc
    (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]),
    rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhZ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if (!((s.getReg .x12).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 20) else b + BitVec.ofNat 64 (4 * 18)) ∧
    RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhZs uhZi (CodeAt.sub hc 17 1 (by decide)) s hpc
    (by simp [Result.obligs, uhZs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4108#64) (y := 4100#64) rfl (by decide) (by decide),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhSkip_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhSkips uhSkipi (CodeAt.sub hc 18 2 (by decide)) s hpc
    (by simp [Result.obligs, uhSkips.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhSkips.res, E.eval]),
    sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhM_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 20)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (!((s.getReg .x15 - s.getReg .x11).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 27) else b + BitVec.ofNat 64 (4 * 22)) ∧
    t.getReg .x5 = s.getReg .x15 - s.getReg .x11 ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhMs uhMi (CodeAt.sub hc 20 2 (by decide)) s hpc
    (by simp [Result.obligs, uhMs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4124#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhV_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 22)) (hv : accessValid (s.getReg .x5) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x5)) = true then
      b + BitVec.ofNat 64 (4 * 29) else b + BitVec.ofNat 64 (4 * 24)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x5) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhVs uhVi (CodeAt.sub hc 22 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhVs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  exact ⟨_, h, br_pc (x := 4124#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 24 3 (by decide)) s hpc
    (by simp [Result.obligs, uhCs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]),
    rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 27)) (hv : accessValid (s.getReg .x11) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then
      b + BitVec.ofNat 64 (4 * 29) else b + BitVec.ofNat 64 (4 * 24)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 27 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have hp := br_pc (b := b) (off := BitVec.ofNat 64 (4 * 27)) (x := 4084#64) (y := 4104#64)
    (dx := BitVec.ofNat 64 (4 * 24)) (dy := BitVec.ofNat 64 (4 * 29))
    (C := !(s.getReg .x10).ult (s.getMem (s.getReg .x11))) rfl (by decide) (by decide)
  refine hp.trans ?_
  cases (s.getReg .x10).ult (s.getMem (s.getReg .x11)) <;> rfl
private theorem uhE_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  uhC_run hc s hpc
private theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 29)) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 9 9 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 0) else b + BitVec.ofNat 64 (4 * 38)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x30 ∧ t.getReg .x16 = s.getReg .x16 - s.getReg .x30 ∧ t.getReg .x30 = 0#64 ∧
    RegsPreserved [.x6, .x11, .x13, .x14, .x16, .x30] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 29 9 (by decide)) s hpc
    (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 3980#64) (y := 4132#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rfl
end
open Survive (dpDegree dpSpan dpStart)
private theorem row_arith (lane : Side) : ∀ k < len lane,
    let d := rowD (BitVec.ofNat 64 (k+1)) (BitVec.ofNat 64 (mult lane))
      (BitVec.ofNat 64 (slide lane k))
    rowBytes d = BitVec.ofNat 64 (8 * span lane k) ∧
    (d <<< 3) = BitVec.ofNat 64 (8 * dpDegree 54 (plain lane) k) ∧
    cursor lane (k+1) 0 = addr lane k 0 + 8 * span lane k := by
  cases lane <;> decide +kernel
private theorem addr_prev {lane : Side} {k : Nat} (hk : k < len lane) (x : Nat) :
    BitVec.ofNat 64 (cursor lane (k+1) x) - BitVec.ofNat 64 (8 * span lane k) =
      BitVec.ofNat 64 (addr lane k x) := by
  have h := (row_arith lane k hk).2.2
  have := (limits lane (k+1) hk).1
  have := slide_le lane (k+1)
  rw [show cursor lane (k+1) x = addr lane k x + 8 * span lane k by
      unfold cursor addr at h ⊢; omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
private theorem degree_le (lane : Side) {k : Nat} (hk : k ≤ 10) :
    dpDegree 54 (plain lane) k ≤ 530 := by unfold dpDegree; omega
private theorem ent_add (lane : Side) (k x : Nat) :
    addr lane k 0 + 8*x = addr lane k x := by unfold addr; omega
private theorem col_prev {lane : Side} {k sm d : Nat} (h : d+1 ≤ sm)
    (hb : addr lane k (sm-d) < 2^64) :
    BitVec.ofNat 64 (addr lane k (sm-d)) - 8#64 =
      BitVec.ofNat 64 (addr lane k (sm-(d+1))) := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by unfold addr; omega) hb]
  congr 1
  unfold addr; omega
private theorem read_column {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf)
    {lane : Side} {k x : Nat} (hk : k ≤ 10)
    (hkn : k < len lane) (hx : x ≤ total lane) (hd : x ≤ dpDegree 54 (plain lane) k)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*20))
    (tblAt : Table s lane)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (addr lane k x))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0)) :
    ∃ t, Steps image s 4 4 t ∧
      (if (s.getReg .x10).ult (BitVec.ofNat 64 (count 54 (plain lane) k x)) = true then
        t.pc = b + BitVec.ofNat 64 (4*29)
       else t.pc = b + BitVec.ofNat 64 (4*24) ∨ t.pc = b + BitVec.ofNat 64 (4*24)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (count 54 (plain lane) k x) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let D := dpDegree 54 (plain lane) k
  let a := addr lane k
  obtain ⟨hl, hb, ha, hV, _⟩ := limits lane k hkn.le
  have hD : D ≤ 530 := degree_le lane hk
  change x ≤ D at hd
  change s.getReg .x11 = BitVec.ofNat 64 (a x) at h11
  change s.getReg .x15 = BitVec.ofNat 64 (a D + a 0) at h15
  have valid (j : Nat) (hj : j ≤ total lane) : accessValid (BitVec.ofNat 64 (a j)) 8 = true := by
    unfold a addr
    exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have flip : s.getReg .x15 - s.getReg .x11 = BitVec.ofNat 64 (a (D-x)) := by
    rw [h15,h11,bv_ofNat_sub (by unfold a addr; omega) (by unfold a addr; omega)]
    congr 1
    unfold a addr; omega
  obtain ⟨u, su, pu, u5, ru, mu⟩ := uhM_run hc s hpc
  rw [flip] at u5
  rw [flip,h11,ofNat_ult (by unfold a addr; omega) (by unfold a addr; omega)] at pu
  by_cases lo : 2*x ≤ D
  · have e : ¬a (D-x) < a x := by unfold a addr; omega
    rw [decide_eq_false e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhB_run hc u (by simpa using pu)
      (by rw [ru .x11 (by decide), h11]; exact valid _ hx)
    have load : u.getMem (u.getReg .x11) = BitVec.ofNat 64 (count 54 (plain lane) k x) := by
      rw [mu, ru .x11 (by decide), h11]
      exact tblAt k hkn.le x hx (.inr lo)
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split_ifs at pt ⊢
    · exact pt
    · exact Or.inr pt
  · have e : a (D-x) < a x := by unfold a addr; omega
    rw [decide_eq_true e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhV_run hc u (by simpa using pu)
      (by rw [u5]; exact valid _ (by omega))
    have load : u.getMem (u.getReg .x5) = BitVec.ofNat 64 (count 54 (plain lane) k x) := by
      rw [mu, u5, count_reflect (w := 54) (by decide) (plain lane) k x hd]
      exact tblAt k hkn.le (D-x) (by omega) (.inr (by change 2*(D-x) ≤ D; omega))
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split_ifs at pt ⊢
    · exact pt
    · exact Or.inl pt
private theorem failed_column {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*24) ∨ s.pc = b + BitVec.ofNat 64 (4*24)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4*20) ∧
      t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
      RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  exact hpc.elim (uhC_run hc s) (uhE_run hc s)
private theorem scan_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf)
    {lane : Side} {k sm : Nat} (hk : k ≤ 10) (hkn : k < len lane)
    (hsm : sm ≤ total lane) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 20) →
    Table s lane → r < ∑ j ∈ Finset.range fuel, dc 54 (plain lane) k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - d)) →
    s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0) → sm-d ≤ dpDegree 54 (plain lane) k →
    let x := find (dc 54 (plain lane) k sm) fuel d r
    ∃ t, Steps image s (7 * (x.1 - d) + 4) (7 * (x.1 - d) + 4) t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 29) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h15,hs => by
    have hd := dc_le hr
    obtain ⟨_, hb, _, hV, _⟩ := limits lane k hkn.le
    obtain ⟨t1,s1,p1,v1,r1,m1⟩ :=
      read_column hc hk hkn (Nat.sub_le sm d |>.trans hsm) hs s hpc hdp h11 h15
    have hmem : count 54 (plain lane) k (sm-d) = dc 54 (plain lane) k sm d := by rw [dc, if_pos hd]
    have hlt : dc 54 (plain lane) k sm d < 2 ^ 64 := by rw [← hmem]; exact count_lt64 (w := 54) (by decide) (by omega) (plain lane) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    rw [hmem] at v1
    simp only [decide_eq_true_eq] at p1
    dsimp only
    rw [find]
    by_cases hit : r < dc 54 (plain lane) k sm d
    · rw [if_pos hit] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10,
        (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hit] at p1 ⊢
      have hr' := sum_shift hr hit
      have hd' := dc_le hr'
      obtain ⟨t2,s2,p2,v10,v11,r2,m2⟩ := failed_column hc t1 p1
      have hf := find_spec (dc 54 (plain lane) k sm) fuel (d + 1) _ hr'
      obtain ⟨t3,s3,p3,w10,w11,r3,m3⟩ := scan_run hc hk hkn hsm
        fuel (d+1) (r - dc 54 (plain lane) k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, col_prev hd' (by unfold addr; omega)])
        (by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]) (by omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11,
        ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))
private theorem enter_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf)
    {lane : Side} {k sm : Nat} (hk : k ≤ 10) (hkn : k < len lane)
    (hsm : sm ≤ total lane) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s lane → r < ∑ j ∈ Finset.range fuel, dc 54 (plain lane) k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - d)) →
    s.getReg .x12 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)) →
    s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0) →
    let x := find (dc 54 (plain lane) k sm) fuel d r
    ∃ t j, j ≤ 7 * (x.1 - d) + 5 ∧ Steps image s j j t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 29) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h12,h15 => by
    have hd := dc_le hr
    obtain ⟨_, hb, _, hV, _⟩ := limits lane k hkn.le
    have hD := degree_le lane hk
    obtain ⟨u, su, pu, ru, mu⟩ := uhZ_run hc s hpc
    rw [h12,h11,ofNat_ult (by unfold addr; omega) (by unfold addr; omega)] at pu
    by_cases inside : sm-d ≤ dpDegree 54 (plain lane) k
    · rw [decide_eq_false (by unfold addr; omega)] at pu
      obtain ⟨t, st, pt, t10, t11, rt, mt⟩ := scan_run hc hk hkn hsm
        (fuel+1) d r u (by simpa using pu) (fun i hi x hx => by rw [mu]; exact hdp i hi x hx)
        hr hr64 ((ru _ (by decide)).trans h10) ((ru _ (by decide)).trans h11)
        ((ru _ (by decide)).trans h15) inside
      exact ⟨t, _, by omega, su.trans st, pt, t10, t11, ru.trans rt (by decide) (by decide),
        fun a => (mt a).trans (mu a)⟩
    · rw [decide_eq_true (by unfold addr; omega)] at pu
      have hz : dc 54 (plain lane) k sm d = 0 := by
        rw [dc, if_pos hd, count_outside (w := 54) (by decide) (plain lane) k _ (by omega)]
      have miss : ¬r < dc 54 (plain lane) k sm d := by omega
      have hr' := sum_shift hr miss
      have hd' := dc_le hr'
      have hf := find_spec (dc 54 (plain lane) k sm) fuel (d+1) _ hr'
      obtain ⟨v, sv, pv, v11, rv, mv⟩ := uhSkip_run hc u (by simpa using pu)
      obtain ⟨t, j, hj, st, pt, t10, t11, rt, mt⟩ := enter_run hc hk hkn hsm
        fuel (d+1) (r-dc 54 (plain lane) k sm d) v pv
        (fun i hi x hx => by rw [mv,mu]; exact hdp i hi x hx) hr' (by omega)
        (by rw [rv .x10 (by decide), ru .x10 (by decide), h10, hz, Nat.sub_zero])
        (by rw [v11, ru .x11 (by decide), h11, col_prev hd' (by unfold addr; omega)])
        (by rw [rv .x12 (by decide), ru .x12 (by decide), h12])
        (by rw [rv .x15 (by decide), ru .x15 (by decide), h15])
      dsimp only
      rw [find, if_neg miss]
      refine ⟨t, _, by omega, (su.trans sv).trans st, pt, t10, t11, ?_,
        fun a => by rw [mt, mv, mu]⟩
      exact ((ru.trans rv (c := [.x5,.x10,.x11]) (by decide) (by decide)).trans rt (by decide) (by decide))
private theorem digits_run_vf {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf) (lane : Side) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
    k ≤ 10 → k < len lane → sm ≤ total lane → Table s lane → r < count 54 (plain lane) (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (mult lane) → s.getReg .x30 = BitVec.ofNat 64 (slide lane k) →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (cursor lane (k+1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (cursor lane (k+1) 0) →
    ∃ t j, j ≤ 31 * (k + 1) + 7 * sm ∧ Steps image s j (j + 3*(k+1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 38) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits 54 (plain lane) (k + 1) sm r).getD i 0) := by
  intro k
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
      k ≤ 10 → k < len lane → sm ≤ total lane → Table s lane → r < count 54 (plain lane) (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (mult lane) → s.getReg .x30 = BitVec.ofNat 64 (slide lane k) →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (cursor lane (k+1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (cursor lane (k+1) 0) →
      let x := choice 54 (plain lane) k sm r
      x.1 ≤ sm ∧ x.2 < count 54 (plain lane) k (sm - x.1) ∧ ∃ t j, j ≤ 31 + 7 * x.1 ∧ Steps image s j (j+3) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * 38) else b + BitVec.ofNat 64 (4 * 0)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (cursor lane k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ t.getReg .x30 = 0#64 ∧
        t.getReg .x16 = BitVec.ofNat 64 (cursor lane k 0) ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16 x
    obtain ⟨_, hs, _, hV, _⟩ := limits lane k hkn.le
    have hxe : x = find (dc 54 (plain lane) k sm) (widthAt 54 (plain lane) k) 0 r := rfl
    have hr' : r < ∑ j ∈ Finset.range (widthAt 54 (plain lane) k), dc 54 (plain lane) k sm (0 + j) := by simpa only [Nat.zero_add, count_succ] using hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1,s1,p1,a11,a28,a16,a12,a15,r1,m1⟩ := uhA_run hc s hpc
    obtain ⟨ud,ue,_⟩ := row_arith lane k hkn
    rw [h14, h7, h30, ud, h11, addr_prev hkn] at a11 a28
    rw [h14, h7, h30, ud, h16, addr_prev hkn] at a16
    rw [h14, h7, h30, ud, ue, h16, addr_prev hkn, ofNat_add, ent_add] at a12 a15
    rw [ofNat_add] at a15
    obtain ⟨t2,j2,hj2,s2,p2,b10,b11,r2,m2⟩ :=
      enter_run hc hk hkn hsm (widthAt 54 (plain lane) k) 0 r t1 p1
        (fun i hi y hy => by rw [m1]; exact hdp i hi y hy) hr'
        (hr.trans (count_lt64 (w := 54) (by decide) (by omega) (plain lane) _)) ((r1 _ (by decide)).trans h10) a11 a12 a15
    rw [← hxe] at hj2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, c11, c16, c30, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    have he := step lane k (sm - x.1) hkn.le
    rw [b11, r2 .x30 (by decide), r1 .x30 (by decide), h30, he, BitVec.ofNat_add,
        BitVec.add_sub_cancel] at c11
    have he0 := step lane k 0 hkn.le
    rw [r2 .x16 (by decide), a16, r2 .x30 (by decide), r1 .x30 (by decide), h30,
        he0, BitVec.ofNat_add, BitVec.add_sub_cancel] at c16
    refine ⟨hx1, f3, t3, 17+j2+9, by omega, ((s1.trans s2).trans s3).of_eq rfl (by omega), ?_, (r3 _ (by decide)).trans b10, c11,
      c13.trans (ofNat_add p 8), c14, c30, c16, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold addr; omega) (by unfold addr; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold addr; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold addr; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, -, -, c13, -, c30, -, r1, m1⟩ := key 0 sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice 54 (plain lane) 0 sm r = x at *
    have hsx : sm = x.1 := by
      simp only [count, Nat.zero_sub, cntCut, cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, j1, by omega, s1.of_eq rfl (by omega), p1, c13, c30, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, digits_succ, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, c10, c11, c13, c14, c30, c16, r1, m1⟩ := key (k + 1) sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice 54 (plain lane) (k + 1) sm r = x at *
    obtain ⟨u, j2, hj2, s2, p2, d13, d30, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega) (by omega)
      (fun i hi y hy => by
        obtain ⟨hpl,hsi,_,hV,_⟩ := limits lane i hi
        unfold addr
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7)
      (by rw [c30, slide, if_neg (by cases lane <;> simp [len] at hkn ⊢ <;> omega)]) c10 c11 c13 c14 c16
    refine ⟨u, j1+j2, by omega, (s1.trans s2).of_eq rfl (by omega), p2, d13.trans (by congr 1; omega), d30, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [digits_succ, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl
theorem half_run_vf {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf) (lane : Side) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hkn : k ≤ len lane) (hsm : sm ≤ total lane) (hdp : Table s lane) (hr : r < count 54 (plain lane) k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (cursor lane k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (cursor lane k 0))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (slide lane (k-1)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (mult lane)) :
    ∃ t j, j ≤ 31 * k + 7 * sm + 1 ∧ Steps image s j (j+3*k) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits 54 (plain lane) k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at h30
  obtain ⟨t2, j2, hj2, s2, p2, b13, b30, r2, m2, dg⟩ := digits_run_vf hc lane k sm r p s
    (by rw [hpc]; exact (BitVec.add_zero b).symm) (by omega) (by omega) hsm hdp hr hp hpe h31 h30
    h10 h11 h13 h14 h16
  have s3 := Steps.of_ret hc 38 rfl t2 p2
  refine ⟨_, j2+1, by omega, (s2.trans s3).of_eq rfl (by omega), ?_, MachineState.getReg_setPC.trans b13,
    MachineState.getReg_setPC.trans b30, fun r h => MachineState.getReg_setPC.trans (r2 r h),
    fun a ha => m2 a ha, dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [r2 .x1 (by decide)]

private def uwP : List (BitVec 32) := vfCore.take 1
private def uwSel : List (BitVec 32) := (vfCore.drop 1).take 2
private abbrev uwQ : List (BitVec 32) := Survive.vfCoreHead
private def uwA : List (BitVec 32) := (vfCore.drop 14).take 7
private def uwD : List (BitVec 32) := (vfCore.drop 21).take 5
private def uwF : List (BitVec 32) := (vfCore.drop 26).take 3
private def uwG : List (BitVec 32) := (vfCore.drop 30).take 5
private def uwH : List (BitVec 32) := (vfCore.drop 36).take 4
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block vfDH0 := symRun {} uwSel 0x14a8#64 6
shrincs_block vfDHD := symRun {} uwQ 0x1478#64 20
shrincs_block vfDJ40 := symRun {} [0x79c0106f#32] 0x1544#64 4
shrincs_block vfDT0 := symRun {} (Survive.vfCoreTail.take 2) 0x2ce0#64 6
shrincs_block vfDTD := symRun {} ((Survive.vfCoreTail.drop 2).take 5) 0x2ce8#64 12
shrincs_block vfDTTail := symRun {} ((Survive.vfCoreTail.drop 7).take 2) 0x2cfc#64 4
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b vfCore) (s : MachineState)
include hc
theorem uwP_run (hpc : s.pc = b) : ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 1) ∧
    t.getReg .x26 = s.getReg .x1 ∧ RegsPreserved [.x26] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwPs uwPi (by have h := CodeAt.sub hc 0 1 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwQ_run (hb : b = 0x14a4#64) (hhead : CodeAt image 0x1478#64 Survive.vfCoreHead)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 1)) (u : Bool)
    (h10 : s.getReg .x10 = packed u) : ∃ t, Steps image s 13 13 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧
    t.getReg .x22 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x23 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u)) ∧
    t.getReg .x24 = BitVec.ofNat 64 (HT0.len u) ∧
    t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
    t.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (addr (side u) (HT0.len u) 0) ∧
    RegsPreserved [.x5, .x16, .x17, .x22, .x23, .x24, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  subst hb
  have hcS : CodeAt image 0x14a8#64 uwSel := by
    simpa only [uwSel, show (0x14a4#64 : Word) + BitVec.ofNat 64 (4 * 1) = 0x14a8#64 from by decide] using
      CodeAt.sub hc 1 2 (by decide)
  have st1 := symRun_sound vfDH0 hcS s (hpc.trans (by decide)) (by simp [Result.obligs, vfDH0.res, Oblig.all])
  let u1 := vfDH0.res.toState s
  have r1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : u1.pc = 0x1478#64 := by
    simp only [u1, Result.toState_pc, vfDH0.res, E.eval, CmpOp.eval, BinOp.eval, h10]
    cases u <;> decide
  have st2 := symRun_sound vfDHD hhead u1 p1 (by simp [Result.obligs, vfDHD.res, Oblig.all])
  let u2 := vfDHD.res.toState u1
  have r2 : RegsPreserved [.x16, .x17, .x22, .x23, .x24, .x30, .x31] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have u1_10 : u1.getReg .x10 = packed u := (r1 _ (by decide)).trans h10
  have r02 : RegsPreserved [.x5, .x16, .x17, .x22, .x23, .x24, .x30, .x31] s u2 :=
    r1.trans r2 (by decide) (by decide)
  refine ⟨u2, st1.trans st2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r02,
    fun a => (m2 a).trans (m1 a)⟩ <;>
    simp only [u2, Result.toState_getReg, vfDHD.res, RegFile.get, E.eval, BinOp.eval, u1_10] <;>
    clear st1 st2 u1_10 h10 <;> cases u <;> decide

theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 14)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v22 : accessValid (s.getReg .x22) 8 = true) (v23 : accessValid (s.getReg .x23) 8 = true)
    (h22 : s.getMem (s.getReg .x22) = BitVec.ofNat 64 x) (h23 : s.getMem (s.getReg .x23) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64) ∧
      t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hP_hi : x * y / 2 ^ 64 + 1 < 2 ^ 64 := by
    have : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 14 7 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v23, v22⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x22)) (s.getMem (s.getReg .x23)) +
          (if (s.getReg .x11).ult (s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23)) then 1#64 else 0#64))) = true
      then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21) :=
    br_pc (x := 4144#64) (y := 4124#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23) := rfl
  have g29 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x29 =
    rv64_mulhu (s.getMem (s.getReg .x22)) (s.getMem (s.getReg .x23)) +
      (if (s.getReg .x11).ult (s.getMem (s.getReg .x22) * s.getMem (s.getReg .x23)) then 1#64 else 0#64) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x23) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28, .x29] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
  have hst : uwAs.res.steps = 7 ∧ uwAs.res.cycles = 13 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) = t at *
  rw [h22, h23, e7] at g7
  rw [h22, h23, e7, e28, h11] at g29
  rw [h23] at g15
  rw [h22, h23, e7, e28, h11, h12] at p
  have hult : ((BitVec.ofNat 64 (r / 2 ^ 64)).ult (BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) then 1#64 else 0#64))) = decide (r < x * y) := by
    set P := x * y
    have hlow : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) = decide (r % 2 ^ 64 < P % 2 ^ 64) := by
      simp [BitVec.ult, BitVec.toNat_ofNat]
    rw [hlow]
    by_cases hlt : r % 2 ^ 64 < P % 2 ^ 64
    · rw [if_pos (decide_eq_true hlt), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
        bv_ofNat_add, ofNat_ult (by omega) hP_hi]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
    · rw [if_neg (by rw [decide_eq_false hlt]; decide), BitVec.add_zero, ofNat_ult (by omega) (by omega)]
      by_cases h : r < P <;> [rw [decide_eq_true (by omega), decide_eq_true h]; rw [decide_eq_false (by omega), decide_eq_false h]]
  rw [hult] at p
  simp only [decide_eq_true_eq] at p
  exact ⟨t, 7, 13, le_rfl, le_rfl, h, p, g7, g29, g15, rp, mp⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 21)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (P / 2 ^ 64) + (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 P) then 1#64 else 0#64)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧ t.getReg .x22 = s.getReg .x22 + 8#64 ∧ t.getReg .x23 = s.getReg .x23 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x11, .x12, .x22, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 21 5 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h12, h29]
    rw [sub_add_eq_sub_sub]
    exact hs.2

theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 26)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 29) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 26 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 30)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 35) ∧
    t.getReg .x25 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x22 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 30 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 36)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x10 = s.getReg .x25 ∧ t.getReg .x11 = s.getReg .x23 ∧
    t.getReg .x14 = s.getReg .x24 ∧ t.getReg .x16 = s.getReg .x17 ∧
    RegsPreserved [.x10, .x11, .x14, .x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 36 4 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end

theorem core_run {image : Image} {b : Word} (hc : CodeAt image b vfCore) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 14) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x22 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x23 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 26) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x22 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x23 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x11, .x12, .x15, .x22, .x23, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h22, h23 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a29, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h22]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h23]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h22]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h23]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h22,
        (r1 _ (by decide)).trans h23, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b22, b23, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a29
      rw [r1 .x22 (by decide), h22] at b22
      rw [r1 .x23 (by decide), h23, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b23
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b22.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b23.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w22, w23, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w22, w23, w15,
        (r1.trans r2 (c := [.x5, .x7, .x11, .x12, .x15, .x22, .x23, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]
def midClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25]
def result (u : Bool) (rk : Nat) :=
  let v := Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk
  v.1 ++ v.2
theorem vf_unrank_run {image : Image} (hW : VfAt image) (s : MachineState)
    (hpc : s.pc = 0x14a4#64) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (_hlo : (s.getReg .x2).toNat ≤ base)
    (hdp : Table s .left) (hdr : Table s (side u)) (_hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10808 ∧ cyc ≤ 723 + 34 * (11 + HT0.len u) + 25 * HT0.target u ∧
      Steps image s k cyc t ∧ Ret s t WDp.VF10a.unrankClobVf [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (result u rk) (11 + HT0.len u) ∧
      t.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * (11 + HT0.len u)) ∧ t.getReg .x31 = 53#64 := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by
    intro j
    refine (count_le ..).trans_lt ?_
    cases u <;> decide
  obtain ⟨t0, s0, p0, q26, r0, m0⟩ := uwP_run hc s hpc
  have d0 : Table t0 .left := fun k hk x hx h => (m0 _).trans (hdp k hk x hx h)
  have dr : Table t0 (side u) := fun k hk x hx h => (m0 _).trans (hdr k hk x hx h)
  obtain ⟨t1, s1, p1, b22, b23, b24, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 rfl hW.core_head p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c22, c23, c15, r2, m2⟩ := core_run hc u (HT0.target u + 1) 0 rk t1 p1
    (fun k hk x hx h => by rw [m1]; exact d0 k hk x hx h) (fun k hk x hx h => by rw [m1]; exact dr k hk x hx h) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b22 b23
  generalize find (sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 29 (w := 0xb95ff0ef#32) (by decide) rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans (by decide)) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j25, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 35 (w := 0xeadff0ef#32) (by decide) rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide .left (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run_vf hh .left 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (by decide)) (by decide) (by decide)
    (by decide) (by change x.1 ≤ 448; omega) (fun k hk y hy h => by rw [M7]; exact d0 k hk y hy h) mq (by decide) (by decide) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c22)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
    b16' b30' b31'
  rw [n1, bv_ret_align hc] at p8
  have k24 : t8.getReg .x24 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x24 (by decide), r7 .x24 (by decide), r6 .x24 (by decide), r5 .x24 (by decide), r4 .x24 (by decide), r3 .x24 (by decide), r2 .x24 (by decide), b24]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, r9, m9⟩ := uwH_run hc t8 p8
  have hj40c : CodeAt image 0x1544#64 [0x79c0106f#32] := by
    have hs := CodeAt.sub hc 40 1 (by decide)
    have heq : (vfCore.drop 40).take 1 = [0x79c0106f#32] := by decide
    rwa [heq, show (0x14a4#64 : Word) + BitVec.ofNat 64 (4 * 40) = 0x1544#64 from by decide] at hs
  have st10a := symRun_sound vfDJ40 hj40c t9 (p9.trans (by decide)) (by simp [Result.obligs, vfDJ40.res, Oblig.all])
  let t10a := vfDJ40.res.toState t9
  have r10a : RegsPreserved [] t9 t10a := SymState.regsPreserved rfl t9 _
  have m10a : ∀ a, t10a.getMem a = t9.getMem a := SymState.memEq_of_nil rfl t9 _
  have st10b := symRun_sound vfDT0 (by simpa using CodeAt.sub hW.core_tail 0 2 (by decide)) t10a rfl
    (by simp [Result.obligs, vfDT0.res, Oblig.all])
  let t10b := vfDT0.res.toState t10a
  have r10b : RegsPreserved [.x5] t10a t10b := SymState.regsPreserved rfl t10a _
  have m10b : ∀ a, t10b.getMem a = t10a.getMem a := SymState.memEq_of_nil rfl t10a _
  have t10a_31 : t10a.getReg .x31 = 52#64 :=
    (r10a _ (by decide)).trans ((r9 _ (by decide)).trans ((r8 _ (by decide)).trans b31'))
  have p10b : t10b.pc = 0x2ce8#64 := by
    simp only [t10b, Result.toState_pc, vfDT0.res, E.eval, CmpOp.eval, BinOp.eval, t10a_31]; decide
  have hcTD : CodeAt image 0x2ce8#64 ((Survive.vfCoreTail.drop 2).take 5) := by
    simpa only [show (0x2ce0#64 : Word) + BitVec.ofNat 64 (4 * 2) = 0x2ce8#64 from by decide] using
      CodeAt.sub hW.core_tail 2 5 (by decide)
  have st10c := symRun_sound vfDTD hcTD t10b p10b (by simp [Result.obligs, vfDTD.res, Oblig.all])
  let t10c := vfDTD.res.toState t10b
  have r10c : RegsPreserved [.x30, .x31] t10b t10c := SymState.regsPreserved rfl t10b _
  have m10c : ∀ a, t10c.getMem a = t10b.getMem a := SymState.memEq_of_nil rfl t10b _
  have t10b_24 : t10b.getReg .x24 = BitVec.ofNat 64 (HT0.len u) :=
    (r10b _ (by decide)).trans ((r10a _ (by decide)).trans ((r9 _ (by decide)).trans k24))
  have u30 : t10c.getReg .x30 = BitVec.ofNat 64 (slide (side u) (HT0.len u - 1)) := by
    simp only [t10c, Result.toState_getReg, vfDTD.res, RegFile.get, E.eval, BinOp.eval, t10b_24]
    clear st10c t10b_24 k24; cases u <;> decide
  have u31 : t10c.getReg .x31 = BitVec.ofNat 64 (mult (side u)) := by
    simp only [t10c, Result.toState_getReg, vfDTD.res, RegFile.get, E.eval, BinOp.eval]
    cases u <;> decide
  have hcTT : CodeAt image 0x2cfc#64 ((Survive.vfCoreTail.drop 7).take 2) := by
    simpa only [show (0x2ce0#64 : Word) + BitVec.ofNat 64 (4 * 7) = 0x2cfc#64 from by decide] using
      CodeAt.sub hW.core_tail 7 2 (by decide)
  have st10d := symRun_sound vfDTTail hcTT t10c rfl (by simp [Result.obligs, vfDTTail.res, Oblig.all])
  let t10 := vfDTTail.res.toState t10c
  have r10d : RegsPreserved [.x1] t10c t10 := SymState.regsPreserved rfl t10c _
  have m10d : ∀ a, t10.getMem a = t10c.getMem a := SymState.memEq_of_nil rfl t10c _
  have st10a' : Steps image t9 1 1 t10a := st10a
  have st10b' : Steps image t10a 2 2 t10b := st10b
  have st10c' : Steps image t10b 5 8 t10c := st10c
  have st10d' : Steps image t10c 2 2 t10 := st10d
  have s10 : Steps image t9 10 13 t10 := ((st10a'.trans st10b').trans st10c').trans st10d'
  have r10 : RegsPreserved [.x1, .x5, .x30, .x31] t9 t10 :=
    ((r10a.trans r10b (c := [.x1, .x5, .x30, .x31]) (by decide) (by decide)).trans r10c (c := [.x1, .x5, .x30, .x31]) (by decide) (by decide)).trans r10d (by decide) (by decide)
  have m10 : ∀ a, t10.getMem a = t9.getMem a := fun a => (m10d a).trans ((m10c a).trans ((m10b a).trans (m10a a)))
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k23 : t8.getReg .x23 = t2.getReg .x23 := by
    rw [r8 .x23 (by decide), r7 .x23 (by decide), r6 .x23 (by decide), r5 .x23 (by decide), r4 .x23 (by decide), r3 .x23 (by decide)]
  have k25 : t8.getReg .x25 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x25 (by decide), r7 .x25 (by decide), j25, i12]
  have o30' := (r10d .x30 (by decide)).trans u30
  have o31' := (r10d .x31 (by decide)).trans u31
  have noSlide (x : Nat) : cursor (side u) (HT0.len u) x = addr (side u) (HT0.len u) x := by
    have e : slide (side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (cursor (side u) (HT0.len u) 0) := by
    rw [noSlide]
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  have R10 : RegsPreserved midClob t0 t10 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide))
  have t10_x1 : t10.getReg .x1 = s.getReg .x1 := by
    have h1 : t10.getReg .x1 = t10c.getReg .x26 := by
      simp only [t10, Result.toState_getReg, vfDTTail.res, RegFile.get, E.eval]
    rw [h1, r10c .x26 (by decide), r10b .x26 (by decide), r10a .x26 (by decide),
      r9 .x26 (by decide), R68 .x26 (by decide), r2 .x26 (by decide), r1 .x26 (by decide), q26]
  obtain ⟨t11, j11b, hj11b, s11, p11, o13', -, r11, m11, dg11⟩ := half_run_vf hh (side u) (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    rfl (by omega) (by omega) hl.ge (by omega)
    (fun k hk y hy h => by
      obtain ⟨hpl,hsi,_,hV,_⟩ := limits (side u) k hk
      rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold addr; omega)]; unfold addr; omega)]
      exact dr k hk y hy h) (by rw [hp,hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k25))
    (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k23.trans c23)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k24))
    o16' o30' o31'
  rw [hp] at dg11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11.getMem a = s.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega), m0 a]
  have R11 : RegsPreserved midClob t0 t11 := R10.trans r11 (c := midClob) (fun _ h => h) (by decide)
  refine ⟨t11, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11),
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [p11, t10_x1]
  · have hrm : r ∉ midClob := by
      intro h; apply hr; clear * - h; cases r <;> simp_all [midClob, WDp.VF10a.unrankClobVf, callerClob]
    have hr0 : r ∉ [.x26] := by
      intro h; apply hr; clear * - h; cases r <;> simp_all [WDp.VF10a.unrankClobVf, callerClob]
    rw [R11 r hrm, r0 r hr0]
  · exact M11 a (ha _ List.mem_cons_self)
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show plain Side.left = 0 from rfl] at dg8
    dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
        show 0x1260 + 8 * (11 + j) = 0x1260 + 8 * 11 + 8 * j by omega]
      exact dg11 j (by omega)
  · rw [o13']; exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [r11 .x31 (by decide), o31']; cases u <;> rfl

private abbrev vfPushCode    : List (BitVec 32) := (entryVfHead18.drop 0).take 1
private abbrev vfCmpCode     : List (BitVec 32) := (entryVfHead18.drop 1).take 8
private abbrev vfAdjCode     : List (BitVec 32) := (entryVfHead18.drop 9).take 3
private abbrev vfChkCode     : List (BitVec 32) := (entryVfHead18.drop 13).take 3
private abbrev vfRotJumpCode : List (BitVec 32) := (entryVfHead18.drop 16).take 2
private abbrev vfRotLdCode   : List (BitVec 32) := (entryVfTail7.drop 0).take 1
private abbrev vfRotStepCode : List (BitVec 32) := (entryVfTail7.drop 1).take 4
private abbrev vfStoreCode   : List (BitVec 32) := (entryVfTail7.drop 5).take 1
shrincs_block vfPushB    := symRun {} vfPushCode    0x2d04#64 1
shrincs_block vfCmpB     := symRun {} vfCmpCode     0x2d08#64 8
shrincs_block vfAdjB     := symRun {} vfAdjCode     0x2d28#64 3
shrincs_block vfChkB     := symRun {} vfChkCode     0x2d38#64 3
shrincs_block vfRotJumpB := symRun {} vfRotJumpCode 0x2d44#64 2
shrincs_block vfRotLdB   := symRun {} vfRotLdCode   0x2ca8#64 1
shrincs_block vfRotStepB := symRun {} vfRotStepCode 0x2cac#64 4
shrincs_block vfStoreB   := symRun {} vfStoreCode   0x2cbc#64 1

private theorem vf_push27 {image : Image} (hc : CodeAt image 0x2d04#64 entryVfHead18)
    (s : MachineState) (hpc : s.pc = 0x2d04#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x2d08#64 ∧
      t.getReg .x27 = s.getReg .x1 ∧ RegsPreserved [.x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc0 : CodeAt image 0x2d04#64 vfPushCode := by
    simpa only [show (0x2d04#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x2d04#64 from by decide] using
      CodeAt.sub hc 0 1 (by decide)
  have h := symRun_sound vfPushB hc0 s hpc (by simp only [Result.obligs, vfPushB.res, Oblig.all])
  exact ⟨vfPushB.res.toState s, h, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

private theorem vf_select27 {image : Image} (hc : CodeAt image 0x2d04#64 entryVfHead18)
    (s : MachineState) (hpc : s.pc = 0x2d08#64)
    (i : Nat) (hi : i < N_HTX 0) (hm : Params s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = 0x2d34#64 ∧
      t.getReg .x10 = packed (tailRank i) ∧ t.getReg .x11 = low (localRank i) ∧
      t.getReg .x12 = high (localRank i) ∧ RegsPreserved preClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hcC : CodeAt image 0x2d08#64 vfCmpCode := by
    simpa only [show (0x2d04#64 : Word) + BitVec.ofNat 64 (4 * 1) = 0x2d08#64 from by decide] using
      CodeAt.sub hc 1 8 (by decide)
  have h := symRun_sound vfCmpB hcC s hpc (by simp only [Result.obligs, vfCmpB.res, Oblig.all])
  let q := vfCmpB.res.toState s
  have h6 := hm.a
  have h7 := hm.b
  have h10 := hm.c
  have ev : (s.getReg .x12).ult (s.getMem 0xfea4c8#64 +
      (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0)) = !tailRank i := by
    rw [h6, h7, h11, h12]; exact dispatch i hi
  have pq : q.pc = if tailRank i then 0x2d28#64 else 0x2d34#64 := by
    simp only [q, Result.toState_pc, vfCmpB.res, E.eval, BinOp.eval, CmpOp.eval]
    change (if ((s.getReg .x12).ult (s.getMem 0xfea4c8#64 +
        (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0))) = true
        then 0x2d34#64 else 0x2d28#64) = _
    rw [ev]; cases tailRank i <;> rfl
  have rq : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s q := SymState.regsPreserved rfl s _
  have mq : ∀ a, q.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have q5 : q.getReg .x5 = 0xfea4c0#64 := rfl
  have q6 : q.getReg .x6 = _ := h6
  have q7 : q.getReg .x7 = adjusted i := by
    change s.getMem 0xfea4c8#64 + (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0) = _
    rw [h6, h7, h11]; rfl
  have q10 : q.getReg .x10 = packed false := h10
  have q11 : q.getReg .x11 = low i := (rq .x11 (by decide)).trans h11
  have q12 : q.getReg .x12 = high i := (rq .x12 (by decide)).trans h12
  cases hu : tailRank i with
  | false =>
    rw [hu, if_neg (by decide)] at pq
    rw [show localRank i = i by rw [localRank, if_neg (by rw [hu]; decide)]]
    exact ⟨q, 8, by decide, h, pq, q10, q11, q12, rq.mono (by decide), mq⟩
  | true =>
    rw [hu, if_pos rfl] at pq
    have hcA : CodeAt image 0x2d28#64 vfAdjCode := by
      simpa only [show (0x2d04#64 : Word) + BitVec.ofNat 64 (4 * 9) = 0x2d28#64 from by decide] using
        CodeAt.sub hc 9 3 (by decide)
    have ha := symRun_sound vfAdjB hcA q pq
      (by simp only [Result.obligs, vfAdjB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, q5]; decide +kernel)
    let t := vfAdjB.res.toState q
    have rt : RegsPreserved [.x10, .x11, .x12] q t := SymState.regsPreserved rfl q _
    have mt : ∀ a, t.getMem a = q.getMem a := SymState.memEq_of_nil rfl q _
    refine ⟨t, 11, by decide, h.trans ha, rfl, ?_, ?_, ?_, rq.trans rt (by decide) (by decide), fun a => (mt a).trans (mq a)⟩
    · change q.getMem (q.getReg .x5 + 24#64) = _; rw [q5, mq]; exact hm.d
    · change q.getReg .x11 - q.getReg .x6 = _; rw [q11, q6]; exact (subtract i hi hu).1
    · change q.getReg .x12 - q.getReg .x7 = _; rw [q12, q7]; exact (subtract i hi hu).2

theorem vf_invoke {image : Image} (hc : CodeAt image 0x2d04#64 entryVfHead18)
    (s : MachineState) (hpc : s.pc = 0x2d34#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x14a4#64 ∧
      t.getReg .x1 = 0x2d38#64 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h, p, a, r, m⟩ := call_run hc 12 (w := 0xf70fe0ef#32) (by decide) rfl s (hpc.trans (by decide))
  exact ⟨t, h, p.trans (by decide), a.trans (by decide), r, m⟩

private theorem vf_rot_loop {image : Image} (ht : CodeAt image 0x2ca8#64 entryVfTail7) :
    ∀ n (_ : n ≤ 8) {k : Nat} (_ : k + n = 8) (s : MachineState),
      s.pc = 0x2cac#64 → s.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8 * k) → s.getReg .x13 = 0x1300#64 →
      ∃ t, Steps image s (4 * n) (4 * n) t ∧
        t.pc = (if n = 0 then 0x2cac#64 else 0x2cbc#64) ∧
        t.getReg .x5 = 0x1300#64 ∧ RegsPreserved [.x5, .x7] s t ∧
        (∀ a : Word, a.toNat < 0x12c0 + 8 * k ∨ 0x1300 ≤ a.toNat → t.getMem a = s.getMem a) ∧
        (∀ j < n, ∀ {a : Word}, a = BitVec.ofNat 64 (0x12c0 + 8 * (k + j)) →
          t.getMem a = s.getMem (BitVec.ofNat 64 (0x12c0 + 8 * (k + j + 1)))) := by
  have hcS : CodeAt image 0x2cac#64 vfRotStepCode := by
    simpa only [show (0x2ca8#64 : Word) + BitVec.ofNat 64 (4 * 1) = 0x2cac#64 from by decide] using
      CodeAt.sub ht 1 4 (by decide)
  intro n
  induction n with
  | zero =>
    intro _ k hk s hpc h5 _
    have hk8 : k = 8 := by omega
    subst hk8
    exact ⟨s, Steps.refl s, hpc, h5.trans (by decide), fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (by omega)⟩
  | succ m ih =>
    intro hle k hk s hpc h5 h13
    have hstep := symRun_sound vfRotStepB hcS s hpc (by
      simp only [Result.obligs, vfRotStepB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h5, BitVec.add_zero]
      exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega),
        by rw [ofNat_add]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩)
    let u := vfRotStepB.res.toState s
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8 * (k + 1)) := by
      simp only [u, Result.toState_getReg, vfRotStepB.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [ofNat_add, show 0x12c0 + 8 * k + 8 = 0x12c0 + 8 * (k + 1) by omega]
    have hu13 : u.getReg .x13 = 0x1300#64 := (SymState.regsPreserved (clob := [.x5, .x7]) rfl s _ .x13 (by decide)).trans h13
    have hup : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved rfl s _
    have hupc : u.pc = if m = 0 then 0x2cbc#64 else 0x2cac#64 := by
      simp only [u, Result.toState_pc, vfRotStepB.res, E.eval, BinOp.eval, CmpOp.eval, h5, h13]
      rw [ofNat_add, show (0x1300#64 : Word) = BitVec.ofNat 64 0x1300 from rfl]
      by_cases hm0 : m = 0
      · have h1 : 0x12c0 + 8 * k + 8 = 0x1300 := by omega
        rw [h1, if_pos hm0]; decide
      · have hne : BitVec.ofNat 64 (0x12c0 + 8 * k + 8) ≠ BitVec.ofNat 64 0x1300 :=
          ofNat_ne (by omega) (by omega) (by omega)
        rw [if_neg hm0, if_pos (bne_iff_ne.2 hne)]
    have hum : ∀ a : Word, u.getMem a = if a = BitVec.ofNat 64 (0x12c0 + 8 * k) then
        s.getMem (BitVec.ofNat 64 (0x12c0 + 8 * (k + 1))) else s.getMem a := fun a => by
      simp only [u, Result.toState_getMem, vfRotStepB.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, BitVec.add_zero]
      rw [ofNat_add, show 0x12c0 + 8 * k + 8 = 0x12c0 + 8 * (k + 1) by omega]
    cases m with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hstep, hupc, hu5.trans (by rw [show 0x12c0 + 8 * (k + 1) = 0x1300 by omega]), hup, ?_, ?_⟩
      · intro a ha
        have hne : a ≠ BitVec.ofNat 64 (0x12c0 + 8 * k) := by
          rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        rw [hum a, if_neg hne]
      · intro j hj a ha
        obtain rfl : j = 0 := by omega
        rw [Nat.add_zero] at ha ⊢
        rw [hum a, if_pos ha]
    | succ m' =>
      rw [if_neg (by omega)] at hupc
      obtain ⟨t, hrest, htpc, ht5, htp, htout, htin⟩ := ih (by omega) (k := k + 1) (by omega) u hupc hu5 hu13
      rw [if_neg (by omega)] at htpc
      refine ⟨t, Steps.of_eq (hstep.trans hrest) (by dsimp only [vfRotStepB.res]; omega) (by dsimp only [vfRotStepB.res]; omega),
        htpc, ht5, hup.trans htp (by decide) (by decide), ?_, ?_⟩
      · intro a ha
        have hne : a ≠ BitVec.ofNat 64 (0x12c0 + 8 * k) := by
          rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        rw [htout a (by omega), hum a, if_neg hne]
      · intro j hj a ha
        cases j with
        | zero =>
          rw [Nat.add_zero] at ha ⊢
          rw [htout a (by rw [ha, bv_ofNat_toNat_of_lt (by omega)]; omega), hum a, if_pos ha]
        | succ j' =>
          have h1 := htin j' (by omega) (ha.trans (congrArg (BitVec.ofNat 64) (by omega)))
          have hne : BitVec.ofNat 64 (0x12c0 + 8 * (k + 1 + j' + 1)) ≠ BitVec.ofNat 64 (0x12c0 + 8 * k) :=
            ofNat_ne (by omega) (by omega) (by omega)
          rw [h1, hum, if_neg hne]
          exact congrArg s.getMem (congrArg (BitVec.ofNat 64) (by omega))

private theorem vf_finish27 {image : Image}
    (hc : CodeAt image 0x2d04#64 entryVfHead18) (ht : CodeAt image 0x2ca8#64 entryVfTail7)
    (u : Bool) (s : MachineState) (hpc : s.pc = 0x2d38#64)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * (11 + HT0.len u)))
    (h31 : s.getReg .x31 = 53#64) :
    ∃ t k, k ≤ 39 ∧ Steps image s k k t ∧ t.pc = 0x2cc0#64 ∧ Restore27 u s t := by
  have hcChk : CodeAt image 0x2d38#64 vfChkCode := by
    simpa only [show (0x2d04#64 : Word) + BitVec.ofNat 64 (4 * 13) = 0x2d38#64 from by decide] using
      CodeAt.sub hc 13 3 (by decide)
  have hcSt : CodeAt image 0x2cbc#64 vfStoreCode := by
    simpa only [show (0x2ca8#64 : Word) + BitVec.ofNat 64 (4 * 5) = 0x2cbc#64 from by decide] using
      CodeAt.sub ht 5 1 (by decide)
  have hc0 := symRun_sound vfChkB hcChk s hpc (by simp only [Result.obligs, vfChkB.res, Oblig.all])
  let u0 := vfChkB.res.toState s
  have hu0_p : RegsPreserved [.x7, .x13] s u0 := SymState.regsPreserved rfl s _
  have hu0_m : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu0_31 : u0.getReg .x31 = 53#64 := (hu0_p .x31 (by decide)).trans h31
  cases u with
  | true =>
    have h13' : s.getReg .x13 = 0x1300#64 := h13
    have hu0_13 : u0.getReg .x13 = 0x1300#64 := by
      simp only [u0, Result.toState_getReg, vfChkB.res, RegFile.get, E.eval, BinOp.eval, h13']; rfl
    have hu0_pc : u0.pc = 0x2cbc#64 := by
      simp only [u0, Result.toState_pc, vfChkB.res, E.eval, BinOp.eval, CmpOp.eval, h13']; rfl
    have hs1 := symRun_sound vfStoreB hcSt u0 hu0_pc (by
      simp only [Result.obligs, vfStoreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_13, BitVec.add_zero]; decide)
    let t := vfStoreB.res.toState u0
    have ht_p : RegsPreserved [] u0 t := SymState.regsPreserved rfl u0 _
    have ht_m : ∀ a : Word, t.getMem a = if a = 0x1300#64 then 53#64 else s.getMem a := fun a => by
      simp only [t, Result.toState_getMem, vfStoreB.res, memEval, Addr.eval, E.eval, hu0_13, hu0_31, BitVec.add_zero, hu0_m]
    refine ⟨t, 4, by decide, hc0.trans hs1, rfl, hu0_p.trans ht_p (by decide) (by decide), ?_, ?_⟩
    · intro a ha
      have hn := ha _ List.mem_cons_self; simp only at hn
      have hne : a ≠ 0x1300#64 := by rintro rfl; exact absurd hn (by decide)
      rw [ht_m a, if_neg hne]
    · intro c hc'; rw [ht_m]; interval_cases c <;> rfl
  | false =>
    have h13' : s.getReg .x13 = 0x1308#64 := h13
    have hu0_13 : u0.getReg .x13 = 0x1300#64 := by
      simp only [u0, Result.toState_getReg, vfChkB.res, RegFile.get, E.eval, BinOp.eval, h13']; rfl
    have hu0_pc : u0.pc = 0x2d44#64 := by
      simp only [u0, Result.toState_pc, vfChkB.res, E.eval, BinOp.eval, CmpOp.eval, h13']; rfl
    have hcRJ : CodeAt image 0x2d44#64 vfRotJumpCode := by
      simpa only [show (0x2d04#64 : Word) + BitVec.ofNat 64 (4 * 16) = 0x2d44#64 from by decide] using
        CodeAt.sub hc 16 2 (by decide)
    have hcRL : CodeAt image 0x2ca8#64 vfRotLdCode := by
      simpa only [show (0x2ca8#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x2ca8#64 from by decide] using
        CodeAt.sub ht 0 1 (by decide)
    have hi1 := symRun_sound vfRotJumpB hcRJ u0 hu0_pc (by simp only [Result.obligs, vfRotJumpB.res, Oblig.all])
    let u1a := vfRotJumpB.res.toState u0
    have hu1a_5 : u1a.getReg .x5 = 0x12c0#64 := by
      simp only [u1a, Result.toState_getReg, vfRotJumpB.res, RegFile.get, E.eval, BinOp.eval, hu0_13]; rfl
    have hu1a_p : RegsPreserved [.x5] u0 u1a := SymState.regsPreserved rfl u0 _
    have hu1a_m : ∀ a, u1a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (hu0_m a)
    have hi2 := symRun_sound vfRotLdB hcRL u1a rfl (by
      simp only [Result.obligs, vfRotLdB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1a_5, BitVec.add_zero]; decide)
    let u1 := vfRotLdB.res.toState u1a
    have hu1_p : RegsPreserved [.x5, .x31] u0 u1 := hu1a_p.trans (SymState.regsPreserved (clob := [.x31]) rfl u1a _) (by decide) (by decide)
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1a _ a).trans (hu1a_m a)
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8 * 0) :=
      ((SymState.regsPreserved (clob := [.x31]) rfl u1a _) .x5 (by decide)).trans hu1a_5
    have hu1_13 : u1.getReg .x13 = 0x1300#64 := (hu1_p .x13 (by decide)).trans hu0_13
    have hu1_31 : u1.getReg .x31 = s.getMem 0x12c0#64 := by
      simp only [u1, Result.toState_getReg, vfRotLdB.res, RegFile.get, E.eval, hu1a_5, BitVec.add_zero, hu1a_m]
    obtain ⟨u2, hlp, hu2_pc, _, hu2_p, hu2_out, hu2_in⟩ := vf_rot_loop ht 8 le_rfl (k := 0) rfl u1 rfl hu1_5 hu1_13
    rw [if_neg (by decide)] at hu2_pc
    have hu2_13 : u2.getReg .x13 = 0x1300#64 := (hu2_p .x13 (by decide)).trans hu1_13
    have hu2_31 : u2.getReg .x31 = s.getMem 0x12c0#64 := (hu2_p .x31 (by decide)).trans hu1_31
    have hs1 := symRun_sound vfStoreB hcSt u2 hu2_pc (by
      simp only [Result.obligs, vfStoreB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_13, BitVec.add_zero]; decide)
    let t := vfStoreB.res.toState u2
    have ht_p : RegsPreserved [] u2 t := SymState.regsPreserved rfl u2 _
    have ht_m : ∀ a : Word, t.getMem a = if a = 0x1300#64 then s.getMem 0x12c0#64 else u2.getMem a := fun a => by
      simp only [t, Result.toState_getMem, vfStoreB.res, memEval, Addr.eval, E.eval, hu2_13, hu2_31, BitVec.add_zero]
    refine ⟨t, 39, by decide,
      Steps.of_eq ((((hc0.trans hi1).trans hi2).trans hlp).trans hs1)
        (by dsimp only [vfChkB.res, vfRotJumpB.res, vfRotLdB.res, vfStoreB.res])
        (by dsimp only [vfChkB.res, vfRotJumpB.res, vfRotLdB.res, vfStoreB.res]),
      rfl,
      (((hu0_p.trans hu1_p (by decide) (by decide)).trans hu2_p (fun _ h => h) (by decide)).trans ht_p (fun _ h => h) (by decide)),
      ?_, ?_⟩
    · intro a ha
      have hn := ha _ List.mem_cons_self; simp only at hn
      have hne : a ≠ 0x1300#64 := by rintro rfl; exact absurd hn (by decide)
      rw [ht_m a, if_neg hne, hu2_out a (by omega), hu1_m a]
    · intro c hc'
      rw [ht_m]
      interval_cases c
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide)]; exact (hu2_in 0 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 1 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 2 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 3 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 4 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 5 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 6 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 7 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_pos rfl]; rfl

private theorem vf_ret27 {image : Image} (ht : CodeAt image 0x2ca8#64 entryVfTail7)
    (s : MachineState) (hpc : s.pc = 0x2cc0#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.getReg .x27 &&& ~~~1#64 ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcR : CodeAt image 0x2cc0#64 [0x000d8067#32] := by
    have h := CodeAt.sub ht 6 1 (by decide)
    rwa [show (0x2ca8#64 : Word) + BitVec.ofNat 64 (4 * 6) = 0x2cc0#64 from by decide,
      show (entryVfTail7.drop 6).take 1 = [0x000d8067#32] from by decide] at h
  have hf := (CodeAt.fetch_at hcR 0 0x000d8067#32 rfl s (by simpa using hpc)).trans
    (rfl : decodeInstruction 0x000d8067#32 = some (.base (.JALR .x0 .x27 0)))
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) = some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z]
  exact ⟨s.setPC (s.getReg .x27 &&& ~~~1#64), Steps.step hf hs (Steps.refl _), rfl,
    fun _ _ => MachineState.getReg_setPC, fun _ => rfl⟩

theorem vf_decoded {image : Image}
    (hW : VfAt image) (hc : CodeAt image 0x2d04#64 entryVfHead18) (ht : CodeAt image 0x2ca8#64 entryVfTail7)
    (s : MachineState) (hpc : s.pc = 0x2d04#64)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : Survive.DataAt metadata metaBase s) (hdata : Survive.DataAt block base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10868 ∧ cyc ≤ 12697 ∧ Steps image s k cyc t ∧
      Ret s t WDp.VF10a.clipClobVf [(0x1260,0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨s0,e0,p0,saved,r0,m0⟩ := vf_push27 hc s hpc
  have hparams := meta_ok (fun j hj => (m0 _).trans (hmeta j hj))
  have blk : Survive.DataAt block base s0 := fun j hj => (m0 _).trans (hdata j hj)
  obtain ⟨s1,k1,hk1,e1,p1,t10,t11,t12,r1,m1⟩ := vf_select27 hc s0 p0 i hi hparams
    ((r0 _ (by decide)).trans h11) ((r0 _ (by decide)).trans h12)
  obtain ⟨s2,e2,p2,u1,r2,m2⟩ := vf_invoke hc s1 p1
  have s2_x2 : s2.getReg .x2 = s.getReg .x2 := by
    rw [r2 .x2 (by decide), r1 .x2 (by decide), r0 .x2 (by decide)]
  have ds : Survive.DataAt block base s2 := fun j hj => by rw [m2, m1]; exact blk j hj
  obtain ⟨s3,k3,c3,hk3,hc3,e3,⟨p3,r3,m3⟩,hd3,s3_13,s3_31⟩ := vf_unrank_run hW s2 p2 (tailRank i)
    (localRank i) (local_valid i hi) (by rw [s2_x2]; exact le_trans hlo (by decide))
    (table_of_bytes ds _) (table_of_bytes ds _)
    (by unfold StackOK at hsp ⊢; rw [s2_x2]; omega)
    ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1] at p3
  have p3' : s3.pc = 0x2d38#64 := p3.trans (by decide)
  obtain ⟨s4,k4,hk4,e4,p4,h4⟩ := vf_finish27 hc ht (tailRank i) s3 p3' s3_13 s3_31
  have hd4 := restored27 i hi h4 hd3
  obtain ⟨r4,m4,-⟩ := h4
  obtain ⟨s5,e5,p5,r5,m5⟩ := vf_ret27 ht s4 p4
  have hg := (dims (tailRank i)).2.2.2.2
  have s4_x27 : s4.getReg .x27 = s.getReg .x1 := by
    rw [r4 .x27 (by decide), r3 .x27 (by decide), r2 .x27 (by decide), r1 .x27 (by decide), saved]
  refine ⟨s5,_,_,?_,?_,((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
      ⟨?_,fun a ha => ?_,fun a ha => ?_⟩,fun j hj => ?_⟩
  · omega
  · omega
  · rw [p5, s4_x27]
  · have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have n27 : a ∉ [.x27] := by intro h; apply ha; clear * - h; cases a <;> simp_all [WDp.VF10a.clipClobVf, WDp.VF10a.unrankClobVf, callerClob]
    have na : a ∉ [.x5,.x7,.x13,.x31] := by intro h; apply ha; clear * - h; cases a <;> simp_all [WDp.VF10a.clipClobVf, WDp.VF10a.unrankClobVf, callerClob]
    have nb : a ∉ preClob := by intro h; apply ha; clear * - h; cases a <;> simp_all [preClob, WDp.VF10a.clipClobVf, WDp.VF10a.unrankClobVf, callerClob]
    have nu : a ∉ WDp.VF10a.unrankClobVf := by intro h; apply ha; clear * - h; cases a <;> simp_all [WDp.VF10a.clipClobVf, WDp.VF10a.unrankClobVf, callerClob]
    rw [r5 a (by simp), r4 a na, r3 a nu, r2 a (by simp [n]), r1 a nb, r0 a n27]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 64) (by simp)
    rw [m5, m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact h1),
        m3 _ (fun q hq => by
          rcases List.mem_cons.1 hq with rfl|hq
          · simp only; omega
          · rw [List.mem_singleton.1 hq]; simp only [stk, s2_x2] at h2 ⊢; omega),
        m2, m1, m0]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Vf

namespace ShrincsGolfCandidate.S2769.Machine.Survive.ClipVerify
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open WDp.Dual (entryPC metaBase low high)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev pc : Word := 0x2638#64
def code : List (BitVec 32) := [0x010002b7#32, 0xa7028293#32, 0x6c550263#32, 0xe61fe06f#32]
def target (l : Fin 4) := if l.val = 0 then 0x2d04#64 else VF_PC_unrank_wots
def output (l i : Nat) := if l = 0 then HT0.digits i else unrankWots l i
def verifyV (l : Nat) := if l = 0 then 448 else htV l
def call : BitVec 32 := 0x451000ef#32
shrincs_block init3 := symRun {} (code.take 3) pc 5
shrincs_block jump3 := symRun {} ((code.drop 3).take 1) (pc + 12) 5
theorem call_site :
    decodeInstruction call = some (.base (.JAL .x1 0xc50)) ∧
    0x19e8#64 + signExtend21 0xc50 = pc := ⟨rfl,rfl⟩
theorem dispatch {image : Image} (hc : CodeAt image pc code)
    (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t k, k ≤ 4 ∧ Steps image s k k t ∧ t.pc = target l ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound init3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs,init3.res,Oblig.all])
  let u := init3.res.toState s
  have pu : u.pc = if l.val = 0 then 0x2d04#64 else pc + 12 := by
    simp only [u,Result.toState_pc,init3.res,E.eval,CmpOp.eval,hx]
    fin_cases l <;> decide
  have r : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  unfold target
  by_cases e : l.val = 0
  · rw [if_pos e] at pu ⊢
    exact ⟨u, 3, by decide, h, pu, r, m⟩
  · rw [if_neg e] at pu ⊢
    have f := symRun_sound jump3 (CodeAt.sub hc 3 1 (by decide)) u pu
      (by simp only [Result.obligs,jump3.res,Oblig.all])
    have rr : RegsPreserved [.x5] u (jump3.res.toState u) := SymState.regsPreserved rfl u _
    exact ⟨_, 4, le_rfl, h.trans f, rfl, fun x a => (rr x a).trans (r x a),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
structure Installed (image : Image) : Prop where
  gate : CodeAt image pc code
  higher : WotsAtVf image (VF_PC_divmod_128_64 - 60#64)
  routines : WDp.Dual.Vf.VfAt image
  first : CodeAt image 0x2d04#64 WDp.Dual.Vf.entryVfHead18
  firstTail : CodeAt image 0x2ca8#64 WDp.Dual.Vf.entryVfTail7
theorem selected {image : Image} (hc : Installed image) (s : MachineState)
    (l : Fin 4) (hp : s.pc = target l) (i : Nat) (hi : i < N_HTX l)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hr : RodataAt s)
    (h10 : s.getReg .x10 = wotsMetaAddress l)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10868 ∧ cyc ≤ 783 + 34 * htL l + 25 * verifyV l ∧
      Steps image s k cyc t ∧
      Ret s t WDp.VF10a.clipClobVf [(0x1260,0x1260 + 8 * htL l), stk s 64] ∧
      WDigs t (output l i) (htL l) := by
  unfold target at hp
  unfold verifyV output
  by_cases e : l.val = 0
  · rw [if_pos e] at hp
    rw [if_pos e,if_pos e,e]
    rw [e] at hi
    obtain ⟨ha,hb⟩ := WDp.Dual.split_loaded (a := WDp.Dual.metadata) (b := WDp.Dual.block)
      hd (by rw [WDp.Dual.metadata_len])
    rw [WDp.Dual.metadata_len] at hb
    exact WDp.Dual.Vf.vf_decoded hc.routines hc.first hc.firstTail s hp i hi hsp hlo ha hb h11 h12
  · rw [if_neg e] at hp
    rw [if_neg e, if_neg e]
    have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
        (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
    have hs : StackOK s 48 := ⟨hsp.1,le_trans (by decide : 0x200000+48 ≤ 0x200000+64) hsp.2.1,hsp.2.2⟩
    have sb := hlo.trans (by decide : metaBase ≤ RO_FOLD_ODD)
    have H2 : 1 < htW l.val ∧ htCut l.val ≤ 11 ∧ htV l.val < 444 := by fin_cases l <;> decide
    have HL : (11 = 11 ∨ 11 = 10 ∧ htW l.val = 54) ∧ (htW l.val = 43 → htV l.val ≤ 398) ∧
        (wotsLeftBase l = RO_DP_43_CUT2 → htW l.val = 43 ∧ 11 - htCut l.val = 9) := by fin_cases l <;> decide
    have HR : (htRight l.val = 11 ∨ htRight l.val = 10 ∧ htW l.val = 54) ∧ (htW l.val = 43 → htV l.val ≤ 398) ∧
        (wotsRightBase l = RO_DP_43_CUT2 → htW l.val = 43 ∧ htRight l.val - 0 = 9) := by fin_cases l <;> decide
    obtain ⟨t,k,c,hk,hl,r,⟨q,y,g⟩,d⟩ := WDp.unrank_run_vf hc.higher
      s (hp.trans (by decide)) l.val i _ l.isLt hi (hr.wotsMeta l) H.1 (sb.trans H.2.1) H.2.2 sb
      (WDp.table_of_bytes (hr.wotsTables l).1 H2.1 H2.2.1 H2.2.2 HL)
      (WDp.table_of_bytes (hr.wotsTables l).2 H2.1 (Nat.zero_le _) H2.2.2 HR) hs h10 h11 h12
    refine ⟨t,k,c,by omega,by omega,r,⟨q,y.mono (by decide),?_⟩,d⟩
    intro a ha
    apply g
    simp only [stk,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega
theorem run {image : Image} (hc : Installed image) (s : MachineState)
    (l : Fin 4) (hp : s.pc = pc) (i : Nat) (hi : i < N_HTX l)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hr : RodataAt s)
    (h10 : s.getReg .x10 = wotsMetaAddress l)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10872 ∧ cyc ≤ 787 + 34 * htL l + 25 * verifyV l ∧
      Steps image s k cyc t ∧
      Ret s t WDp.VF10a.clipClobVf [(0x1260,0x1260 + 8 * htL l), stk s 64] ∧
      WDigs t (output l i) (htL l) := by
  obtain ⟨u,kd,hkd,e,p,r,m⟩ := dispatch hc.gate s hp l h10
  have sp := r .x2 (by decide)
  have st : StackOK u 64 := by unfold StackOK at hsp ⊢; rw [sp]; exact hsp
  obtain ⟨t,k,c,hk,hl,f,⟨q,y,g⟩,d⟩ := selected hc u l p i hi st (by rw [sp];exact hlo)
    (fun j hj => (m _).trans (hd j hj)) (fun j hj => (m _).trans (hr j hj))
    ((r _ (by decide)).trans h10) ((r _ (by decide)).trans h11) ((r _ (by decide)).trans h12)
  rw [show stk u 64 = stk s 64 by unfold stk; rw [sp]] at g
  rw [r .x1 (by decide)] at q
  exact ⟨t,_,_,by omega,by omega,e.trans f,⟨q,r.trans y (by decide) (by decide),
    fun a h => (g a h).trans (m a)⟩,d⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.ClipVerify
-- 2026-12-18, Kasimir. Embed the paired decoder in the shared HT0 layout.
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open Survive (DataAt halfCode)
open WDp.Dual (tables metaBase split_loaded entryPC)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
-- Eleven-bit route words adapted from Img and PathSlots in PR 1008,
-- 95b69c39d6fd (ty-perbole, Sikloon-btc, PiHiker and matejbester).
def pathCore : List (BitVec 32) := [
  0x00be5713#32, 0x7ffe7e13#32, 0x03f9f513#32, 0x0069d593#32, 0x00359593#32, 0x00b405b3#32,
  0x03f54693#32, 0x00548633#32, 0xa2863603#32, 0x00828293#32, 0x0005b303#32, 0x0085b383#32,
  0x0105b803#32, 0x00a35333#32, 0x00139593#32, 0x00d595b3#32, 0x00b36333#32, 0x00a3d3b3#32,
  0x00181813#32, 0x00d81833#32, 0x0103e3b3#32, 0x00e393b3#32, 0x00e3d3b3#32, 0x08000693#32,
  0x40e686b3#32, 0x00d989b3#32, 0x00d61633#32, 0x00c3e3b3#32, 0x03c33833#32, 0x03c383b3#32,
  0x010383b3#32, 0x03c30333#32, 0x41c00533#32, 0x03c57533#32, 0x0a693023#32, 0x0a793423#32,
  0x0bc93823#32, 0x0aa93c23#32, 0x02090913#32, 0x00004e37#32, 0x000f8067#32]
def pathPads : List (BitVec 32) := [
  0x302e0e13#32, 0x7ffe0e13#32, 0x7ffe0e13#32, 0x081e0e13#32, 0x7ffe0e13#32, 0x740e0e13#32,
  0x100e0e13#32, 0x021e0e13#32, 0x7ffe0e13#32, 0x670e0e13#32, 0x160e0e13#32, 0x040e0e13#32,
  0x3d8e0e13#32, 0x3f0e0e13#32, 0x025e0e13#32, 0x7ffe0e13#32, 0x7cae0e13#32, 0x024e0e13#32,
  0x036e0e13#32, 0x7ffe0e13#32, 0x001e0e13#32]
def pathEngine := pathPads ++ pathCore
def literals := Survive.wordsLE [274877462925,1342575,13288016000,98000]
def pool := dataBytes ++ tables ++ literals ++ (Clip.constants ++ List.replicate 984 (0#8))
def core : List (BitVec 32) := []
theorem lit_len : literals.length = 32 := by rw [literals,Survive.wordsLE_length]; rfl
theorem core_len : core.length = 0 ∧ Gate.CODE_check_hmsg.length = 42 ∧
    Unpack.code.length = 22 := by decide +kernel
private theorem pool_aux (a b c : List Byte)
    (ha : a.length = 2048) (hb : b.length = 32936) (hc : c.length = 32) :
    (a ++ b ++ c ++ (Clip.constants ++ List.replicate 984 (0#8))).length = 36016 := by
  rw [List.length_append,List.length_append,List.length_append,List.length_append,List.length_replicate,Clip.const_len,ha,hb,hc]
theorem pool_len : pool.length = 36016 :=
  pool_aux _ _ _ bytes_len WDp.Dual.lengths.2.1 lit_len

private theorem data_parts {s : MachineState} (a b c : List Byte)
    (ha : a.length = 2048) (hb : b.length = 32936) (hc : c.length = 32)
    (h : DataAt (a ++ b ++ c ++ (Clip.constants ++ List.replicate 984 (0#8))) bookBase s) :
    DataAt a bookBase s ∧ DataAt b metaBase s ∧ DataAt c 0xff2568 s ∧ Clip.Loaded s := by
  have one := split_loaded (a := a ++ b ++ c) (b := (Clip.constants ++ List.replicate 984 (0#8))) h
    (by rw [List.length_append,List.length_append,ha,hb,hc])
  have two := split_loaded (a := a ++ b) (b := c) one.1 (by rw [List.length_append,ha,hb])
  have three := split_loaded (a := a) (b := b) two.1 (by rw [ha])
  rw [ha] at three
  rw [List.length_append,ha,hb] at two
  have cut := (split_loaded (a := Clip.constants) (b := List.replicate 984 (0#8))
    one.2 (by rw [Clip.const_len])).1
  rw [List.length_append,List.length_append,ha,hb,hc] at cut
  exact ⟨three.1,three.2,two.2,Clip.loaded cut⟩
theorem data_slices {s : MachineState} (h : DataAt pool bookBase s) :
    DataAt dataBytes bookBase s ∧ DataAt tables metaBase s ∧ Gate.ConstAt s ∧ Clip.Loaded s := by
  obtain ⟨a,b,c,d⟩ := data_parts _ _ _ bytes_len WDp.Dual.lengths.2.1 lit_len h
  exact ⟨a,b,⟨c 0 (by rw [lit_len]; decide),c 1 (by rw [lit_len]; decide),
    c 2 (by rw [lit_len]; decide),c 3 (by rw [lit_len]; decide)⟩,d⟩
theorem rank_link {image : Image} {b pc : Word} {w : BitVec 32} {off : BitVec 21}
    (h : CodeAt image b Unpack.code) (hop : CodeAt image pc [w])
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (he : pc + signExtend21 off = b) : Unpack.Link image pc :=
  ⟨w,off,hop,hd,by rw [he]; exact h⟩
end ShrincsGolfCandidate.S2769.Machine.Mid.Pack
-- 2026-12-18, Kasimir. Dispatch from the head and leaf decoder to
-- the paired unpacker. Adapted from CodeWDigB, Dig and SignerDecoder in
-- PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.CodeW.Dig.M.PairedPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
open ShrincsGolfCandidate.S2769.Machine.Mid (saved_position same_owner same_leaf item index paired_ranks edge_ranks DigMem)
open CodeW.Paired (allowed)
set_option maxHeartbeats 1600000
structure Saved (s : MachineState) (g : Good p60) (idx : Nat → Nat) : Prop where
  pos : s.getMem 0x10e0#64 = BitVec.ofNat 64 g.pos.nat
  leaf : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (g.pos.leafAt l)
  own0 : s.getMem 0x1110#64 = BitVec.ofNat 64 (g.owner 0)
  uLog : s.getMem 0x1118#64 = BitVec.ofNat 64 g.pos.uLog
  leaves : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (g.ch.leaf r)
  owners : ∀ r < 15, s.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 (g.owner r)
  words : ∀ r : Fin 15, s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = BitVec.ofNat 64 (idx r.val)
theorem saved_of {s : MachineState} {a : BitVec 256} {ha : allowed a}
    (h : Saved s ⟨dgPos a,dgChoice a⟩ (index (item a ha))) : DigMem s (item a ha) where
  pos := by rw [saved_position]; exact h.pos
  leaf l hl := by
    rw [saved_position]
    rw [show ADDR_POS + BitVec.ofNat 64 (8 + 8 * l) = BitVec.ofNat 64 (0x10e8 + 8 * l) by
      rw [show ADDR_POS = BitVec.ofNat 64 0x10e0 from rfl, BitVec.ofNat_add_ofNat]; congr 1; omega]
    interval_cases l <;> exact h.leaf _ (by decide)
  own0 := by rw [same_owner]; exact h.own0
  uLog := by rw [saved_position]; exact h.uLog
  leaves r hr := by
    rw [show ADDR_LEAVES + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1400 + 8 * r) by
      rw [show ADDR_LEAVES = BitVec.ofNat 64 0x1400 from rfl, BitVec.ofNat_add_ofNat]]
    rw [same_leaf a ha r hr]; exact h.leaves r hr
  owners r hr := by
    rw [show ADDR_OWNERS + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1480 + 8 * r) by
      rw [show ADDR_OWNERS = BitVec.ofNat 64 0x1480 from rfl, BitVec.ofNat_add_ofNat]]
    rw [same_owner]; exact h.owners r hr
  words r := by
    rw [show ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val) = BitVec.ofNat 64 (0x1500 + 8 * r.val) by
      rw [show ADDR_BGS_RK = BitVec.ofNat 64 0x1500 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.words r
private def rkCut (i n : Nat) := (ranksCode.drop i).take n
private def dfA := (CODE_decode_hmsg_fields.drop 79).take 3
shrincs_block dfJump := symRun {} dfA 0x1000#64 3
private theorem dfInd : allPcIndep dfA = true := rfl
shrincs_block dfLast := symRun {} (rkCut 0 7) 0x1000#64 7
private theorem dfLastInd : allPcIndep (rkCut 0 7) = true := rfl
theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hr : CodeAt image (p + 0x1804#64) (ranksCode.take 7)) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79)) (W : Nat) (hW : W < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, Steps image s 10 16 t ∧ t.pc = p + 0x1804#64 + BitVec.ofNat 64 (4 * 7) ∧
      RegsPreserved [.x6,.x7,.x28] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (W / 2^26 / 5265 % 255) ∧
      MemEqOutside [(0x1470,0x1478), (0x14f0,0x14f8), (0x1570,0x1578)] s t := by
  have s1 := symRun_reloc dfJump dfInd (CodeAt.sub hc 79 3 (by decide)) s hpc (by
    simp only [Result.obligs, dfJump.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfJump.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 79) - 0x1000#64) = q1 at *
  have p1 : (dfJump.res.st.toState s q1).pc = p + 0x1804#64 := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfJump.res, E.eval]))
  have r1 : RegsPreserved [] s (dfJump.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x14f8), (0x1570, 0x1578)] s (dfJump.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfJump.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfJump.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfJump.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfJump.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfJump.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  generalize dfJump.res.st.toState s q1 = x at *
  have g16 := (r1 .x16 (by decide)).trans h16
  have g15 := (r1 .x15 (by decide)).trans h15
  have st := symRun_reloc dfLast dfLastInd (CodeAt.sub hr 0 7 (by decide)) x
    (p1.trans (BitVec.add_zero _).symm) (by
      simp only [Result.obligs, dfLast.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16]; decide)
  generalize hq : dfLast.res.pc.eval x + (p + 0x1804#64 + BitVec.ofNat 64 (4*0) - 0x1000#64) = q at *
  have mt (m : Word) (h : m ≠ 0x1570#64) : (dfLast.res.st.toState x q).getMem m = x.getMem m := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dfLast.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, g16]
    exact h
  have rt : RegsPreserved [.x6,.x7,.x28] x (dfLast.res.st.toState x q) := SymState.regsPreserved rfl x _
  refine ⟨_, s1.trans st, hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [dfLast.res, E.eval])),
    r1.trans rt (by decide) (by decide), rfl, (mt _ (by decide)).trans w14, (mt _ (by decide)).trans o14, ?_, ?_⟩
  · have e := read_reg dfLast.res.st x q .x16 256#64 rfl
    rw [g16] at e
    refine e.trans ?_
    change rv64_remu (rv64_divu (x.getReg .x15 >>> 26) 5265#64) 255#64 = _
    rw [g15, shr_nat 26 hW, rv64_divu_ofNat _ 5265 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  · intro m hm
    refine (mt m ?_).trans (m1 m hm)
    rintro rfl
    exact (by decide : ¬((0x1570#64 : Word).toNat < 0x1570 ∨ 0x1578 ≤ (0x1570#64 : Word).toNat))
      (hm (0x1570,0x1578) (by simp))
theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hf : CodeAt image (p + 0x17e8#64) finishCode) (hrk : CodeAt image (p + 0x1804#64) (ranksCode.take 7))
    (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (ha : allowed a) (hout : HoutAt s a)
    (link : ShrincsGolfCandidate.S2769.Machine.Mid.Unpack.Link image (p + 0x1804#64 + BitVec.ofNat 64 (4 * 7)))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (item a ha).pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (item a ha).pos.lf2.val) :
    ∃ t k cyc, k ≤ 290 ∧ cyc ≤ 302 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigMem t (item a ha) := by
  rw [saved_position] at ha2 ha3
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : leafRaw a < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + leafRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1 hc s hpc a hout
  obtain ⟨x, sx, px, rx, mx, H2, e6, e28⟩ := dh_store hc t1 p1 a g31 g14 g15 g16
    ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t2, sf, p2, rf, mf, k0, k1', e16, e17, e30⟩ := finish_digest hc hf x px a
    ((rx _ (by decide)).trans g5) ((rx _ (by decide)).trans g15)
    ((mx _ (by decide)).trans ((m1 _).trans (hout_dw hout 2 (by decide))))
  have s2 := sx.trans sf
  have r2 : RegsPreserved [.x6,.x7,.x16,.x17,.x28,.x29,.x30] t1 t2 := rx.trans rf (by decide) (by decide)
  have m2 : MemEqOutside [(0x10e0,0x1120),(0x1500,0x1510)] t1 t2 := fun m hm =>
    (mf m (fun r h => hm r (List.mem_cons_of_mem _ h))).trans
      (mx m (fun r h => hm r (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self ..)))
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop hc (leafRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, (rf _ (by decide)).trans e6, by rw [rf _ (by decide), e28, hO0], e17, fun _ => e30,
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k14, m4⟩ := df_mid hc hrk t3 p3 (dw a 1) l1 I3.x16
    (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, m5⟩ := ShrincsGolfCandidate.S2769.Machine.Mid.Unpack.call link t4 p4 a hout4
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = x.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3, mf] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14⟩ := edge_ranks a ha
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  apply saved_of
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8*r)) = BitVec.ofNat 64 (index (item a ha) r)
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | rfl
    · exact (hi 0x1500#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k0.trans (congrArg (BitVec.ofNat 64) q0.symm))))
    · exact (hi 0x1508#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k1'.trans (congrArg (BitVec.ofNat 64) q1.symm))))
    · let j := (r-2)/2
      have hj : j < 6 := by unfold j; omega
      obtain ⟨a0,a1⟩ := paired_ranks a ha j hj
      obtain ⟨b0,b1⟩ := w5 j (by omega)
      rcases (show r = 2+2*j ∨ r = 3+2*j by unfold j; omega) with e|e
      · rw [e,show 0x1500+8*(2+2*j) = 0x1510+16*j by omega,a0]; exact b0
      · rw [e,show 0x1500+8*(3+2*j) = 0x1510+16*j+8 by omega,a1]; exact b1
    · exact (hi 0x1570#64 (by decide)).trans (k14.trans (congrArg (BitVec.ofNat 64) q14.symm))
private def dfA_vf := (CODE_decode_hmsg_fields_vf.drop 70).take 3
shrincs_block dfJumpVf := symRun {} dfA_vf 0x1000#64 3
private theorem dfIndVf : allPcIndep dfA_vf = true := rfl
theorem df_mid_vf {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf)
    (hr : CodeAt image (p + 0x12b8#64) (ranksCode.take 7)) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 70)) (W : Nat) (hW : W < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, Steps image s 10 16 t ∧ t.pc = p + 0x12b8#64 + BitVec.ofNat 64 (4 * 7) ∧
      RegsPreserved [.x6,.x7,.x28] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (W / 2^26 / 5265 % 255) ∧
      MemEqOutside [(0x1470,0x1478), (0x14f0,0x14f8), (0x1570,0x1578)] s t := by
  have s1 := symRun_reloc dfJumpVf dfIndVf (CodeAt.sub hc 70 3 (by decide)) s hpc (by
    simp only [Result.obligs, dfJumpVf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfJumpVf.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 70) - 0x1000#64) = q1 at *
  have p1 : (dfJumpVf.res.st.toState s q1).pc = p + 0x12b8#64 := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfJumpVf.res, E.eval]))
  have r1 : RegsPreserved [] s (dfJumpVf.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x14f8), (0x1570, 0x1578)] s (dfJumpVf.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfJumpVf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfJumpVf.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfJumpVf.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfJumpVf.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfJumpVf.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  generalize dfJumpVf.res.st.toState s q1 = x at *
  have g16 := (r1 .x16 (by decide)).trans h16
  have g15 := (r1 .x15 (by decide)).trans h15
  have st := symRun_reloc dfLast dfLastInd (CodeAt.sub hr 0 7 (by decide)) x
    (p1.trans (BitVec.add_zero _).symm) (by
      simp only [Result.obligs, dfLast.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16]; decide)
  generalize hq : dfLast.res.pc.eval x + (p + 0x12b8#64 + BitVec.ofNat 64 (4*0) - 0x1000#64) = q at *
  have mt (m : Word) (h : m ≠ 0x1570#64) : (dfLast.res.st.toState x q).getMem m = x.getMem m := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dfLast.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simp only [Addr.eval, E.eval, g16]
    exact h
  have rt : RegsPreserved [.x6,.x7,.x28] x (dfLast.res.st.toState x q) := SymState.regsPreserved rfl x _
  refine ⟨_, s1.trans st, hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [dfLast.res, E.eval])),
    r1.trans rt (by decide) (by decide), rfl, (mt _ (by decide)).trans w14, (mt _ (by decide)).trans o14, ?_, ?_⟩
  · have e := read_reg dfLast.res.st x q .x16 256#64 rfl
    rw [g16] at e
    refine e.trans ?_
    change rv64_remu (rv64_divu (x.getReg .x15 >>> 26) 5265#64) 255#64 = _
    rw [g15, shr_nat 26 hW, rv64_divu_ofNat _ 5265 (by omega) (by decide) (by decide)]
    exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  · intro m hm
    refine (mt m ?_).trans (m1 m hm)
    rintro rfl
    exact (by decide : ¬((0x1570#64 : Word).toNat < 0x1570 ∨ 0x1578 ≤ (0x1570#64 : Word).toNat))
      (hm (0x1570,0x1578) (by simp))
theorem decodeHmsgFields_vf_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields_vf)
    (hrk : CodeAt image (p + 0x12b8#64) (ranksCode.take 7))
    (s : MachineState) (hpc : s.pc = p)
    (h5 : s.getReg .x5 = 0x1040#64) (a : BitVec 256) (ha : allowed a) (hout : HoutAt s a)
    (link : ShrincsGolfCandidate.S2769.Machine.Mid.Unpack.Link image (p + 0x12b8#64 + BitVec.ofNat 64 (4 * 7)))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (item a ha).pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (item a ha).pos.lf2.val) :
    ∃ t k cyc, k ≤ 342 ∧ cyc ≤ 354 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigMem t (item a ha) := by
  have hc48 : CodeAt image p (CODE_decode_hmsg_fields_vf.take 48) := by
    have h := CodeAt.sub hc 0 48 (by decide)
    rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p, List.drop_zero] at h
  rw [saved_position] at ha2 ha3
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : leafRaw a < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + leafRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1_pre_vf hc48 s hpc h5 a hout
  obtain ⟨x, sx, px, rx, mx, H2, e6, e28⟩ := dh_store_pre_vf hc48 t1 p1 a g31 g14 g15 g16
    ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t2, sf, p2, rf, mf, k0, k1', e16, e17, e30⟩ := finish_digest_vf hc x px a
    ((rx _ (by decide)).trans g5) ((rx _ (by decide)).trans g15)
    ((mx _ (by decide)).trans ((m1 _).trans (hout_dw hout 2 (by decide))))
  have s2 := sx.trans sf
  have r2 : RegsPreserved [.x6,.x7,.x16,.x17,.x28,.x29,.x30] t1 t2 := rx.trans rf (by decide) (by decide)
  have m2 : MemEqOutside [(0x10e0,0x1120),(0x1500,0x1510)] t1 t2 := fun m hm =>
    (mf m (fun r h => hm r (List.mem_cons_of_mem _ h))).trans
      (mx m (fun r h => hm r (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self ..)))
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop_vf hc (leafRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, (rf _ (by decide)).trans e6, by rw [rf _ (by decide), e28, hO0], e17, fun _ => e30,
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩ e30
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k14, m4⟩ := df_mid_vf hc hrk t3 p3 (dw a 1) l1 I3.x16
    (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, m5⟩ := ShrincsGolfCandidate.S2769.Machine.Mid.Unpack.call link t4 p4 a hout4
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = x.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3, mf] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14⟩ := edge_ranks a ha
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  apply saved_of
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8*r)) = BitVec.ofNat 64 (index (item a ha) r)
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | rfl
    · exact (hi 0x1500#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k0.trans (congrArg (BitVec.ofNat 64) q0.symm))))
    · exact (hi 0x1508#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k1'.trans (congrArg (BitVec.ofNat 64) q1.symm))))
    · let j := (r-2)/2
      have hj : j < 6 := by unfold j; omega
      obtain ⟨a0,a1⟩ := paired_ranks a ha j hj
      obtain ⟨b0,b1⟩ := w5 j (by omega)
      rcases (show r = 2+2*j ∨ r = 3+2*j by unfold j; omega) with e|e
      · rw [e,show 0x1500+8*(2+2*j) = 0x1510+16*j by omega,a0]; exact b0
      · rw [e,show 0x1500+8*(3+2*j) = 0x1510+16*j+8 by omega,a1]; exact b1
    · exact (hi 0x1570#64 (by decide)).trans (k14.trans (congrArg (BitVec.ofNat 64) q14.symm))
end ShrincsGolfCandidate.CodeW.Dig.M.PairedPick
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
theorem pool_shared : PairedDisk.pool = Mid.Pack.pool := by
  have a : PairedDisk.dataBytes = Mid.dataBytes := rfl
  have b : PairedDisk.tables = WDp.Dual.tables := rfl
  rw [PairedDisk.pool,Mid.Pack.pool,a,b]
  <;> rfl
theorem clip_at : ClipVerify.Installed verifyImage where
  gate := by
    have eq : (helperWords.drop 102).take 4 = ClipVerify.code := by decide +kernel
    rw [← eq]
    simpa only [show (0x24a0#64 : Word) + BitVec.ofNat 64 (4 * 102) = ClipVerify.pc from by decide] using
      CodeAt.sub codeAt_helpers 102 4 (by rw [helperWords_length]; decide)
  higher := wotsAt_VF
  routines := {
    divmod_128_64 := by
      simpa only [show (VF_PC_divmod_128_64 - 60#64) + 60#64 = 0x10ac#64 from by decide] using
        wotsAt_VF.divmod_128_64
    unrank_wots := by
      simpa only [show (VF_PC_divmod_128_64 - 60#64) + 0x434#64 = 0x14a4#64 from by decide] using
        wotsAt_VF.unrank_wots
    unrank_half := by
      simpa only [show (VF_PC_divmod_128_64 - 60#64) + 0x36c#64 = 0x13dc#64 from by decide] using
        wotsAt_VF.unrank_half
    core_head := wotsAt_VF.core_head
    core_tail := wotsAt_VF.core_tail }
  first := by
    have eq : (extWords.drop 72).take 18 = WDp.Dual.Vf.entryVfHead18 := by decide +kernel
    rw [← eq]
    simpa only [show (0x2be4#64 : Word) + BitVec.ofNat 64 (4 * 72) = 0x2d04#64 from by decide] using
      CodeAt.sub codeAt_ext 72 18 (by rw [extWords_length])
  firstTail := by
    have eq : (extWords.drop 49).take 7 = WDp.Dual.Vf.entryVfTail7 := by decide +kernel
    rw [← eq]
    simpa only [show (0x2be4#64 : Word) + BitVec.ofNat 64 (4 * 49) = 0x2ca8#64 from by decide] using
      CodeAt.sub codeAt_ext 49 7 (by rw [extWords_length]; decide)
theorem codeAt_rank : Mid.Verify.At verifyImage := by
  have eq : (helperWords.drop 50).take 41 = Mid.Verify.rankCode := by decide +kernel
  unfold Mid.Verify.At
  rw [← eq]
  simpa only [show (0x24a0#64 : Word) + BitVec.ofNat 64 (4 * 50) = VF_PC_rank_lookup from by decide] using
    CodeAt.sub codeAt_helpers 50 41 (by rw [helperWords_length]; decide)
theorem codeAt_checkHmsg : CodeAt verifyImage VF_PC_check_hmsg Mid.Gate.CODE_check_hmsg_vf := by
  have eq : (routineWords.drop 83).take 38 = Mid.Gate.CODE_check_hmsg_vf := by decide +kernel
  rw [← eq]
  simpa only [show VF_PC_routines + BitVec.ofNat 64 (4 * 83) = VF_PC_check_hmsg from by decide] using
    CodeAt.sub codeAt_routines 83 38 (by rw [routineWords_length]; decide)
theorem codeAt_ranks :
    CodeAt verifyImage (VF_PC_decode_hmsg_fields + 0x12b8#64) (ranksCode.take 7) := by
  have eq : (helperWords.drop 42).take 7 = ranksCode.take 7 := by decide +kernel
  rw [← eq]
  simpa only [show (0x24a0#64 : Word) + BitVec.ofNat 64 (4 * 42) = VF_PC_decode_hmsg_fields + 0x12b8#64 from by decide] using
    CodeAt.sub codeAt_helpers 42 7 (by rw [helperWords_length]; decide)
theorem rank_jump :
    Mid.Unpack.Link verifyImage (VF_PC_decode_hmsg_fields + 0x12b8#64 + BitVec.ofNat 64 (4 * 7)) := by
  have eq : (helperWords.drop 49).take 1 = [0xe61ff06f#32] := by decide +kernel
  have h := CodeAt.sub codeAt_helpers 49 1 (by rw [helperWords_length]; decide)
  rw [eq, show (0x24a0#64 : Word) + BitVec.ofNat 64 (4 * 49) = VF_PC_decode_hmsg_fields + 0x12b8#64 + BitVec.ofNat 64 (4 * 7) from by decide] at h
  have hu : CodeAt verifyImage 0x23c4#64 Mid.Unpack.code := by
    have eq2 : (slot251cWords.drop 0).take 22 = Mid.Unpack.code := by decide +kernel
    rw [← eq2]
    simpa only [show (0x23c4#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x23c4#64 from by decide] using
      CodeAt.sub codeAt_slot251c 0 22 (by rw [slot251cWords_length]; decide)
  exact ⟨0xe61ff06f#32, BitVec.ofInt 21 (-416), h, rfl,
    by simpa only [show (VF_PC_decode_hmsg_fields + 0x12b8#64 + BitVec.ofNat 64 (4 * 7)) + signExtend21 (BitVec.ofInt 21 (-416)) = 0x23c4#64 from by decide] using hu⟩
end ShrincsGolfCandidate.S2769.Machine.Survive
