-- Modified 2026-12-24. Move the linear part of the signer boot stage (162 words) from the appended extension into the 173-word NOP run of Mid.Pack.core at 0x78e0; signer 31,496 bytes, instruction count unchanged; total 46,328 bytes.
-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Link layer-zero dispatch with both 366-word extensions.
-- Modified 2026-12-18 by Kasimir. Added the paired middle-rank
-- implementation with explicit machine states and instruction bounds.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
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
theorem dh_lf1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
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
theorem dh_store {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 22)) (a : BitVec 256)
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
  -- owners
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
  -- words below the loops are kept to the end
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
-- Reuse the unchanged bit fields and positions of CodeWDigA/B and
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
-- Edge ranks retain the exact 9/9/255 boundaries from CodeWDigA.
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
-- fields are valid. Only the first field and joint carry require checks.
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
theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 16)) (hr : RegsPreserved leafClob s t)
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
  -- deep or shallow leaf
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
  -- first field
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
end ShrincsGolfCandidate.S2769.Machine.Mid.Gate
-- 2026-12-18, Kasimir. One selector bit per pair of rank bytes.
-- The loop reuses CodeWDigB's symbolic step and memory-frame reasoning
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
-- machine calling convention and the load proofs.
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
-- refusal of the suffix of valid ranks not offered by the signer.
-- Uses wotsMetaAddress from PR 1008, 95b69c39d6fd, and the register
-- convention of PiHiker's UOne adapted from matejbester PR 974.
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
abbrev pc : Word := 0x78b0#64
abbrev resume : Word := 0x18f8#64
abbrev refuse : Word := 0x1974#64
def code : List (BitVec 32) := [
  0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0xd04fa06f#32,
  0x00ff22b7#32, 0x5882b303#32, 0x5902b383#32, 0x0065be33#32,
  0x01c383b3#32, 0x00766463#32, 0x07c08093#32, 0x4480006f#32]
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
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧ t.pc = entryPC 0x7810#64 ∧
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
    change b.getReg .x1 + 124#64 = _
    rw [b1]; rfl
end
end ShrincsGolfCandidate.S2769.Machine.Mid.Clip
-- 2026-12-18, Kasimir. Dispatch all four verifier decoders.
-- Keep PiHiker's WotsDp convention from PR 1008, 95b69c39d6fd.
-- The verifier handles the full catalogue, including the valid tail.
namespace ShrincsGolfCandidate.S2769.Machine.Survive.ClipVerify
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open WDp.Dual (entryPC metaBase low high)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev pc : Word := 0x30b4#64
def code : List (BitVec 32) := [
  0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0xc64fe06f#32, 0x36c0006f#32]
def target (l : Fin 4) := if l.val = 0 then WDp.Dual.entryPC VF_PC_boot else VF_PC_unrank_wots
def output (l i : Nat) := if l = 0 then HT0.digits i else unrankWots l i
def verifyV (l : Nat) := if l = 0 then 448 else htV l
def call : BitVec 32 := 0x57c010ef#32
shrincs_block init3 := symRun {} (code.take 3) pc 5
shrincs_block jump3 := symRun {} ((code.drop 3).take 1) (pc + 12) 5
shrincs_block jump4 := symRun {} ((code.drop 4).take 1) (pc + 16) 5
theorem call_site :
    decodeInstruction call = some (.base (.JAL .x1 0x157c)) ∧
    0x1b38#64 + signExtend21 0x157c = pc := ⟨rfl,rfl⟩
theorem dispatch {image : Image} (hc : CodeAt image pc code)
    (s : MachineState) (hp : s.pc = pc)
    (l : Fin 4) (hx : s.getReg .x10 = wotsMetaAddress l) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = target l ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound init3 (CodeAt.sub hc 0 3 (by decide)) s hp
    (by simp only [Result.obligs,init3.res,Oblig.all])
  let u := init3.res.toState s
  have pu : u.pc = if l.val = 0 then pc + 16 else pc + 12 := by
    simp only [u,Result.toState_pc,init3.res,E.eval,CmpOp.eval,hx]
    fin_cases l <;> decide
  have r : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  unfold target
  by_cases e : l.val = 0
  · rw [if_pos e] at pu ⊢
    have f := symRun_sound jump4 (CodeAt.sub hc 4 1 (by decide)) u pu
      (by simp only [Result.obligs,jump4.res,Oblig.all])
    have rr : RegsPreserved [.x5] u (jump4.res.toState u) := SymState.regsPreserved rfl u _
    exact ⟨_,h.trans f,rfl,fun x a => (rr x a).trans (r x a),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
  · rw [if_neg e] at pu ⊢
    have f := symRun_sound jump3 (CodeAt.sub hc 3 1 (by decide)) u pu
      (by simp only [Result.obligs,jump3.res,Oblig.all])
    have rr : RegsPreserved [.x5] u (jump3.res.toState u) := SymState.regsPreserved rfl u _
    exact ⟨_,h.trans f,rfl,fun x a => (rr x a).trans (r x a),
      fun a => (SymState.memEq_of_nil rfl u _ a).trans (m a)⟩
structure Installed (image : Image) : Prop where
  gate : CodeAt image pc code
  higher : WotsAt image VF_PC_routines
  routines : WDp.Dual.At image VF_PC_boot
  first : CodeAt image (WDp.Dual.entryPC VF_PC_boot) WDp.Dual.entry
theorem selected {image : Image} (hc : Installed image) (s : MachineState)
    (l : Fin 4) (hp : s.pc = target l) (i : Nat) (hi : i < N_HTX l)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt WDp.Dual.tables metaBase s) (hr : RodataAt s)
    (h10 : s.getReg .x10 = wotsMetaAddress l)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10835 ∧ cyc ≤ 751 + 37 * htL l + 27 * verifyV l ∧
      Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1260 + 8 * htL l), stk s 64] ∧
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
    exact WDp.Dual.decoded hc.routines hc.first s hp i hi hsp hlo ha hb h11 h12
  · rw [if_neg e] at hp
    rw [if_neg e, if_neg e]
    have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
        (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
    have hs : StackOK s 48 := ⟨hsp.1,le_trans (by decide : 0x200000+48 ≤ 0x200000+64) hsp.2.1,hsp.2.2⟩
    have sb := hlo.trans (by decide : metaBase ≤ RO_FOLD_ODD)
    obtain ⟨t,k,c,hk,hl,r,⟨q,y,g⟩,d⟩ := unrankWots_sharp hc.higher s hp l.val i _ l.isLt hi
      (hr.wotsMeta l) H.1 (sb.trans H.2.1) H.2.2 sb (hr.wotsTables l) hs h10 h11 h12
    refine ⟨t,k,c,by omega,by omega,r,⟨q,y,?_⟩,d⟩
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
    ∃ t k cyc, k ≤ 10839 ∧ cyc ≤ 755 + 37 * htL l + 27 * verifyV l ∧
      Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1260 + 8 * htL l), stk s 64] ∧
      WDigs t (output l i) (htL l) := by
  obtain ⟨u,e,p,r,m⟩ := dispatch hc.gate s hp l h10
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
-- Former 118-word NOP run: the rank generator (117 words) and a jump back to the verifier boot exit.
def rankHole : List (BitVec 32) := [
  0x01000437#32, 0xb2040413#32, 0x00ffd4b7#32, 0xf8048493#32, 0x00043283#32, 0x00843303#32, 0xfe54b823#32, 0xfe64bc23#32, 0x01040413#32, 0x03040513#32,
  0x03040593#32, 0x00000693#32, 0xff010fb7#32, 0x00044703#32, 0x00144783#32, 0x00244803#32, 0x00344883#32, 0x00444903#32, 0x00544983#32, 0x00644a03#32,
  0x00744b03#32, 0x00100293#32, 0x01429ab3#32, 0xfffa8a93#32, 0x001b7293#32, 0x02028263#32, 0x00046283#32, 0x0054a023#32, 0x050012b7#32, 0x90428293#32,
  0x0054a223#32, 0x0004a423#32, 0x0004a623#32, 0x01048493#32, 0x00070d13#32, 0x01274463#32, 0x00090d13#32, 0x00000b93#32, 0x41790e33#32, 0x00078d93#32,
  0x01c7c463#32, 0x000e0d93#32, 0x00000c13#32, 0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x00080393#32, 0x01d84463#32, 0x000e8393#32,
  0x0793c063#32, 0x008c1293#32, 0x005bef33#32, 0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32, 0x01829293#32, 0x005f6f33#32, 0x0146d863#32, 0x0005b603#32,
  0x00858593#32, 0x04000693#32, 0x015672b3#32, 0x013282b3#32, 0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32, 0x00448493#32, 0xfff28293#32,
  0xfe029ae3#32, 0x01ff0f33#32, 0x001c8c93#32, 0xfd93d2e3#32, 0x001c0c13#32, 0xf98dd0e3#32, 0x001b8b93#32, 0xf77d52e3#32, 0x002b7293#32, 0x00028663#32,
  0x0004a023#32, 0x00448493#32, 0x00840413#32, 0xeea414e3#32, 0x00058413#32, 0x00043283#32, 0x0054b023#32, 0x0004b423#32, 0x01048493#32, 0x2b048513#32,
  0x00846283#32, 0x0054b023#32, 0x0004b423#32, 0x00440413#32, 0x01048493#32, 0xfea496e3#32, 0x00c40413#32, 0x24048513#32, 0x00043283#32, 0x0054b023#32,
  0x00840413#32, 0x00848493#32, 0xfea498e3#32, 0x08848513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x07848513#32, 0x00043283#32, 0x0054b023#32,
  0x00840413#32, 0x00848493#32, 0xfea498e3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x2800006f#32]

def verifyCore : List (BitVec 32) :=
  CODE_divmod_128_64 ++ Unpack.code ++ pathEngine ++ Survive.ClipVerify.code ++
    rankHole ++ halfCode ++ WDp.Dual.core ++ WDp.Dual.entry
def literals := Survive.wordsLE [274877462925,1342575,13288016000,98000]
def pool := dataBytes ++ tables ++ literals ++ (Clip.constants ++ List.replicate 984 (0#8))
-- Former 173-word NOP run: the linear part of the signer boot stage (162 words) and 11 NOPs.
def bootHole : List (BitVec 32) := [
  0x01000537#32, 0x9cb50513#32, 0x00ff35b7#32, 0x97058593#32, 0x00ff4637#32, 0xc9060613#32, 0xa95fd16f#32, 0x00fff537#32, 0x5a050513#32, 0x010005b7#32,
  0x9f058593#32, 0x01000637#32, 0xa7dfd16f#32, 0x01000137#32, 0xa4010113#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32, 0x00ff4537#32,
  0xc9050513#32, 0xc39f90ef#32, 0x03500613#32, 0x00600693#32, 0xc2df90ef#32, 0x01000537#32, 0x9f050513#32, 0x00fea5b7#32, 0x4c058593#32, 0x00400613#32,
  0x4b4000ef#32, 0x00ff25b7#32, 0x56858593#32, 0x00600613#32, 0x4a4000ef#32, 0x01000537#32, 0xa6450513#32, 0x00fea5b7#32, 0xcc058593#32, 0x0b250613#32,
  0x448000ef#32, 0x650000ef#32, 0x01000437#32, 0xb2040413#32, 0x00ffd4b7#32, 0xf8048493#32, 0x00043283#32, 0x00843303#32, 0xfe54b823#32, 0xfe64bc23#32,
  0x01040413#32, 0x03040513#32, 0x03040593#32, 0x00000693#32, 0xff010fb7#32, 0x00044703#32, 0x00144783#32, 0x00244803#32, 0x00344883#32, 0x00444903#32,
  0x00544983#32, 0x00644a03#32, 0x00744b03#32, 0x00100293#32, 0x01429ab3#32, 0xfffa8a93#32, 0x001b7293#32, 0x02028263#32, 0x00046283#32, 0x0054a023#32,
  0x050012b7#32, 0x90428293#32, 0x0054a223#32, 0x0004a423#32, 0x0004a623#32, 0x01048493#32, 0x00070d13#32, 0x01274463#32, 0x00090d13#32, 0x00000b93#32,
  0x41790e33#32, 0x00078d93#32, 0x01c7c463#32, 0x000e0d93#32, 0x00000c13#32, 0x418e0eb3#32, 0x411e8cb3#32, 0x000cd463#32, 0x00000c93#32, 0x00080393#32,
  0x01d84463#32, 0x000e8393#32, 0x0793c063#32, 0x008c1293#32, 0x005bef33#32, 0x010c9293#32, 0x005f6f33#32, 0x419e82b3#32, 0x01829293#32, 0x005f6f33#32,
  0x0146d863#32, 0x0005b603#32, 0x00858593#32, 0x04000693#32, 0x015672b3#32, 0x013282b3#32, 0x01465633#32, 0x414686b3#32, 0x00028a63#32, 0x01e4a023#32,
  0x00448493#32, 0xfff28293#32, 0xfe029ae3#32, 0x01ff0f33#32, 0x001c8c93#32, 0xfd93d2e3#32, 0x001c0c13#32, 0xf98dd0e3#32, 0x001b8b93#32, 0xf77d52e3#32,
  0x002b7293#32, 0x00028663#32, 0x0004a023#32, 0x00448493#32, 0x00840413#32, 0xeea414e3#32, 0x00058413#32, 0x00043283#32, 0x0054b023#32, 0x0004b423#32,
  0x01048493#32, 0x2b048513#32, 0x00846283#32, 0x0054b023#32, 0x0004b423#32, 0x00440413#32, 0x01048493#32, 0xfea496e3#32, 0x00c40413#32, 0x24048513#32,
  0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32, 0x08848513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x07848513#32,
  0x00043283#32, 0x0054b023#32, 0x00840413#32, 0x00848493#32, 0xfea498e3#32, 0x25048513#32, 0x0004b023#32, 0x00848493#32, 0xfea49ce3#32, 0x00fea137#32,
  0xcc010113#32, 0xaa1f906f#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32]

def core : List (BitVec 32) :=
  CODE_divmod_128_64 ++ Unpack.code ++ Clip.code ++ bootHole ++
    halfCode ++ WDp.Dual.core ++ WDp.Dual.entry
theorem lit_len : literals.length = 32 := by rw [literals,Survive.wordsLE_length]; rfl
theorem core_len : core.length = 366 ∧ Gate.CODE_check_hmsg.length = 42 ∧
    Unpack.code.length = 22 := by decide +kernel
private theorem pool_aux (a b c : List Byte)
    (ha : a.length = 2048) (hb : b.length = 32936) (hc : c.length = 32) :
    (a ++ b ++ c ++ (Clip.constants ++ List.replicate 984 (0#8))).length = 36016 := by
  rw [List.length_append,List.length_append,List.length_append,List.length_append,List.length_replicate,Clip.const_len,ha,hb,hc]
theorem pool_len : pool.length = 36016 :=
  pool_aux _ _ _ bytes_len WDp.Dual.lengths.2.1 lit_len
theorem code_slices {im : Image} {b : Word} (h : CodeAt im b core) :
    WDp.Dual.At im b ∧ CodeAt im (entryPC b) WDp.Dual.entry ∧
      CodeAt im (b + 72) Unpack.code := by
  have slice (i n : Nat) (hn : i+n ≤ 366) :=
    CodeAt.sub h i n (by rw [core_len.1]; exact hn)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · have e := slice 0 18 (by decide)
    rwa [show (core.drop 0).take 18 = CODE_divmod_128_64 by decide +kernel,
      show b + BitVec.ofNat 64 (4*0) = b from BitVec.add_zero b] at e
  · have e := slice 267 58 (by decide)
    rw [show (core.drop 267).take 58 = WDp.Dual.core by decide +kernel] at e
    exact e
  · have e := slice 225 42 (by decide)
    rw [show (core.drop 225).take 42 = halfCode by decide +kernel] at e
    exact e
  · have e := slice 325 41 (by decide)
    rw [show (core.drop 325).take 41 = WDp.Dual.entry by decide +kernel] at e
    exact e
  · have e := slice 18 22 (by decide)
    rw [show (core.drop 18).take 22 = Unpack.code by decide +kernel] at e
    exact e
theorem verify_len : verifyCore.length = 366 := by decide +kernel
theorem vcode_slices {im : Image} {b : Word} (h : CodeAt im b verifyCore) :
    WDp.Dual.At im b ∧ CodeAt im (entryPC b) WDp.Dual.entry ∧
      CodeAt im (b + 72) Unpack.code := by
  have slice (i n : Nat) (hn : i+n ≤ 366) :=
    CodeAt.sub h i n (by rw [verify_len]; exact hn)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · have e := slice 0 18 (by decide)
    rwa [show (verifyCore.drop 0).take 18 = CODE_divmod_128_64 by decide +kernel,
      show b + BitVec.ofNat 64 (4*0) = b from BitVec.add_zero b] at e
  · have e := slice 267 58 (by decide)
    rw [show (verifyCore.drop 267).take 58 = WDp.Dual.core by decide +kernel] at e
    exact e
  · have e := slice 225 42 (by decide)
    rw [show (verifyCore.drop 225).take 42 = halfCode by decide +kernel] at e
    exact e
  · have e := slice 325 41 (by decide)
    rw [show (verifyCore.drop 325).take 41 = WDp.Dual.entry by decide +kernel] at e
    exact e
  · have e := slice 18 22 (by decide)
    rw [show (verifyCore.drop 18).take 22 = Unpack.code by decide +kernel] at e
    exact e
theorem sign_gate {im : Image} (h : CodeAt im 0x7810#64 core) :
    CodeAt im Clip.pc Clip.code := by
  have hh := CodeAt.sub h 40 12 (by rw [core_len.1]; decide)
  rw [show (core.drop 40).take 12 = Clip.code by decide +kernel] at hh
  exact hh
theorem verify_slots {im : Image} (h : CodeAt im Survive.VF_PC_boot verifyCore)
    (w : Survive.WotsAt im Survive.VF_PC_routines) :
    Survive.ClipVerify.Installed im ∧ CodeAt im 0x2fbc#64 pathEngine := by
  obtain ⟨a,b,_⟩ := vcode_slices h
  have hh := CodeAt.sub h 102 5 (by rw [verify_len]; decide)
  have he := CodeAt.sub h 40 62 (by rw [verify_len]; decide)
  rw [show (verifyCore.drop 102).take 5 = Survive.ClipVerify.code by decide +kernel] at hh
  rw [show (verifyCore.drop 40).take 62 = pathEngine by decide +kernel] at he
  exact ⟨⟨hh,w,a,b⟩,he⟩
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
    (h : CodeAt image b core) (hop : CodeAt image pc [w])
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (he : pc + signExtend21 off = b + 72) : Unpack.Link image pc :=
  ⟨w,off,hop,hd,by rw [he]; exact (code_slices h).2.2⟩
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
  -- owners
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
  -- words below the loops are kept to the end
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
theorem verifyCore_at : CodeAt verifyImage VF_PC_boot Mid.Pack.verifyCore := by
  rw [show Mid.Pack.verifyCore = bootWords by decide +kernel]
  exact codeAt_boot
theorem clip_at : ClipVerify.Installed verifyImage :=
  (Mid.Pack.verify_slots verifyCore_at wotsAt_VF).1
theorem codeAt_rank : Mid.Verify.At verifyImage := by
  have eq : (helperWords.drop 114).take 52 = Mid.Verify.rankCode := by decide +kernel
  unfold Mid.Verify.At
  rw [← eq]
  exact CodeAt.sub codeAt_helpers 114 52 (by rw [helperWords_length]; decide)
theorem codeAt_checkHmsg : CodeAt verifyImage VF_PC_check_hmsg Mid.Gate.CODE_check_hmsg := by
  have eq : (routineWords.drop 90).take 42 = Mid.Gate.CODE_check_hmsg := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_routines 90 42 (by rw [routineWords_length]; decide)
theorem codeAt_ranks :
    CodeAt verifyImage (VF_PC_decode_hmsg_fields + 0x1804#64) (ranksCode.take 7) := by
  have eq : (helperWords.drop 93).take 7 = ranksCode.take 7 := by decide +kernel
  rw [← eq]
  exact CodeAt.sub codeAt_helpers 93 7 (by rw [helperWords_length]; decide)
theorem rank_jump :
    Mid.Unpack.Link verifyImage (VF_PC_decode_hmsg_fields + 0x1804#64 + BitVec.ofNat 64 (4*7)) := by
  have eq : (helperWords.drop 100).take 1 = [0x4180006f#32] := by decide +kernel
  have h := CodeAt.sub codeAt_helpers 100 1 (by rw [helperWords_length]; decide)
  rw [eq] at h
  exact ⟨0x4180006f,0x418,h,rfl,(Mid.Pack.vcode_slices verifyCore_at).2.2⟩
end ShrincsGolfCandidate.S2769.Machine.Survive
