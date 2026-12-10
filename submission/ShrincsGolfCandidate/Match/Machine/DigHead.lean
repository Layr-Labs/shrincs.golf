import ShrincsGolfCandidate.Match.Machine.DigCheck

/-! # Lane D, part 4: first part of `decode_hmsg_fields` (position, number of owners, first owner, leaf bits) -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_decode_hmsg_fields
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

private def dhA : List (BitVec 32) := CODE_decode_hmsg_fields.take 15
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 15).take 3
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 18).take 2
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 20).take 28
private def dhC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 48).take 11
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

theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 960 ∧ p.lf2.val < 512 ∧ p.lf3.val < 416 := ⟨p.lf0.2, p.lf1.2, p.lf2.2, p.lf3.2⟩

theorem or_nat {A B : Nat} (k : Nat) (hk : k < 64) (hB : B < 2 ^ k) (h : A * 2 ^ k + B < 2 ^ 64) :
    BitVec.ofNat 64 B ||| BitVec.ofNat 64 A <<< k = BitVec.ofNat 64 (B + A * 2 ^ k) := by
  have h1 := nat_lor_eq_add_of_shift (b := A) hB
  rw [Nat.shiftLeft_eq] at h1
  rw [shl_nat k hk (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), h1]

theorem pos_val (a b c d : Nat) (ha : a < 512) (hb : b < 960) (hc : c < 512) (hd : d < 416) :
    ((BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< 9) ||| BitVec.ofNat 64 c <<< 19) ||| BitVec.ofNat 64 d <<< 28 =
      BitVec.ofNat 64 (a + b * 2 ^ 9 + c * 2 ^ 19 + d * 2 ^ 28) := by
  rw [or_nat 9 (by decide) (by omega) (by omega), or_nat 19 (by decide) (by omega) (by omega), or_nat 28 (by decide) (by omega) (by omega)]

/-- The number of round-0 owners, as a logarithm. -/
theorem uLog_val (b d : Nat) (hb : b < 960) (hd : d < 416) :
    6#64 - ((if (BitVec.ofNat 64 b).ult 896#64 = true then (1 : Word) else 0) + (if (BitVec.ofNat 64 d).ult 320#64 = true then (1 : Word) else 0)) =
      BitVec.ofNat 64 (4 + (shallow 1 b + shallow 3 d)) := by
  rw [show (BitVec.ofNat 64 b).ult 896#64 = decide (b < 896) from bv_ult_nat (by omega) (by decide),
    show (BitVec.ofNat 64 d).ult 320#64 = decide (d < 320) from bv_ult_nat (by omega) (by decide),
    show shallow 1 b = if 896 ≤ b then 1 else 0 from rfl, show shallow 3 d = if 320 ≤ d then 1 else 0 from rfl]
  have g1 : (if 896 ≤ b then 1 else 0) = if b < 896 then 0 else 1 := by split_ifs <;> omega
  have g2 : (if 320 ≤ d then 1 else 0) = if d < 320 then 0 else 1 := by split_ifs <;> omega
  rw [g1, g2]
  by_cases h1 : b < 896 <;> by_cases h2 : d < 320 <;> simp only [h1, h2, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;> rfl

/-- The first owner. -/
theorem own0_val (w u : Nat) (hw : w < 2 ^ 64) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    BitVec.ofNat 64 w >>> 33 &&& (18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64) = BitVec.ofNat 64 (w / 2 ^ 33 % 2 ^ u) := by
  rw [shr_nat 33 hw]
  have e : 18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ u - 1) := by
    interval_cases u <;> decide
  rw [e, and_nat u (by omega) (by omega)]

/-! ### Blocks -/

/-- Registers with digest words, and the leaf of layer 1. -/
theorem dh_lf1 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 20 ∧ cyc ≤ 26 ∧ Steps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 20) ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pickLeaf 1 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 15 rfl (by decide) dhSymA dhIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp only [Result.obligs, dhSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp]; decide)
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 19 * 2 ^ 8 + dw a 0 / 2 ^ 18 % 2 ^ 8 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  rw [lwTot_eq.1] at hV1
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 7) 19#64 <<< 8 + (s.getMem 0x1040#64 >>> 18 &&& 255#64) := by
      rw [v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 7 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 19 (by omega) (by decide) (by decide),
      shl_nat 8 (by decide) (by omega), show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, and_nat 8 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4480#64 := by
    rw [v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4480 then 18 else 15) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4480) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1048#64 else 0x103c#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 18) ∧ RegsPreserved [.x7, .x16, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x16 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a - if dgV1 a < 4480 then 0 else 4480) ∧ 0 < B ∧ B < 7 ∧ pickLeaf 1 (dgV1 a) = A + (dgV1 a - if dgV1 a < 4480 then 0 else 4480) / B := by
    have hpk : pickLeaf 1 (dgV1 a) = if dgV1 a < 4480 then dgV1 a / 5 else 896 + (dgV1 a - 4480) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4480
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, e28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 15 3 rfl (by decide) dhSymA2 dhIndA2 rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 896, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 18 2 rfl (by decide) dhSymA3 dhIndA3 rfl rfl t2 p2
  replace r3 : RegsPreserved [.x16, .x28] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide), v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  · rw [r3 _ (by decide), r2 _ (by decide), v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  · rw [r3 _ (by decide), r2 _ (by decide), v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; exact w0
  · rw [r3 _ (by decide), r2 _ (by decide), v1]; simp only [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; exact w1
  · have e : t3.getReg .x16 = t2.getReg .x16 + rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e16, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add, hval]

/-- What the first part stores. -/
structure HeadAt (t : MachineState) (P : HTPos) (o : Nat) : Prop where
  pos : t.getMem 0x10e0#64 = BitVec.ofNat 64 P.nat
  leaf : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (P.leafAt l)
  own0 : t.getMem 0x1110#64 = BitVec.ofNat 64 o
  uLog : t.getMem 0x1118#64 = BitVec.ofNat 64 P.uLog

theorem leafAt_eq (P : HTPos) : P.leafAt 0 = P.lf0.val ∧ P.leafAt 1 = P.lf1.val ∧ P.leafAt 2 = P.lf2.val ∧ P.leafAt 3 = P.lf3.val := ⟨rfl, rfl, rfl, rfl⟩

/-- The stores of the first part, and the leaf bits. -/
theorem dh_store {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 20))
    (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pickLeaf 1 (dgV1 a))) (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, Steps image s 39 39 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 59) ∧ RegsPreserved [.x6, .x7, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 33 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dgRaw a / 2 ^ 39) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 33 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [HTPos.uLog, HTPos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have s1 := symRun_reloc dhSymB dhIndB (CodeAt.sub hc 20 28 (by decide)) s hpc (by
    simp only [Result.obligs, dhSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 20) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h16', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 33 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 39 + dw a 1 % 2 ^ 7 * 2 ^ 25) := by
    rw [← or_nat 25 (by decide) (by omega) (by omega), ← shr_nat 39 l0, ← and_nat 7 (by decide) l1, ← h14, ← h15]; rfl
  have rd : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x31), BitVec.ofNat 64 off⟩ dhSymB.res.st.mem = some (v, []) →
      (dhSymB.res.st.toState s q1).getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x31 _ h, h31, ← bv_ofNat_add]
  have H : HeadAt (dhSymB.res.st.toState s q1) (dgPos a) (dw a 0 / 2 ^ 33 % 2 ^ (dgPos a).uLog) := by
    refine ⟨(rd 0 rfl).trans ?_, fun l hl => ?_, (rd 48 rfl).trans e28, (rd 56 rfl).trans e7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← h16', ← h13, ← h12] at e
      rw [HTPos.nat, ← e]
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
  generalize dhSymB.res.st.toState s q1 = t1 at *
  have g5 := (r1 .x5 (by decide)).trans h5
  have g3 := (r1 .x3 (by decide)).trans hgp
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 48 11 rfl (by decide) dhSymC dhIndC rfl t1 p1 (by
    simp only [Result.obligs, dhSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  replace r2 : RegsPreserved [.x6, .x16, .x17, .x29, .x30] t1 t2 := r2 _ rfl
  have w2 : t1.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (m1 _ (by decide)).trans (hout_dw hout 2 (by decide))
  have w3 : t1.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (m1 _ (by decide)).trans (hout_dw hout 3 (by decide))
  refine ⟨t2, s1.trans s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval])), r1.trans r2 (by decide) (by decide), fun m hm => (m2 m).trans (m1 m hm),
    ⟨(m2 _).trans H.pos, fun l hl => (m2 _).trans (H.leaf l hl), (m2 _).trans H.own0, (m2 _).trans H.uLog⟩, ?_, (r2 _ (by decide)).trans e28, ?_, ?_, ?_⟩
  · have e : t2.getReg .x6 = t1.getReg .x6 ||| (t1.getMem (t1.getReg .x5 + 16#64) &&& 127#64) <<< 32 ||| (t1.getMem (t1.getReg .x5 + 24#64) &&& 127#64) <<< 39 := v2 _
    rw [e, g5, show t1.getMem (0x1040#64 + 24#64) = _ from w3, show t1.getMem (0x1040#64 + 16#64) = _ from w2, e6, show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl,
      and_nat 7 (by decide) l2, or_nat 32 (by decide) (by omega) (by omega), and_nat 7 (by decide) l3,
      or_nat 39 (by decide) (by omega) (by omega)]
    congr 1; omega
  · rw [v2]; simp only [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g3]; rfl
  · rw [v2]; simp only [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g3]; rfl
  · rw [v2]; simp only [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g3]; rfl

end ShrincsGolfCandidate.S2769.Machine.Dig
