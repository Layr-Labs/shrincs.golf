import ShrincsGolfCandidate.Match.Machine.DigLoops

/-! # Lane D, part 6: `decode_hmsg_fields` as a whole -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_decode_hmsg_fields
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

private def dfA : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 77).take 17
private def dfB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 94).take 2
private def dfC : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 96).take 3
private def dfD : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 104).take 2
shrincs_block dfSymA := symRun {} dfA 0x1000#64 50
shrincs_block dfSymB := symRun {} dfB 0x1000#64 50
shrincs_block dfSymC := symRun {} dfC 0x1000#64 50
shrincs_block dfSymD := symRun {} dfD 0x1000#64 50
private theorem dfIndA : allPcIndep dfA = true := rfl
private theorem dfIndB : allPcIndep dfB = true := rfl
private theorem dfIndC : allPcIndep dfC = true := rfl
private theorem dfIndD : allPcIndep dfD = true := rfl

/-- Last leaf and owner, and the word numbers of rounds 0, 1 and 14. -/
theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 77)) (W F : Nat) (hW : W < 2 ^ 64)
    (hF : F = W / 2 ^ 7) (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, Steps image s 17 35 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 94) ∧ RegsPreserved [.x6, .x7, .x16, .x28] s t ∧ t.getReg .x16 = 0x1510#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧ t.getMem 0x1500#64 = BitVec.ofNat 64 (F / 323 % 173) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (F / 323 / 173 % 167) ∧ t.getMem 0x1570#64 = BitVec.ofNat 64 (F / 323 / 173 / 167 % 143) ∧
      MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s t := by
  have s1 := symRun_reloc dfSymA dfIndA (CodeAt.sub hc 77 17 (by decide)) s hpc (by
    simp only [Result.obligs, dfSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfSymA.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 77) - 0x1000#64) = q1 at *
  have rd : ∀ (off : Word) {v : E}, readMem {} ⟨some (.reg .x16), off⟩ dfSymA.res.st.mem = some (v, []) → (dfSymA.res.st.toState s q1).getMem (0x1470#64 + off) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x16 _ h, h16]
  have e0 : s.getReg .x15 >>> 7 = BitVec.ofNat 64 F := by rw [h15, shr_nat 7 hW, hF]
  have e1 : rv64_divu (s.getReg .x15 >>> 7) 323#64 = BitVec.ofNat 64 (F / 323) := by rw [e0]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have e2 : rv64_divu (rv64_divu (s.getReg .x15 >>> 7) 323#64) 173#64 = BitVec.ofNat 64 (F / 323 / 173) := by rw [e1]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have e3 : rv64_divu (rv64_divu (rv64_divu (s.getReg .x15 >>> 7) 323#64) 173#64) 167#64 = BitVec.ofNat 64 (F / 323 / 173 / 167) := by
    rw [e2]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have g1 : rv64_remu (rv64_divu (s.getReg .x15 >>> 7) 323#64) 173#64 = BitVec.ofNat 64 (F / 323 % 173) := by rw [e1]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  have g2 : rv64_remu (rv64_divu (rv64_divu (s.getReg .x15 >>> 7) 323#64) 173#64) 167#64 = BitVec.ofNat 64 (F / 323 / 173 % 167) := by
    rw [e2]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  have g3 : rv64_remu (rv64_divu (rv64_divu (rv64_divu (s.getReg .x15 >>> 7) 323#64) 173#64) 167#64) 143#64 = BitVec.ofNat 64 (F / 323 / 173 / 167 % 143) := by
    rw [e3]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA.res, E.eval])), SymState.regsPreserved rfl s _, ?_, rd 0#64 rfl, rd 128#64 rfl, (rd 144#64 rfl).trans g1, (rd 152#64 rfl).trans g2,
    (rd 256#64 rfl).trans g3, ?_⟩
  · simp only [SymState.toState_getReg, dfSymA.res, RegFile.get, E.eval, BinOp.eval, h16, BitVec.reduceAdd]
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only at h1 h2 h3
    simp only [dfSymA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne

/-- The word numbers of rounds 2 to 13, and the return. -/
theorem df_words {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 94)) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h16 : s.getReg .x16 = 0x1510#64) :
    ∃ t, Steps image s 73 145 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x7, .x16, .x28, .x29, .x30] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (dgF2 a / 47 ^ j % 47)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (dgF3 a / 47 ^ j % 47)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  obtain ⟨-, f2, f3, -⟩ := dg_fields a
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  -- setup: t4 = 0x1050, t2 = 47
  obtain ⟨t0, s0, v0, p0, r0, m0⟩ := plain_block hc 94 2 rfl (by decide) dfSymB dfIndB rfl rfl s hpc
  replace r0 : RegsPreserved [.x7, .x29] s t0 := r0 _ rfl
  have p0' : t0.pc = p + BitVec.ofNat 64 (4 * 96) := p0.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))
  have g5_0 : t0.getReg .x5 = 0x1040#64 := (r0 .x5 (by decide)).trans h5
  have g16_0 : t0.getReg .x16 = 0x1510#64 := (r0 .x16 (by decide)).trans h16
  have g29_0 : t0.getReg .x29 = 0x1050#64 := by rw [v0]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h5]; rfl
  have g7_0 : t0.getReg .x7 = 47#64 := v0 _
  -- pass 1: word 2 (t0 = 0x1040, loads 16(t0) = 0x1050)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 96 3 rfl (by decide) dfSymC dfIndC rfl t0 p0' (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5_0]; decide)
  replace r1 : RegsPreserved [.x6, .x30] t0 t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    have e : t1.getReg .x6 = t0.getMem (t0.getReg .x5 + 16#64) >>> 7 := v1 _
    rw [e, g5_0, m0, show s.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 7 l2, f2]
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    have e : t1.getReg .x30 = t0.getReg .x16 + 48#64 := v1 _
    rw [e, g16_0]; rfl
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop (rk_code hc) 0x1540 (by decide) 5 0x1510 _ rfl rfl (by rw [f2]; omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymC.res, E.eval])))
    ((r1 _ (by decide)).trans g16_0) e30 ((r1 _ (by decide)).trans g7_0) e6
  rw [BitVec.add_assoc] at p2
  have g5_2 : t2.getReg .x5 = 0x1040#64 := by rw [r2 .x5 (by decide), r1 .x5 (by decide), g5_0]
  have g29_2 : t2.getReg .x29 = 0x1050#64 := by rw [r2 .x29 (by decide), r1 .x29 (by decide), g29_0]
  have g7_2 : t2.getReg .x7 = 47#64 := by rw [r2 .x7 (by decide), r1 .x7 (by decide), g7_0]
  -- outer step 1: t0 := 0x1048 < 0x1050, branches back to 96
  obtain ⟨t2b, s2b, v2b, p2b, r2b, m2b⟩ := plain_block hc 104 2 rfl (by decide) dfSymD dfIndD rfl rfl t2 p2
  replace r2b : RegsPreserved [.x5] t2 t2b := r2b _ rfl
  have p2b' : t2b.pc = p + BitVec.ofNat 64 (4 * 96) := by
    rw [p2b]; simp only [dfSymD.res, E.eval, BinOp.eval, CmpOp.eval, g5_2, g29_2]; exact bv_reloc_off p _ _ _ (by decide)
  have g5_2b : t2b.getReg .x5 = 0x1048#64 := by rw [v2b]; simp only [dfSymD.res, RegFile.get, E.eval, BinOp.eval, g5_2]; rfl
  have g29_2b : t2b.getReg .x29 = 0x1050#64 := (r2b .x29 (by decide)).trans g29_2
  have g16_2b : t2b.getReg .x16 = 0x1540#64 := (r2b .x16 (by decide)).trans e16
  have g7_2b : t2b.getReg .x7 = 47#64 := (r2b .x7 (by decide)).trans g7_2
  -- pass 2: word 3 (t0 = 0x1048, loads 16(t0) = 0x1058)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 96 3 rfl (by decide) dfSymC dfIndC rfl t2b p2b' (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5_2b]; decide)
  replace r3 : RegsPreserved [.x6, .x30] t2b t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    have e : t3.getReg .x6 = t2b.getMem (t2b.getReg .x5 + 16#64) >>> 7 := v3 _
    rw [e, g5_2b, m2b, m2 _ (by decide), m1, m0, show s.getMem (0x1048#64 + 16#64) = _ from hout_dw hout 3 (by decide), shr_nat 7 l3, f3]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2b.getReg .x16 + 48#64 := v3 _
    rw [e, g16_2b]; rfl
  obtain ⟨t4, s4, p4, r4, -, w4, m4⟩ := rk_loop (rk_code hc) 0x1570 (by decide) 5 0x1540 _ rfl rfl (by rw [f3]; omega) t3 (p3.trans (bv_reloc_off p _ _ _ (by simp [dfSymC.res, E.eval])))
    ((r3 _ (by decide)).trans g16_2b) f30 ((r3 _ (by decide)).trans g7_2b) f6
  rw [BitVec.add_assoc] at p4
  have g5_4 : t4.getReg .x5 = 0x1048#64 := by rw [r4 .x5 (by decide), r3 .x5 (by decide), g5_2b]
  have g29_4 : t4.getReg .x29 = 0x1050#64 := by rw [r4 .x29 (by decide), r3 .x29 (by decide), g29_2b]
  -- outer step 2: t0 := 0x1050 = 0x1050, falls through to 106 (ret)
  obtain ⟨t5, s5, _, p5, r5, m5⟩ := plain_block hc 104 2 rfl (by decide) dfSymD dfIndD rfl rfl t4 p4
  replace r5 : RegsPreserved [.x5] t4 t5 := r5 _ rfl
  have p5' : t5.pc = p + BitVec.ofNat 64 (4 * 106) := by
    rw [p5]; simp only [dfSymD.res, E.eval, BinOp.eval, CmpOp.eval, g5_4, g29_4]; exact bv_reloc_off p _ _ _ (by decide)
  have r05 : RegsPreserved [.x5, .x6, .x7, .x16, .x28, .x29, .x30] s t5 :=
    (((((r0.trans r1 (c := [.x5, .x6, .x7, .x16, .x28, .x29, .x30]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans r2b
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((((s0.trans s1).trans s2).trans s2b).trans s3).trans s4).trans s5).trans (Steps.of_ret hc 106 rfl t5 p5')).of_eq rfl rfl,
    ?_, fun r h => MachineState.getReg_setPC.trans (r05 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r05 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans ((m3 _).trans (m2b _)))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans ((m3 m).trans (m2b m))).trans ((m2 m fun r hr => ?_).trans ((m1 m).trans (m0 m)))) <;>
      (rw [List.mem_singleton.1 hr]; simp only; omega)

theorem owner_lt (U : Nat) (hU : U ≤ 512) (hU0 : 0 < U) (c : Choice) : ∀ r, owner U c r < 512
  | 0 => lt_of_lt_of_le (Nat.mod_lt _ hU0) hU
  | r + 1 => by rw [owner]; split_ifs; exacts [Nat.mod_lt _ (by decide), by decide]

/-- Word numbers of a digest. -/
theorem wd_val (a : BitVec 256) : dgWord a 0 = dgF1 a / 323 ∧ dgWord a 1 = dgF1 a / 323 / 173 ∧ dgWord a 14 = dgF1 a / 323 / 173 / 167 ∧
    (∀ j < 6, dgWord a (2 + j) = dgF2 a / 47 ^ j) ∧ ∀ j < 6, dgWord a (8 + j) = dgF3 a / 47 ^ j := by
  refine ⟨rfl, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [Nat.div_div_eq_div_mul]; rfl
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  · rw [dgWord, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [dgWord, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s a) (hgd : decodeHMsg a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [decodeHMsg] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : dgRaw a < 2 ^ 85 := by omega
  have hu : (dgPos a).uLog ≤ 6 := by simp only [HTPos.uLog, HTPos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold HTPos.U; positivity⟩
  -- owners
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 33 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 33 = dw a 0 / 2 ^ 33 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 25) := by omega
    change dgRaw a / 2 ^ 33 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + dgRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1 hc s hpc hgp a hout
  have hout1 : HoutAt t1 a := fun i hi => (m1 _).trans (hout i hi)
  obtain ⟨t2, s2, p2, r2, m2, H2, e6, e28, e16, e17, e30⟩ := dh_store hc t1 p1 ((r1 .x3 (by decide)).trans hgp) a hout1 g5 g31 g14 g15 g16 ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop hc (dgRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, e6, by rw [e28, hO0], e17, fun _ => e30, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  obtain ⟨t4, s4, p4, r4, h16, w14, o14, k0, k1', k14, m4⟩ := df_mid hc t3 p3 (dw a 1) (dgF1 a) l1 f1 I3.x16 (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hc t4 p4 a hout4 (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) h16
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
  · rw [show ADDR_POS + BitVec.ofNat 64 (8 + 8 * l) = BitVec.ofNat 64 (0x10e8 + 8 * l) from (bv_ofNat_add _ _).trans (congrArg _ (by omega)), low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [show ADDR_LEAVES + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1400 + 8 * r) from bv_ofNat_add _ _, show (dgChoice a).leaf r = dgRaw a / 2 ^ leafBit r % 2 ^ roundL r from dif_pos hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 83 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [show ADDR_OWNERS + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1480 + 8 * r) from bv_ofNat_add _ _, GoodDigest.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    rw [show ADDR_BGS_RK + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1500 + 8 * r) from bv_ofNat_add _ _]
    change _ = BitVec.ofNat 64 (dgWord a r % roundN r)
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [q0]; exact (hi 0x1500#64 (by decide)).trans k0
    · rw [q1]; exact (hi 0x1508#64 (by decide)).trans k1'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [q2 j (by omega), show roundN (2 + j) = 47 by unfold roundN; split_ifs <;> omega, ← w5 j (by omega)]; congr 2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [q3 j (by omega), show roundN (8 + j) = 47 by unfold roundN; split_ifs <;> omega, ← w6 j (by omega)]; congr 2; omega
    · rw [q14]; exact (hi 0x1570#64 (by decide)).trans k14

end ShrincsGolfCandidate.S2769.Machine.Dig
