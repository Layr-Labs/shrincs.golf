-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, R-f2: the decoder's `finishCode` and `ranksHead` move from the image end to 0x2624 (plan: unit K5)): words 50/81 of the decoder and finishCode's exit re-encoded; the lemmas use the offsets 0xffffffffffffdecc#64 / 0xffffffffffffdee8#64 from the decoder base.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): `ranksHead` (rank words 0..8 and a jump to 0x31dc), `jalr_hop`; `rk_turn`/`rk_loop` take the loop words alone; `df_words` runs the moved words; the decoder takes 271/355.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.CodeWDigB

namespace ShrincsGolfCandidate.CodeW.Dig.M.Linked

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)

set_option maxRecDepth 8000

def CODE_check_hmsg_sg : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x01000337#32, 0xc7030313#32, 0x0082b703#32, 0x01a75713#32, 0x00033383#32, 0x0a777263#32, 0x0102b783#32, 0x0097d793#32,
  0x00833383#32, 0x0877fa63#32, 0x0182b803#32, 0x03833383#32, 0x08787463#32, 0x01033383#32, 0x02775e33#32, 0x02033383#32, 0x027e0e33#32, 0x01833383#32,
  0x02785eb3#32, 0x01de0e33#32, 0x02833383#32, 0x067e7263#32, 0x03033383#32, 0x027e75b3#32, 0x0002bf03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32,
  0x02775e33#32, 0x08700393#32, 0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x00000613#32,
  0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x13800613#32, 0x027e5e33#32, 0x01c60633#32, 0x00100513#32, 0x00008067#32, 0x00000513#32, 0x00008067#32]

shrincs_block ckSgSymA := symRun {} (CODE_check_hmsg_sg.take 8) 0x1000#64 30
shrincs_block ckSgSymB := symRun {} ((CODE_check_hmsg_sg.drop 8).take 4) 0x1000#64 30
shrincs_block ckSgSymC := symRun {} ((CODE_check_hmsg_sg.drop 12).take 3) 0x1000#64 30

theorem checkHmsg_run_sg {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg_sg) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 72 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match dec ok60 a with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 24 → cyc ≤ 33 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 48) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 72 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match dec ok60 a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 48 1 rfl (by decide) ckSymH rfl rfl rfl t pt
    replace r1 : RegsPreserved [.x10] t t1 := r1 _ rfl
    replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 49) := p1.trans (bv_reloc_off p _ _ _ (by simp [ckSymH.res, E.eval]))
    have r2 : RegsPreserved leafClob s t1 := rt.trans r1 (fun _ h => h) (by decide)
    refine ⟨_, _, _, by simp only [ckSymH.res]; omega, by simp only [ckSymH.res]; omega, (st.trans s1).trans (Steps.of_ret hc 49 rfl t1 p1),
      ⟨?_, fun r h => MachineState.getReg_setPC.trans (r2 r h), fun m _ => (m1 m).trans (mt m)⟩, ?_⟩
    · change t1.getReg .x1 &&& ~~~1#64 = _; rw [r2 _ (by decide)]
    · rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact MachineState.getReg_setPC.trans (v1 _)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 8 rfl (by decide) ckSgSymA rfl rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp [Result.obligs, ckSgSymA.res, Oblig.all])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := v1 _
  have g6 : t1.getReg .x6 = 0xfffc70#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 8 else 48) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10c0#64 else 0x1020#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 8 4 rfl (by decide) ckSgSymB rfl rfl t1 p1' (by
    simp only [Result.obligs, ckSgSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 9 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSgSymB.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSgSymB.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 12 else 48) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x10a0#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  replace g5 := (r2 .x5 (by decide)).trans g5
  replace g6 := (r2 .x6 (by decide)).trans g6
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 12 3 rfl (by decide) ckSgSymC rfl rfl t2 p2' (by
    simp only [Result.obligs, ckSgSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, Nat.pow_zero, Nat.div_one, ← hout_dw hout 3 (by decide), ← m02]
    simp only [ckSgSymC.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSgSymC.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 15 else 48) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1090#64 else 0x100c#64) + (p + BitVec.ofNat 64 (4 * 12) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  replace g5 := (r3 .x5 (by decide)).trans g5
  replace g6 := (r3 .x6 (by decide)).trans g6
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h3 (Nat.mul_le_mul_right _ (by decide)))
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 15 9 rfl (by decide) ckSymD rfl rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 24 else 48) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1084#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  have h5' := (r4 _ (by decide)).trans g5
  have h6' := (r4 _ (by decide)).trans g6
  have h14' := (r4 _ (by decide)).trans e14
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hc 24 17 rfl (by decide) ckSymE rfl rfl t4 p4' (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5', h6']; decide)
  replace r5 : RegsPreserved leafClob t4 t5 := r5 _ rfl
  have l0 := dw_lt a 0
  have w0 := (m04 _).trans (hout_dw hout 0 (by decide))
  have e11 : t5.getReg .x11 = BitVec.ofNat 64 (dgGate a % HMSG_T) := by
    rw [v5]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h6', e28, BitVec.reduceAdd]
    rw [m04, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t5.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v5]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h5']
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_); obtain ⟨-, -, -, fr⟩ := dg_fields a; omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; obtain ⟨-, -, -, fr⟩ := dg_fields a; omega
  have hV3 := dgV3_lt a
  have e28_expr : rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14', h5', w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
      rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega),
      show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega),
      bv_ofNat_add, hV]
  have f28 : t5.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v5 _).trans e28_expr
  have p5' : t5.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 44 else 41) := by
    have e : (rv64_remu (rv64_divu (t4.getReg .x14) 39#64) 135#64 <<< 4 + (t4.getMem (t4.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28_expr]; exact bv_ult_nat (by omega) (by decide)
    rw [p5]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm5 : ∀ m, t5.getMem m = s.getMem m := fun m => (m5 m).trans (m04 m)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (fun _ h => h)
  obtain ⟨t6, n6, hn6, s6, p6, r6, m6, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t6 n6, n6 ≤ 3 ∧ Steps image t5 n6 n6 t6 ∧ t6.pc = p + BitVec.ofNat 64 (4 * 44) ∧ RegsPreserved [.x7, .x12, .x28] t5 t6 ∧
      (∀ m, t6.getMem m = t5.getMem m) ∧ ∃ A B, t6.getReg .x7 = BitVec.ofNat 64 B ∧ t6.getReg .x12 = BitVec.ofNat 64 A ∧
        t6.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p5'; simp only [if_pos h]
      exact ⟨t5, 0, by omega, Steps.refl _, p5', fun _ _ => rfl, fun _ => rfl, 0, 5, v5 _, v5 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p5'; simp only [if_neg h]
      obtain ⟨t6, s6, v6, p6, r6, m6⟩ := plain_block hc 41 3 rfl (by decide) ckSymF rfl rfl rfl t5 p5'
      refine ⟨t6, 3, le_rfl, s6, p6.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r6 _ rfl, m6, 312, 6, v6 _, v6 _, ?_, by decide, by decide, rfl⟩
      have e29 : t5.getReg .x29 = BitVec.ofNat 64 1560 := v5 _
      rw [v6]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t7, s7, v7, p7, r7, m7⟩ := plain_block hc 44 3 rfl (by decide) ckSymG rfl rfl rfl t6 p6
  replace r7 : RegsPreserved [.x10, .x12, .x28] t6 t7 := r7 _ rfl
  replace p7 : t7.pc = p + BitVec.ofNat 64 (4 * 47) := p7.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r07 : RegsPreserved leafClob s t7 := (r05.trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  have fin11 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x11 = BitVec.ofNat 64 (dgGate a % HMSG_T) := by
    rw [MachineState.getReg_setPC, r7 _ (by decide), r6 _ (by decide), e11]
  have fin12 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) := by
    rw [MachineState.getReg_setPC, v7, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  have fin13 : (t7.setPC (t7.getReg .x1 &&& ~~~1#64)).getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [MachineState.getReg_setPC, r7 _ (by decide), r6 _ (by decide), e13]
  refine ⟨_, _, _, ?_, ?_, s04.trans (((s5.trans s6).trans s7).trans (Steps.of_ret hc 47 rfl t7 p7)),
    ⟨?_, fun r h => MachineState.getReg_setPC.trans (r07 r h), fun m _ => ?_⟩, ?_⟩
  · simp only [ckSgSymA.res, ckSgSymB.res, ckSgSymC.res, ckSymD.res, ckSymE.res, ckSymG.res]; omega
  · simp only [ckSgSymA.res, ckSgSymB.res, ckSgSymC.res, ckSymD.res, ckSymE.res, ckSymG.res]; omega
  · change t7.getReg .x1 &&& ~~~1#64 = _; rw [r07 _ (by decide)]
  · exact (m7 m).trans ((m6 m).trans (hm5 m))
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]
    exact ⟨MachineState.getReg_setPC.trans (v7 _), fin11, fin12, fin13⟩

def CODE_decode_hmsg_fields : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0a028f93#32, 0x0002b703#32, 0x0082b783#32, 0x01a7d313#32, 0x02700393#32, 0x02737e33#32, 0x007e1e13#32, 0x01275e93#32,
  0x07fefe93#32, 0x01de0e33#32, 0x00001eb7#32, 0x2c0e8e93#32, 0x00500393#32, 0x00000813#32, 0x01de6863#32, 0x41de0e33#32, 0x00600393#32, 0x3c000813#32,
  0x027e5e33#32, 0x01c80833#32, 0x1ff77393#32, 0x007fb423#32, 0x010fb823#32, 0x00dfbc23#32, 0x02cfb023#32, 0x00981e13#32, 0x01c3e3b3#32, 0x01369e13#32,
  0x01c3e3b3#32, 0x01c61e13#32, 0x01c3e3b3#32, 0x007fb023#32, 0x3c083393#32, 0x13863e13#32, 0x01c383b3#32, 0x00600e13#32, 0x407e03b3#32, 0x027fbc23#32,
  0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x03cfb823#32, 0x02375313#32, 0x02f79e93#32, 0x012ede93#32, 0x01d36333#32,
  0x8f8fe06f#32, 0x3c028813#32, 0x07080893#32, 0x01080f13#32, 0x00f37e93#32, 0x00435313#32, 0x01d83023#32, 0x09c83023#32, 0x004e1e13#32, 0x01de6e33#32,
  0x1ffe7e13#32, 0x00880813#32, 0xffe860e3#32, 0x00737e93#32, 0x00335313#32, 0x01d83023#32, 0x09c83023#32, 0x003e1e13#32, 0x01de6e33#32, 0x1ffe7e13#32,
  0x00880813#32, 0xff1860e3#32, 0x00683023#32, 0x09c83023#32, 0x8b4fe06f#32]

def finishCode : List (BitVec 32) := [
  0x0117de93#32, 0x1ffefe93#32, 0x4dd2b023#32, 0x0102be83#32, 0x1ffefe93#32, 0x4dd2b423#32, 0x6f50106f#32]

/-- Yukon R-s2 (idea: Yukon K5; layout survey: unit W): the signer's copy of `ranksCode` keeps words 0..8 and jumps
(`lui x28,0x3; jalr x0,0x180(x28)`) to words 9..20, which sit in the top program copy's spare words at 0x3180. -/
def ranksHead : List (BitVec 32) := ranksCode.take 9 ++ [0x00003e37#32, 0x180e0067#32]

/-- Yukon R-s2: the jump into the moved rank words (x28 = 0x3000). -/
theorem jalr_hop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x180e0067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) (h28 : s.getReg .x28 = 0x3000#64) :
    Steps image s 1 1 (s.setPC 0x3180#64) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x28 0x180#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x28 0x180#12)) = some (s.setPC 0x3180#64) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12, h28]
  exact Steps.step hf hs (Steps.refl _)

private def dhA : List (BitVec 32) := CODE_decode_hmsg_fields.take 17
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 17).take 3
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 20).take 2
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 22).take 28

private def dhC := (CODE_decode_hmsg_fields.drop 50).take 1
private def dhD := (CODE_decode_hmsg_fields.drop 51).take 3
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
    (hf : CodeAt image (p + 0xffffffffffffe1c0#64) finishCode) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 50)) (a : BitVec 256)
    (h5 : s.getReg .x5 = 0x1040#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (hw : s.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2)) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = p + BitVec.ofNat 64 (4*54) ∧
      RegsPreserved [.x16,.x17,.x29,.x30] s t ∧ MemEqOutside [(0x1500,0x1510)] s t ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨x, sx, _, px, rx, mx⟩ := plain_block hc 50 1 rfl (by decide) dhSymC dhIndC rfl rfl s hpc
  replace rx : RegsPreserved [] s x := rx _ rfl
  have hp : x.pc = p + 0xffffffffffffe1c0#64 := px.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval]))
  have g5 := (rx .x5 (by decide)).trans h5
  have g15 := (rx .x15 (by decide)).trans h15
  have sy := symRun_reloc finishSym finishInd hf x hp (by
    simp only [Result.obligs, finishSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  generalize hq : finishSym.res.pc.eval x + (p + 0xffffffffffffe1c0#64 - 0x1000#64) = q at *
  have py : (finishSym.res.st.toState x q).pc = p + BitVec.ofNat 64 (4*51) :=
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
  obtain ⟨t, st, vt, pt, rt, mt⟩ := plain_block hc 51 3 rfl (by decide) dhSymD rfl rfl rfl y py
  replace rt : RegsPreserved [.x16,.x17,.x30] y t := rt _ rfl
  have y5 := (ry .x5 (by decide)).trans g5
  refine ⟨_, (sx.trans sy).trans st, pt.trans (bv_reloc_off p _ _ _ (by simp [dhSymD.res, E.eval])),
    (rx.trans ry (c := [.x29]) (by decide) (by decide)).trans rt (by decide) (by decide),
    fun m h => (mt m).trans ((my m h).trans (mx m)), (mt _).trans k0, (mt _).trans k1, ?_, ?_, ?_⟩
  all_goals rw [vt]; simp [dhSymD.res, RegFile.get, E.eval, BinOp.eval, y5]

private def dl4 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 54).take 9
private def dl3 : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 63).take 9
shrincs_block dlSym4 := symRun {} dl4 0x1000#64 50
shrincs_block dlSym3 := symRun {} dl3 0x1000#64 50
private theorem dlInd4 : allPcIndep dl4 = true := rfl
private theorem dlInd3 : allPcIndep dl3 = true := rfl


theorem leaf_turn4 {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields) (r T o : Nat) (hr : r < 2) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 54)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 2 then 54 else 63) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 4) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 4 + T % 2 ^ 4) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 4) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym4 dlInd4 (CodeAt.sub hc 54 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym4.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 54) - 0x1000#64) = q1 at *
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
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 63)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 63 else 72) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 3) ∧ t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 3 + T % 2 ^ 3) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 3) ∧ t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_reloc dlSym3 dlInd3 (CodeAt.sub hc 63 9 (by decide)) s hpc (by
    simp only [Result.obligs, dlSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]
    refine ⟨?_, ?_⟩ <;> lane_acc)
  generalize hq1 : dlSym3.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 63) - 0x1000#64) = q1 at *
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

def leafPc (r : Nat) : Nat := if r < 2 then 54 else if r < 14 then 63 else 72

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
      ∃ t, Steps image s (9 * n) (9 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 72) ∧ RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInv t X O 14 ∧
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

theorem rk_turn {image : Image} {p : Word} (hc : CodeAt image (p + BitVec.ofNat 64 (4 * 12)) (rkCut 12 5)) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 12))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps image s 5 11 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 12 else 17) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (T % 255) ∧ ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by

  have st := symRun_reloc rkSym rkInd hc s hpc (by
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

theorem rk_loop {image : Image} {p : Word} (hc : CodeAt image (p + BitVec.ofNat 64 (4 * 12)) (rkCut 12 5)) (Q : Nat) (hE : Q < 0x2000) :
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


private def dfA := (CODE_decode_hmsg_fields.drop 72).take 3
shrincs_block dfJump := symRun {} dfA 0x1000#64 3
private theorem dfInd : allPcIndep dfA = true := rfl
shrincs_block dfLast := symRun {} (rkCut 0 7) 0x1000#64 7
private theorem dfLastInd : allPcIndep (rkCut 0 7) = true := rfl

theorem df_mid {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hr : CodeAt image (p + 0xffffffffffffe1dc#64) ranksHead) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 72)) (W : Nat) (hW : W < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, Steps image s 10 16 t ∧ t.pc = p + 0xffffffffffffe1dc#64 + BitVec.ofNat 64 (4 * 7) ∧
      RegsPreserved [.x6,.x7,.x28] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (W / 2^26 / 5265 % 255) ∧
      MemEqOutside [(0x1470,0x1478), (0x14f0,0x14f8), (0x1570,0x1578)] s t := by
  have s1 := symRun_reloc dfJump dfInd (CodeAt.sub hc 72 3 (by decide)) s hpc (by
    simp only [Result.obligs, dfJump.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfJump.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 72) - 0x1000#64) = q1 at *
  have p1 : (dfJump.res.st.toState s q1).pc = p + 0xffffffffffffe1dc#64 := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfJump.res, E.eval]))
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
  generalize hq : dfLast.res.pc.eval x + (p + 0xffffffffffffe1dc#64 + BitVec.ofNat 64 (4*0) - 0x1000#64) = q at *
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

/-- Yukon R-s2: words 7..9 of the head (`addi`, `ld`, `lui x28`), then `jalr` to 0x3180, then moved words 9..11. -/
private def hdB := (ranksHead.drop 7).take 3
private def mvB := (ranksCode.drop 9).take 3
shrincs_block dfSymB := symRun {} hdB 0x1000#64 3
shrincs_block dfSymB2 := symRun {} mvB 0x1000#64 3
shrincs_block dfSymC := symRun {} (rkCut 17 3) 0x1000#64 3
private theorem dfIndB : allPcIndep hdB = true := rfl
private theorem dfIndB2 : allPcIndep mvB = true := rfl
private theorem dfIndC : allPcIndep (rkCut 17 3) = true := rfl

theorem df_words {image : Image} {p : Word} (hc : CodeAt image p ranksHead) (hm : CodeAt image 0x3180#64 (ranksCode.drop 9))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 7)) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, Steps image s 74 146 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (dw a 2 / 2^9 / 255 ^ j % 255)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (dw a 3 / 255 ^ j % 255)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hl : CodeAt image (0x315c#64 + BitVec.ofNat 64 (4 * 12)) (rkCut 12 5) := CodeAt.sub hm 3 5 (by decide)
  obtain ⟨t0, s0, v0, p0, r0, m0⟩ := read_block hc 7 3 rfl (by decide) dfSymB dfIndB rfl s hpc (by
    simp only [Result.obligs, dfSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  replace r0 : RegsPreserved [.x6, .x16, .x28] s t0 := r0 _ rfl
  have p0' : t0.pc = p + BitVec.ofNat 64 (4 * 10) := p0.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))
  have j0 := jalr_hop hc 10 rfl t0 p0' (by
    rw [v0 .x28]; simp only [dfSymB.res, RegFile.get, E.eval])
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hm 0 3 rfl (by decide) dfSymB2 dfIndB2 rfl (t0.setPC 0x3180#64) rfl (by
    simp only [Result.obligs, dfSymB2.res, Oblig.all])
  replace r1 : RegsPreserved [.x6, .x30, .x31] (t0.setPC 0x3180#64) t1 := r1 _ rfl
  have s1 := (s0.trans j0).trans s1
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (MachineState.getMem_setPC.trans (m0 m))
  have k16 : t0.getReg .x16 = 0x1510#64 := by
    have e : t0.getReg .x16 = s.getReg .x16 + 160#64 := v0 _
    rw [e, h16]; rfl
  have r1' : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t1 := fun r hr =>
    (r1 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h|h|h <;> simp [h]))).trans
      (MachineState.getReg_setPC.trans (r0 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h|h|h <;> simp [h]))))
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dw a 2 / 2^9) := by
    have e : t1.getReg .x6 = (t0.setPC 0x3180#64).getReg .x6 >>> 9 := v1 _
    have e' : t0.getReg .x6 = s.getMem (s.getReg .x5 + 16#64) := v0 _
    rw [e, MachineState.getReg_setPC, e', h5, show s.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 9 l2]
  have e16a : t1.getReg .x16 = 0x1510#64 := (r1 .x16 (by decide)).trans (MachineState.getReg_setPC.trans k16)
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB2.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, k16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB2.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, k16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1' .x7 (by decide)).trans h7
  have p1' : t1.pc = 0x315c#64 + BitVec.ofNat 64 (4 * 12) := by
    rw [p1]; simp only [dfSymB2.res, E.eval]; decide
  have r1 := r1'
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hl 0x1540 (by decide) 5 0x1510 _ rfl rfl (by omega) t1 p1'
    e16a e30 e7 e6
  have g5 : t2.getReg .x5 = 0x1040#64 := (r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans h5)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hm 8 3 rfl (by decide) dfSymC dfIndC rfl t2 (p2.trans (by decide)) (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dw a 3) := by
    have e : t3.getReg .x6 = t2.getMem (t2.getReg .x5 + 24#64) := v3 _
    rw [e, g5, m2 _ (by decide), m1, show s.getMem (0x1040#64 + 24#64) = _ from hout_dw hout 3 (by decide)]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = 0x315c#64 + BitVec.ofNat 64 (4 * 12) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    decide
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hl 0x1570 (by decide) 5 0x1540 _ rfl rfl l3 t3 q3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) f6
  have k5 : t4.getReg .x5 = 0x1040#64 := (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans g5)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hm 8 3 rfl (by decide) dfSymC dfIndC rfl t4 (p4.trans (by decide)) (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k5]; decide)
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = 0x3180#64 + BitVec.ofNat 64 (4 * 11) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    decide
  have r15 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t5 := (((r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (Steps.of_ret hm 11 rfl t5 q5)).of_eq rfl rfl, ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)


theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hf : CodeAt image (p + 0xffffffffffffe1c0#64) finishCode) (hrk : CodeAt image (p + 0xffffffffffffe1dc#64) ranksHead)
    (hmv : CodeAt image 0x3180#64 (ranksCode.drop 9))
    (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 271 ∧ cyc ≤ 355 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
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
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hrk hmv t4 p4 a hout4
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

end ShrincsGolfCandidate.CodeW.Dig.M.Linked
