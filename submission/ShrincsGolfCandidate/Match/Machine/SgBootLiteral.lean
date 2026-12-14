import ShrincsGolfCandidate.Match.Machine.SgBootCodes

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : SgBitSt} {imm : Word}
    (hidx : idx < SG_N_UOPS) (hl6_pc : hl6.pc = SG_PV 77) (hl6_blob : SgBlobAt hl6) (hl6_bs : SgBitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14))
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hl6_s0 : hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = 0xfd6f78#64)
    (himm_call : (do
        let (sym, st) ← sgHuffDec sgTImm st4
        let (imm0, st) ←
          if 128 < sym ∧ sym < 161 then do
            let (raw, st) ← sgReadBits (sym - 128) st
            some (sgSextNat raw (sym - 128), st)
          else if sym = 128 then none
          else some ((BitVec.ofNat 8 sym).signExtend 64, st)
        some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)) = some (imm, st5)) :
    ∃ h82 k82, k82 ≤ 605 ∧ Steps emuSignImage hl6 k82 k82 h82 ∧
      h82.pc = SG_PV 89 ∧ h82.getReg .x10 = imm ∧
      h82.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      h82.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h82.getReg .x9 = 0xfd6f78#64 ∧
      SgBitStAt h82 st5 ∧ (∀ a, h82.getMem a = hl6.getMem a) := by
  cases him : sgHuffDec sgTImm st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have hsym_ne128 : sym ≠ 128 := by
      unfold sgHuffDec at him
      obtain ⟨b, hb, rfl⟩ := sgHuffDecAux_mem_syms _ _ _ _ _ _ _ him
      exact sgTImm_no_128 b hb
    have st_imc := sgVmBlk b_sg_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_sg_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : SgBitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, him2_a0, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false SG_OFF_T_IMM 39 (by rw [vmSgData_len]; decide) (by decide)
        sumBytes_tImm (by intro h; cases h) (predValid (s := him1) hidx hl6_s0) (retpc := SG_PV 79) (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at him2_a0
    have st_chk := sgVmBlk b_sg_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_sg_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc imm0, ksc ≤ 596 ∧ Steps emuSignImage hl6 ksc ksc hsc ∧
          hsc.pc = SG_PV 86 ∧ hsc.getReg .x10 = imm0 ∧
          imm = imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64) ∧
          hsc.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14) ∧
          hsc.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
          hsc.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = 0xfd6f78#64 ∧
          SgBitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      by_cases hwide : 128 < sym ∧ sym < 161
      · rw [if_pos hwide] at himm_call
        cases hrb : sgReadBits (sym - 128) st' with
        | none => rw [hrb] at himm_call; cases himm_call
        | some prb =>
          rcases prb with ⟨raw, st''⟩
          rw [hrb] at himm_call
          simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
          obtain ⟨himm_eq, rfl⟩ := himm_call
          have him3_pc : him3.pc = SG_PV 81 := by
            simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval, him2_a0]
            rw [imm_wide_branch_all sym hsym_lt, decide_eq_false (by omega)]; decide
          have him3_a0 : him3.getReg .x10 = (BitVec.ofNat 8 sym).signExtend 64 := him2_a0
          have st_irbc := sgVmBlk b_sg_lit_imm_rb (by decide) him3 him3_pc trivial
          set him4 := b_sg_lit_imm_rb.res.toState him3
          have him4_a0 : him4.getReg .x10 = BitVec.ofNat 64 (sym - 128) := by
            change him3.getReg .x10 + 128#64 = _
            rw [him3_a0]; exact imm_add128_eq sym (by omega) (by omega)
          have him4_x16 : him4.getReg .x16 = 0#64 - BitVec.ofNat 64 (sym - 128) := by
            change 0#64 - (him3.getReg .x10 + 128#64) = _
            rw [him3_a0, imm_add128_eq sym (by omega) (by omega)]
          have him4_bs : SgBitStAt him4 st' :=
            { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
              s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4, a2 := him2_bs.a2 }
          obtain ⟨him5, krb, hkrb, st_irb, him5_pc, him5_a1, _, him5_bs, him5_boot, him5_mem⟩ :=
            step_read_bits (retpc := SG_PV 84) (by omega) (hl6_blob.of_mem_eq (h' := him4) him2_mem) him4_bs hrb rfl him4_a0 rfl (by decide)
          have st_sext := sgVmBlk b_sg_lit_imm_sext (by decide) him5 him5_pc trivial
          set him6 := b_sg_lit_imm_sext.res.toState him5
          have him6_a0 : him6.getReg .x10 = sgSextNat raw (sym - 128) := by
            change ((him5.getReg .x11 <<< ((him5.getReg .x16).toNat % 64)).sshiftRight ((him5.getReg .x16).toNat % 64)) = _
            rw [him5_a1, him5_boot.2.2.2.1.trans him4_x16, sub_zero_neg_mod64 (sym - 128) (by omega) (by omega)]; rfl
          exact ⟨him6, 2 + kimd + 2 + 3 + krb + 2, sgSextNat raw (sym - 128), by omega,
            Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_irb).trans st_sext)
              (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_rb.res, b_sg_lit_imm_sext.res])
              (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res, b_sg_lit_imm_rb.res, b_sg_lit_imm_sext.res]),
            rfl, him6_a0, himm_eq.symm,
            him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s8),
            him5_boot.1.trans (him2_boot.1.trans hl6_sp),
            him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
            him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
            { posLe := him5_bs.posLe, bsEq := him5_bs.bsEq, bufLt := him5_bs.bufLt, remLe := him5_bs.remLe,
              s2 := him5_bs.s2, s3 := him5_bs.s3, s4 := him5_bs.s4, a2 := him5_bs.a2 },
            fun a => (him5_mem a).trans (him2_mem a)⟩
      · rw [if_neg hwide, if_neg hsym_ne128] at himm_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨himm_eq, rfl⟩ := himm_call
        have him3_pc : him3.pc = SG_PV 86 := by
          simp only [him3, Result.toState_pc, b_sg_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval, him2_a0]
          rw [imm_wide_branch_all sym hsym_lt, decide_eq_true (by omega)]; decide
        exact ⟨him3, 2 + kimd + 2, (BitVec.ofNat 8 sym).signExtend 64, by omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res])
            (by dsimp only [b_sg_lit_imm_call.res, b_sg_lit_imm_chk.res]),
          him3_pc, him2_a0, himm_eq.symm,
          him2_boot.2.2.2.2.1.trans hl6_s8,
          him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0,
          him2_boot.2.2.1.trans hl6_s1,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4, a2 := him2_bs.a2 },
          him2_mem⟩
    obtain ⟨hsc, ksc, imm0, hksc, st_sc, hsc_pc, hsc_a0, himm_eq, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scale := sgVmBlk b_sg_lit_scale (by decide) hsc hsc_pc trivial
    set h82 := b_sg_lit_scale.res.toState hsc
    have h82_a0 : h82.getReg .x10 = imm := by
      change hsc.getReg .x10 <<<
        ((776#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64) = _
      rw [hsc_a0, hsc_s8, sg_imm_scale_shift_eq flB, himm_eq]
    exact ⟨h82, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_sg_lit_scale.res]) (by dsimp only [b_sg_lit_scale.res]),
      rfl, h82_a0, hsc_sp, hsc_s0, hsc_s1,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4, a2 := hsc_bs.a2 },
      hsc_mem⟩

private theorem step_boot_lit_m4 {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 : SgBitSt}
    {opB flB : Byte} {rd8 : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (h7_pc : h7.pc = SG_PV 55)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st1
      else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2)) :
    ∃ hm k_m rd_cur, k_m ≤ 175 ∧ Steps emuSignImage h7 k_m k_m hm ∧
      hm.pc = SG_PV 60 ∧ rd_cur < 256 ∧
      ((flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8) ∧
      ((flB.toNat &&& 16) = 0 → rd_cur = 0) ∧
      hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hm.getReg .x9 = 0xfd6f78#64 ∧
      hm.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧ hm.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 ∧
      SgBitStAt hm st2 ∧
      (∀ a, hm.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
        else h7.getMem a) := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  -- Step 1: store op byte at offset 0 and test bit 0 (SG_PV 55..40)
  have hobl_op : b_sg_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_sg_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hinv.s0, BitVec.add_zero]; exact ⟨hmod, hv0⟩
  have st_op := sgVmBlk b_sg_lit_op (by decide) h7 h7_pc hobl_op
  set hl1 := b_sg_lit_op.res.toState h7
  have hl1_mem : ∀ a, hl1.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)
      else h7.getMem a := by
    intro a
    simp only [hl1, Result.toState_getMem, b_sg_lit_op.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
      hinv.s0, h7_s9, BitVec.add_zero, hal0, hbo0, hcur_zero]
    have htr : (BitVec.ofNat 64 opB.toNat).truncate 8 = BitVec.ofNat 8 opB.toNat := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [htr]
  -- First handle rd decode (SG_PV 58..42 -> SG_PV 60)
  have hreach_m4 :
      ∃ hm k_m rd_cur, k_m ≤ 175 ∧ Steps emuSignImage h7 k_m k_m hm ∧
        hm.pc = SG_PV 60 ∧ rd_cur < 256 ∧
        ((flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8) ∧
        ((flB.toNat &&& 16) = 0 → rd_cur = 0) ∧
        hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hm.getReg .x9 = 0xfd6f78#64 ∧
        hm.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧ hm.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 ∧
        SgBitStAt hm st2 ∧
        (∀ a, hm.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
          else h7.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · rw [if_pos hf1] at hrd_call
      have hl1_pc : hl1.pc = SG_PV 58 := by
        simp only [hl1, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf1]; decide
      have st_rdc := sgVmBlk b_sg_lit_rd_call (by decide) hl1 hl1_pc trivial
      set hrc := b_sg_lit_rd_call.res.toState hl1
      have hrc_mem : ∀ a, hrc.getMem a = hl1.getMem a := fun _ => rfl
      have hrc_blob : SgBlobAt hrc := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hrc_mem, hl1_mem, if_neg hne])
      have hrc_bs : SgBitStAt hrc st1 :=
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
      obtain ⟨hrd_s, krd, hkrd, st_rdh, hrd_pc, hrd_a0, hrd_lt, hrd_bs, hrd_boot, hrd_mem⟩ :=
        step_huff_reg (retpc := SG_PV 59) hrc_blob hrc_bs
          (predValid (s := hrc) hlen hinv.s0) (predSlot (s := hrc) hinv hinv.s0
            (fun a hne => by rw [hrc_mem, hl1_mem, if_neg hne]))
          hrd_call rfl hinv.sp rfl (by decide)
      have hobl_rdst : b_sg_lit_rd_st.res.obligs hrd_s := by
        simp only [Result.obligs, b_sg_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hrd_boot.2.1.trans hinv.s0]; exact ⟨hmod, hv1⟩
      have st_rdst := sgVmBlk b_sg_lit_rd_st (by decide) hrd_s hrd_pc hobl_rdst
      set hm := b_sg_lit_rd_st.res.toState hrd_s
      refine ⟨hm, 3 + 1 + krd + 1, rd8, by omega,
        Steps.of_eq (((st_op.trans st_rdc).trans st_rdh).trans st_rdst) (by dsimp only [b_sg_lit_op.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]) (by dsimp only [b_sg_lit_op.res, b_sg_lit_rd_call.res, b_sg_lit_rd_st.res]),
        rfl, hrd_lt, fun _ => ⟨rfl, hrd_a0⟩, fun h => absurd h hf1,
        hrd_boot.1.trans hinv.sp, hrd_boot.2.1.trans hinv.s0, hrd_boot.2.2.1.trans hinv.s1,
        hrd_boot.2.2.2.2.1.trans h7_s8,
        hrd_boot.2.2.2.2.2.trans (by change h7.getReg .x24 &&& 16#64 = _; rw [h7_s8]),
        { posLe := hrd_bs.posLe, bsEq := hrd_bs.bsEq, bufLt := hrd_bs.bufLt, remLe := hrd_bs.remLe,
          s2 := hrd_bs.s2, s3 := hrd_bs.s3, s4 := hrd_bs.s4, a2 := hrd_bs.a2 },
        fun a => ?_⟩
      simp only [hm, Result.toState_getMem, b_sg_lit_rd_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hrd_boot.2.1.trans hinv.s0, hal1, hbo1, hrd_a0, BitVec.add_zero]
      rw [hrd_mem, hrc_mem, hl1_mem, if_pos rfl, hrd_mem, hrc_mem, hl1_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf1] at hrd_call
      have hst2_eq : st2 = st1 := by split at hrd_call <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call; exact hrd_call.2.symm)
      subst hst2_eq
      have hl1_pc : hl1.pc = SG_PV 60 := by
        simp only [hl1, Result.toState_pc, b_sg_lit_op.res, E.eval, BinOp.eval, CmpOp.eval, h7_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 16 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hl1, 3, 0, by omega, Steps.of_eq st_op (by dsimp only [b_sg_lit_op.res]) (by dsimp only [b_sg_lit_op.res]), hl1_pc, by decide, fun h => absurd h hf1, fun _ => rfl,
        hinv.sp, hinv.s0, hinv.s1, h7_s8, (by change h7.getReg .x24 &&& 16#64 = _; rw [h7_s8]),
        { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
          s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
        fun a => ?_⟩
      rw [hl1_mem]
      split
      · symm; exact replaceByte_zero_noop _ 1 (by decide) (by rw [extractByte_replaceByte_ne _ 0 1 _ (by decide) (by decide) (by decide)]; rfl)
      · rfl
  exact hreach_m4

private theorem step_boot_lit_rs1_huff {h0 h7 hr2 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd_cur rs1_8 k2 : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hv2 : accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) 1 = true)
    (hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2)
    (hrs1_call : sgRegDecode (sgPrevRd acc) sgTReg st2 = some (rs1_8, st3))
    (hk2 : k2 ≤ 182) (st_to_hr2 : Steps emuSignImage h7 k2 k2 hr2)
    (hr2_pc : hr2.pc = SG_PV 69) (hrc_lt : rd_cur < 256)
    (hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hr2_s1 : hr2.getReg .x9 = 0xfd6f78#64)
    (hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hr2_bs : SgBitStAt hr2 st2)
    (hr2_mem : ∀ a, hr2.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a) :
    ∃ hl4 k4, k4 ≤ 350 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 71 ∧ rd_cur < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd6f78#64 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  have st_r1call := sgVmBlk b_sg_lit_rs1_call (by decide) hr2 hr2_pc trivial
  set hr3 := b_sg_lit_rs1_call.res.toState hr2
  have hr3_mem : ∀ a, hr3.getMem a = hr2.getMem a := fun _ => rfl
  have hr3_blob : SgBlobAt hr3 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hr3_mem, hr2_mem, if_neg hne])
  have hr3_bs : SgBitStAt hr3 st2 :=
    { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
      s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4, a2 := hr2_bs.a2 }
  have hr3_pc : hr3.pc = SG_PC_HUFF_REG := by simp only [hr3, Result.toState_pc, b_sg_lit_rs1_call.res, E.eval]
  have hr3_ra : hr3.getReg .x1 = SG_PV 70 := by simp only [hr3, Result.toState_getReg, b_sg_lit_rs1_call.res, RegFile.get, E.eval]; decide
  have hr3_sp : hr3.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := hr2_sp
  obtain ⟨hr4, kr1, hkr1, st_r1h, hr4_pc, hr4_a0, hr4_lt, hr4_bs, hr4_boot, hr4_mem⟩ :=
    step_huff_reg (retpc := SG_PV 70) hr3_blob hr3_bs
      (predValid (s := hr3) hlen hr2_s0) (predSlot (s := hr3) hinv hr2_s0
        (fun a hne => by rw [hr3_mem, hr2_mem, if_neg hne]))
      hrs1_call hr3_pc hr3_sp hr3_ra (by decide)
  have hobl_st : b_sg_lit_rs1_st.res.obligs hr4 := by
    simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hr4_boot.2.1.trans hr2_s0]; exact ⟨hmod, hv2⟩
  have st_r1st := sgVmBlk b_sg_lit_rs1_st (by decide) hr4 hr4_pc hobl_st
  set hl4 := b_sg_lit_rs1_st.res.toState hr4
  have hl4_pc : hl4.pc = SG_PV 71 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
  refine ⟨hl4, k2 + 1 + kr1 + 1, by omega,
    Steps.of_eq (((st_to_hr2.trans st_r1call).trans st_r1h).trans st_r1st) (by dsimp only [b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_rs1_call.res, b_sg_lit_rs1_st.res]),
    hl4_pc, hrc_lt, hr4_lt,
    hr4_boot.1.trans hr2_sp, hr4_boot.2.1.trans hr2_s0, hr4_boot.2.2.1.trans hr2_s1,
    hr4_boot.2.2.2.2.1.trans hr2_s8,
    { posLe := hr4_bs.posLe, bsEq := hr4_bs.bsEq, bufLt := hr4_bs.bufLt, remLe := hr4_bs.remLe,
      s2 := hr4_bs.s2, s3 := hr4_bs.s3, s4 := hr4_bs.s4, a2 := hr4_bs.a2 },
    fun a => ?_⟩
  simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    hr4_boot.2.1.trans hr2_s0, hal2, hbo2, hr4_a0, BitVec.add_zero]
  rw [hr4_mem, hr3_mem, hr2_mem, if_pos rfl, hr4_mem, hr3_mem, hr2_mem]
  by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]

private theorem step_boot_lit_rs1_prev_load {h0 h7 hr2 : MachineState} {acc : List (Option Word)} {st1 st2 : SgBitSt}
    {opB flB : Byte} {rd_cur : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hbr : BitVec.ult (hr2.getReg .x5) (hr2.getReg .x6) = false)
    (hr2_pc : hr2.pc = SG_PV 67)
    (hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hr2_s1 : hr2.getReg .x9 = 0xfd6f78#64)
    (hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hr2_bs : SgBitStAt hr2 st2)
    (hr2_mem : ∀ a, hr2.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a) :
    ∃ hr3, Steps emuSignImage hr2 2 2 hr3 ∧
      hr3.pc = SG_PV 70 ∧
      hr3.getReg .x14 = BitVec.ofNat 64 (prevRs1Of acc) ∧
      hr3.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hr3.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hr3.getReg .x9 = 0xfd6f78#64 ∧
      hr3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hr3 st2 ∧
      (∀ a, hr3.getMem a = hr2.getMem a) := by
  have hobl_prev : b_sg_lit_rs1_prev.res.obligs hr2 := by
    simp only [Result.obligs, b_sg_lit_rs1_prev.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr2_s0]
    exact ⟨hmod, prev_rs1_valid acc.length hlen⟩
  have st_prev := sgVmBlk b_sg_lit_rs1_prev (by decide) hr2 hr2_pc hobl_prev
  set hr3 := b_sg_lit_rs1_prev.res.toState hr2
  have hprev_val : hr3.getReg .x14 = BitVec.ofNat 64 (prevRs1Of acc) := by
    have heval : hr3.getReg .x14 =
        (extractByte (hr2.getMem (hr2.getReg .x8 + 0xfffffffffffffff8#64)) 2).zeroExtend 64 := by
      simp only [hr3, Result.toState_getReg, b_sg_lit_rs1_prev.res, RegFile.get, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, BitVec.zeroExtend_eq_setWidth]
    rw [heval, hr2_s0]
    have hne : SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 0xfffffffffffffff8#64 ≠
        SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
      rw [(prev_rs1_m8_eq acc.length hlen).1]
      exact prev_rs1_ne_cur acc.length hlen
    rw [hr2_mem, if_neg hne]; exact (prev_rs1_read hlen hinv).1
  have hr3_pc : hr3.pc = SG_PV 70 := by simp only [hr3, Result.toState_pc, b_sg_lit_rs1_prev.res, E.eval, CmpOp.eval, hbr]; decide
  have hr3_reg : ∀ r, r ≠ .x14 → hr3.getReg r = hr2.getReg r := fun r hr => by
    simp only [hr3, Result.toState_getReg, b_sg_lit_rs1_prev.res]
    cases r <;> first | exact absurd rfl hr | rfl
  have hr3_mem : ∀ a, hr3.getMem a = hr2.getMem a := fun a => by
    simp only [hr3, Result.toState_getMem, b_sg_lit_rs1_prev.res, memEval]
  exact ⟨hr3, Steps.of_eq st_prev (by dsimp only [b_sg_lit_rs1_prev.res]) (by dsimp only [b_sg_lit_rs1_prev.res]),
    hr3_pc, hprev_val,
    (hr3_reg .x2 (by decide)).trans hr2_sp,
    (hr3_reg .x8 (by decide)).trans hr2_s0,
    (hr3_reg .x9 (by decide)).trans hr2_s1,
    (hr3_reg .x24 (by decide)).trans hr2_s8,
    { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
      s2 := (hr3_reg .x18 (by decide)).trans hr2_bs.s2,
      s3 := (hr3_reg .x19 (by decide)).trans hr2_bs.s3,
      a2 := (hr3_reg .x12 (by decide)).trans hr2_bs.a2, s4 := (hr3_reg .x20 (by decide)).trans hr2_bs.s4 },
    hr3_mem⟩

private theorem step_boot_lit_rs1_prev {h0 h7 hr2 : MachineState} {acc : List (Option Word)} {st1 st2 : SgBitSt}
    {opB flB : Byte} {rd_cur rs1_8 k2 : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hv2 : accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) 1 = true)
    (hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2)
    (hrs1_prev : rs1_8 = prevRs1Of acc)
    (hk2 : k2 ≤ 182) (st_to_hr2 : Steps emuSignImage h7 k2 k2 hr2)
    (hbr : BitVec.ult (hr2.getReg .x5) (hr2.getReg .x6) = false)
    (hr2_pc : hr2.pc = SG_PV 67) (hrc_lt : rd_cur < 256)
    (hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hr2_s1 : hr2.getReg .x9 = 0xfd6f78#64)
    (hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hr2_bs : SgBitStAt hr2 st2)
    (hr2_mem : ∀ a, hr2.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a) :
    ∃ hl4 k4, k4 ≤ 350 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 71 ∧ rd_cur < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd6f78#64 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st2 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  obtain ⟨hr3, st_prev, hr3_pc, hprev_val, hr3_sp, hr3_s0, hr3_s1, hr3_s8, hr3_bs, hr3_mem⟩ :=
    step_boot_lit_rs1_prev_load hlen hinv hmod hbr hr2_pc hr2_sp hr2_s0 hr2_s1 hr2_s8 hr2_bs hr2_mem
  have hprev_lt : prevRs1Of acc < 256 := (prev_rs1_read hlen hinv).2
  have hobl_st : b_sg_lit_rs1_st.res.obligs hr3 := by
    simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr3_s0]; exact ⟨hmod, hv2⟩
  have st_r1st := sgVmBlk b_sg_lit_rs1_st (by decide) hr3 hr3_pc hobl_st
  set hl4 := b_sg_lit_rs1_st.res.toState hr3
  have hl4_pc : hl4.pc = SG_PV 71 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
  refine ⟨hl4, k2 + 2 + 1, by omega,
    Steps.of_eq ((st_to_hr2.trans st_prev).trans st_r1st) (by dsimp only [b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_rs1_st.res]),
    hl4_pc, hrc_lt, by rw [hrs1_prev]; exact hprev_lt, hr3_sp, hr3_s0, hr3_s1, hr3_s8,
    { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
      s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4, a2 := hr3_bs.a2 },
    fun a => ?_⟩
  simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
    hr3_s0, hal2, hbo2, hprev_val, BitVec.add_zero]
  have htr : (BitVec.ofNat 64 (prevRs1Of acc)).truncate 8 = BitVec.ofNat 8 (prevRs1Of acc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [htr, hr3_mem, hr2_mem, if_pos rfl, hr3_mem, hr2_mem]
  by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he, hrs1_prev]

private theorem m4_mode_zero (b : Byte) (h : b.toNat &&& 96 ≠ 64) :
    (!BitVec.slt 0#64 (BitVec.ofNat 64 b.toNat &&& 96#64)) = decide (b.toNat &&& 32 = 0) := by
  revert h b; decide

private theorem m4_mode_huff (b : Byte) :
    BitVec.ult (BitVec.ofNat 64 b.toNat &&& 96#64) 64#64 = decide (b.toNat &&& 64 = 0) := by
  revert b; decide

private theorem step_boot_lit_p1_rs1 {h0 h7 hm hm1 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd8 rs1_8 km rd_cur : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (hmod : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0)
    (hv2 : accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) 1 = true)
    (hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st1
      else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
      else if (flB.toNat &&& 64) ≠ 0 then
        if (flB.toNat &&& 32) = 0 then some (rd8, st2)
        else some (prevRs1Of acc, st2)
      else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st2 else some (0, st2)) = some (rs1_8, st3))
    (hkm : km ≤ 175) (st_m : Steps emuSignImage h7 km km hm)
    (hrc_lt : rd_cur < 256)
    (hrc1 : (flB.toNat &&& 16) ≠ 0 → rd_cur = rd8 ∧ (hm.getReg .x14).truncate 8 = BitVec.ofNat 8 rd8)
    (hrc0 : (flB.toNat &&& 16) = 0 → rd_cur = 0)
    (hm_sp : hm.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hm_s0 : hm.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hm_s1 : hm.getReg .x9 = 0xfd6f78#64)
    (hm_s8 : hm.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hm_bs : SgBitStAt hm st2)
    (hm_mem : ∀ a, hm.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
        replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
      else h7.getMem a)
    (st_m4a : Steps emuSignImage hm b_sg_lit_m4_a.res.steps b_sg_lit_m4_a.res.cycles hm1)
    (h_hm1_eq : hm1 = b_sg_lit_m4_a.res.toState hm)
    (hm1_s8 : hm1.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (hm1_s0 : hm1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (hm1_mem : ∀ a, hm1.getMem a = hm.getMem a)
    (hf64 : ¬ (flB.toNat &&& 96) = 64) :
    ∃ hl4 k4, k4 ≤ 350 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 71 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd6f78#64 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  subst h_hm1_eq
  set hm1 := b_sg_lit_m4_a.res.toState hm
  have hm1_pc : hm1.pc = SG_PV 66 := by
    simp only [hm1, Result.toState_pc, b_sg_lit_m4_a.res, E.eval, BinOp.eval, CmpOp.eval, hm_s8]
    rw [byte_and_6_eq4 flB.toNat flB.isLt, decide_eq_true hf64]; decide
  have hrd_cur_eq : rd_cur = rd8 := by
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · exact (hrc1 hf1).1
    · rw [if_neg hf1, if_neg hf64] at hrd_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      rw [hrc0 (by omega), hrd_call.1]
  subst hrd_cur_eq
  rw [if_neg (by intro h; exact hf64 h.2)] at hrs1_call
  have hm1_t0 : hm1.getReg .x5 = BitVec.ofNat 64 flB.toNat &&& 96#64 := by
    change hm.getReg .x24 &&& 96#64 = _
    rw [hm_s8]
  have st_r1c := sgVmBlk b_sg_lit_rs1_chk (by decide) hm1 hm1_pc trivial
  set hr1 := b_sg_lit_rs1_chk.res.toState hm1
  have hr1_s8 : hr1.getReg .x24 = BitVec.ofNat 64 flB.toNat := hm1_s8
  have hr1_mem : ∀ a, hr1.getMem a = hm.getMem a := fun a => hm1_mem a
  by_cases hf2 : (flB.toNat &&& 32) = 0
  · -- bit 1 = 0 (and (fl & 6) ≠ 4 -> bit 2 = 0 too!) -> rs1 = 0, jump to SG_PV 71!
    have hf4 : (flB.toNat &&& 64) = 0 := and6_ne4_and2_zero_and4_zero flB.toNat flB.isLt hf64 hf2
    rw [if_neg (by omega), if_neg (by omega)] at hrs1_call
    simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
    obtain ⟨hrs1_eq, rfl⟩ := hrs1_call; subst hrs1_eq
    have hr1_pc : hr1.pc = SG_PV 71 := by
      simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm1_t0]
      rw [m4_mode_zero flB hf64, decide_eq_true hf2]; decide
    refine ⟨hr1, km + 3 + 1, by omega, Steps.of_eq ((st_m.trans st_m4a).trans st_r1c) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res]) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res]),
      hr1_pc, hrc_lt, by decide, hm_sp, hm_s0, hm_s1, hm_s8,
      { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
        s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
      fun a => ?_⟩
    rw [hr1_mem, hm_mem]
    split
    · symm; exact replaceByte_zero_noop _ 2 (by decide) (by
        rw [extractByte_replaceByte_ne _ 1 2 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 0 2 _ (by decide) (by decide) (by decide)]; rfl)
    · rfl
  · -- bit 1 ≠ 0 -> fall to SG_PV 67 (lit_rs1_pchk): check bit 2 (prev_rs1 vs huff_reg)!
    have hr1_pc : hr1.pc = SG_PV 67 := by
      simp only [hr1, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm1_t0]
      rw [m4_mode_zero flB hf64, decide_eq_false hf2]; decide
    have hr1_t0 : hr1.getReg .x5 = BitVec.ofNat 64 flB.toNat &&& 96#64 := hm1_t0
    have hr1_t1 : hr1.getReg .x6 = 64#64 := rfl
    have hobl_p : b_sg_lit_rs1_pchk.res.obligs hr1 := by
      have hx8 : hr1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
      simp only [Result.obligs, b_sg_lit_rs1_pchk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx8]
      exact ⟨hmod, prev_rs1_valid acc.length hlen⟩
    have st_r1p := sgVmBlk b_sg_lit_rs1_pchk (by decide) hr1 hr1_pc hobl_p
    set hr2 := b_sg_lit_rs1_pchk.res.toState hr1
    have hr2_s0 : hr2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
    have st_to_hr2 : Steps emuSignImage h7 (km + 3 + 1 + 2) (km + 3 + 1 + 2) hr2 :=
      Steps.of_eq (((st_m.trans st_m4a).trans st_r1c).trans st_r1p)
        (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res])
        (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res, b_sg_lit_rs1_pchk.res])
    have hr2_sp : hr2.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE := hm_sp
    have hr2_s1 : hr2.getReg .x9 = 0xfd6f78#64 := hm_s1
    have hr2_s8 : hr2.getReg .x24 = BitVec.ofNat 64 flB.toNat := hr1_s8
    have hr2_bs : SgBitStAt hr2 st2 :=
      { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
        s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 }
    have hr2_mem : ∀ a, hr2.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd_cur)
        else h7.getMem a := fun a => (hr1_mem a).trans (hm_mem a)
    by_cases hf4 : (flB.toNat &&& 64) = 0
    · rw [if_neg (by omega), if_pos hf2] at hrs1_call
      have hr2_pc : hr2.pc = SG_PV 69 := by
        simp only [hr2, Result.toState_pc, b_sg_lit_rs1_pchk.res, E.eval, BinOp.eval, CmpOp.eval, hr1_t0, hr1_t1]
        rw [m4_mode_huff flB, decide_eq_true hf4]; decide
      exact step_boot_lit_rs1_huff hlen hinv hmod hv2 hal2 hbo2 hrs1_call (by omega) st_to_hr2 hr2_pc hrc_lt
        hr2_sp hr2_s0 hr2_s1 hr2_s8 hr2_bs hr2_mem
    · rw [if_pos hf4, if_neg hf2] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call
      have hbr : BitVec.ult (hr1.getReg .x5) (hr1.getReg .x6) = false := by
        rw [hr1_t0, hr1_t1, m4_mode_huff flB, decide_eq_false hf4]
      have st_to_hr1 : Steps emuSignImage h7 (km + 3 + 1) (km + 3 + 1) hr1 :=
        Steps.of_eq ((st_m.trans st_m4a).trans st_r1c)
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res])
          (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_rs1_chk.res])
      exact step_boot_lit_rs1_prev hlen hinv hmod hv2 hal2 hbo2 hrs1_eq.symm (by omega) st_to_hr1 hbr hr1_pc hrc_lt
        hm_sp hm1_s0 hm_s1 hr1_s8
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 }
        (fun a => (hr1_mem a).trans (hm_mem a))

private theorem step_boot_lit_p1 {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 st3 : SgBitSt}
    {opB flB : Byte} {rd8 rs1_8 : Nat}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (h7_pc : h7.pc = SG_PV 55)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hfl_lo : (flB.toNat &&& 128) = 0)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st1
      else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
      else if (flB.toNat &&& 64) ≠ 0 then
        if (flB.toNat &&& 32) = 0 then some (rd8, st2)
        else some (prevRs1Of acc, st2)
      else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st2 else some (0, st2)) = some (rs1_8, st3)) :
    ∃ hl4 k4, k4 ≤ 350 ∧ Steps emuSignImage h7 k4 k4 hl4 ∧
      hl4.pc = SG_PV 71 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl4.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
      hl4.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl4.getReg .x9 = 0xfd6f78#64 ∧
      hl4.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      SgBitStAt hl4 st3 ∧
      (∀ a, hl4.getMem a =
        if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
          replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)
        else h7.getMem a) := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  obtain ⟨hm, km, rd_cur, hkm, st_m, hm_pc, hrc_lt, hrc1, hrc0, hm_sp, hm_s0, hm_s1, hm_s8, hm_flag, hm_bs, hm_mem⟩ :=
  step_boot_lit_m4 hlen hinv h7_pc h7_s8 h7_s9 hrd_call
  -- Now handle lit_m4 (SG_PV 60..45): check (fl & 6) == 4
  have st_m4a := sgVmBlk b_sg_lit_m4_a (by decide) hm hm_pc trivial
  set hm1 := b_sg_lit_m4_a.res.toState hm
  have hm1_s8 : hm1.getReg .x24 = BitVec.ofNat 64 flB.toNat := hm_s8
  have hm1_s0 : hm1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm_s0
  have hm1_mem : ∀ a, hm1.getMem a = hm.getMem a := fun _ => rfl
  by_cases hf64 : (flB.toNat &&& 96) = 64
  · have hm1_pc : hm1.pc = SG_PV 63 := by
      simp only [hm1, Result.toState_pc, b_sg_lit_m4_a.res, E.eval, BinOp.eval, CmpOp.eval, hm_s8]
      rw [byte_and_6_eq4 flB.toNat flB.isLt, decide_eq_false (by omega)]; decide
    have hm1_flag : hm1.getReg .x25 = BitVec.ofNat 64 flB.toNat &&& 16#64 := hm_flag
    have st_m4b := sgVmBlk b_sg_lit_m4_b (by decide) hm1 hm1_pc trivial
    set hm2 := b_sg_lit_m4_b.res.toState hm1
    have hm2_s0 : hm2.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hm1_s0
    have hm2_mem : ∀ a, hm2.getMem a = hm.getMem a := fun _ => rfl
    by_cases hf1 : (flB.toNat &&& 16) ≠ 0
    · -- fl & 7 == 5: rs1 = rd (already in x14!) -> branch to SG_PV 70!
      have hm2_pc : hm2.pc = SG_PV 70 := by
        simp only [hm2, Result.toState_pc, b_sg_lit_m4_b.res, E.eval, BinOp.eval, CmpOp.eval, hm1_flag]
        rw [byte_flag_ne0 flB.toNat flB.isLt 16 (by decide), decide_eq_true hf1]; decide
      obtain ⟨hrd_eq, hx14⟩ := hrc1 hf1
      subst hrd_eq
      obtain ⟨hfl4, hfl2⟩ := and6_eq4_parts flB.toNat flB.isLt hf64
      rw [if_neg (by omega), if_pos hfl4, if_pos hfl2] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call
      subst hrs1_eq
      have hobl_st : b_sg_lit_rs1_st.res.obligs hm2 := by
        simp only [Result.obligs, b_sg_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm2_s0]; exact ⟨hmod, hv2⟩
      have st_rs1st := sgVmBlk b_sg_lit_rs1_st (by decide) hm2 hm2_pc hobl_st
      set hl4 := b_sg_lit_rs1_st.res.toState hm2
      have hl4_pc : hl4.pc = SG_PV 71 := by simp only [hl4, Result.toState_pc, b_sg_lit_rs1_st.res, E.eval]; decide
      refine ⟨hl4, km + 3 + 1 + 1, by omega, Steps.of_eq (((st_m.trans st_m4a).trans st_m4b).trans st_rs1st) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_rs1_st.res]) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_rs1_st.res]),
        hl4_pc, hrc_lt, hrc_lt, hm_sp, hm_s0, hm_s1, hm_s8,
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
        fun a => ?_⟩
      have hm2_x14 : (hm2.getReg .x14).truncate 8 = BitVec.ofNat 8 rd_cur := hx14
      simp only [hl4, Result.toState_getMem, b_sg_lit_rs1_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hm2_s0, hal2, hbo2, hm2_x14, BitVec.add_zero]
      rw [hm2_mem, hm_mem, if_pos rfl, hm2_mem, hm_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · -- fl & 7 == 4: rd = 248, rs1 = 0 -> fall into SG_PV 64..50 -> SG_PV 71!
      have hm2_pc : hm2.pc = SG_PV 64 := by
        simp only [hm2, Result.toState_pc, b_sg_lit_m4_b.res, E.eval, BinOp.eval, CmpOp.eval, hm1_flag]
        rw [byte_flag_ne0 flB.toNat flB.isLt 16 (by decide), decide_eq_false hf1]; decide
      have hrd_c0 := hrc0 (by omega)
      subst hrd_c0
      rw [if_neg hf1, if_pos hf64] at hrd_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrd_call
      obtain ⟨hrd8_eq, _⟩ := hrd_call; subst hrd8_eq
      rw [if_pos ⟨by omega, hf64⟩] at hrs1_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs1_call
      obtain ⟨hrs1_eq, rfl⟩ := hrs1_call; subst hrs1_eq
      have hobl_c : b_sg_lit_m4_c.res.obligs hm2 := by
        simp only [Result.obligs, b_sg_lit_m4_c.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hm2_s0]; exact ⟨hmod, hv1⟩
      have st_m4c := sgVmBlk b_sg_lit_m4_c (by decide) hm2 hm2_pc hobl_c
      set hm3 := b_sg_lit_m4_c.res.toState hm2
      have hm3_pc : hm3.pc = SG_PV 66 := by simp only [hm3, Result.toState_pc, b_sg_lit_m4_c.res, E.eval]; decide
      have st_r1 := sgVmBlk b_sg_lit_rs1_chk (by decide) hm3 hm3_pc trivial
      set hl4 := b_sg_lit_rs1_chk.res.toState hm3
      have hl4_pc : hl4.pc = SG_PV 71 := by
        have hm3_t0 : hm3.getReg .x5 = 0xfffffffffffffff8#64 := rfl
        simp only [hl4, Result.toState_pc, b_sg_lit_rs1_chk.res, E.eval, BinOp.eval, CmpOp.eval, hm3_t0]
        decide
      refine ⟨hl4, km + 3 + 1 + 2 + 1, by omega, Steps.of_eq ((((st_m.trans st_m4a).trans st_m4b).trans st_m4c).trans st_r1) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_m4_c.res, b_sg_lit_rs1_chk.res]) (by dsimp only [b_sg_lit_m4_a.res, b_sg_lit_m4_b.res, b_sg_lit_m4_c.res, b_sg_lit_rs1_chk.res]),
        hl4_pc, by decide, by decide, hm_sp, hm_s0, hm_s1, hm_s8,
        { posLe := hm_bs.posLe, bsEq := hm_bs.bsEq, bufLt := hm_bs.bufLt, remLe := hm_bs.remLe,
          s2 := hm_bs.s2, s3 := hm_bs.s3, s4 := hm_bs.s4, a2 := hm_bs.a2 },
        fun a => ?_⟩
      simp only [hl4, hm3, Result.toState_getMem, b_sg_lit_rs1_chk.res, b_sg_lit_m4_c.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hm2_s0, hal1, hbo1, BitVec.add_zero]
      rw [hm2_mem, hm_mem, if_pos rfl, hm2_mem, hm_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · rw [if_pos he, if_pos he]
        have hrb0 : replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 0#8 =
            replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat) :=
          replaceByte_zero_noop _ 1 (by decide) (by rw [extractByte_replaceByte_ne _ 0 1 _ (by decide) (by decide) (by decide)]; rfl)
        rw [hrb0]
        have hrb2 : replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 248#8) 2 0#8 =
            replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 248#8 :=
          replaceByte_zero_noop _ 2 (by decide) (by
            rw [extractByte_replaceByte_ne _ 1 2 _ (by decide) (by decide) (by decide),
                extractByte_replaceByte_ne _ 0 2 _ (by decide) (by decide) (by decide)]; rfl)
        rw [hrb2]; rfl
      · rw [if_neg he, if_neg he, if_neg he]
  · exact step_boot_lit_p1_rs1 hlen hinv hmod hv2 hal2 hbo2 hrd_call hrs1_call
      hkm st_m hrc_lt hrc1 hrc0 hm_sp hm_s0 hm_s1 hm_s8 hm_bs hm_mem st_m4a rfl hm1_s8 hm1_s0 hm1_mem hf64

theorem step_boot_lit {h0 h7 : MachineState} {acc : List (Option Word)} {st1 st2 st3 st4 st5 : SgBitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm : Word}
    (hlen : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h7 h0 acc st1)
    (h7_pc : h7.pc = SG_PV 55)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hfl_lo : (flB.toNat &&& 128) = 0)
    (hrd_call : (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st1
                 else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2))
    (hrs1_call : (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
                  else if (flB.toNat &&& 64) ≠ 0 then
                    if (flB.toNat &&& 32) = 0 then some (rd8, st2)
                    else some (prevRs1Of acc, st2)
                  else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st2 else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) sgTReg st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call : (if (flB.toNat &&& 14) ≠ 0 then do
        let (sym, st) ← sgHuffDec sgTImm st4
        let (imm0, st) ←
          if 128 < sym ∧ sym < 161 then do
            let (raw, st) ← sgReadBits (sym - 128) st
            some (sgSextNat raw (sym - 128), st)
          else if sym = 128 then none
          else some ((BitVec.ofNat 8 sym).signExtend 64, st)
        some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
      else some (0#64, st4)) = some (imm, st5)) :
    ∃ h' k, k ≤ 1135 ∧ Steps emuSignImage h7 k k h' ∧
      h'.pc = SG_PV 92 ∧
      SgBootInv h' h0 (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) st5 := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hmod⟩ := boot_slot_valid acc.length hlen
  have hht := uops_slot_toNat acc.length hlen
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * acc.length + c := by
    intro c hc; unfold SG_N_UOPS at hlen
    rw [BitVec.toNat_add, hht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * acc.length + c < 2 ^ 64)
  have hal0 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hht]; omega
  have hal1 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 1 (by omega), hht]; omega
  have hal2 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 2 (by omega), hht]; omega
  have hal3 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 3 (by omega), hht]; omega
  have hal4 : alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64) = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, hadd 4 (by omega), hht]; omega
  have hbo0 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)).toNat % 8 = 0 := hmod
  have hbo1 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 1#64).toNat % 8 = 1 := by rw [hadd 1 (by omega)]; omega
  have hbo2 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 2#64).toNat % 8 = 2 := by rw [hadd 2 (by omega)]; omega
  have hbo3 : (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 3#64).toNat % 8 = 3 := by rw [hadd 3 (by omega)]; omega
  have hwo4 : ((SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 4#64).toNat / 4) % 2 = 1 := by rw [hadd 4 (by omega)]; omega
  have hcur_zero : h7.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    hinv.zeroTail acc.length (le_refl _) hlen
  obtain ⟨hl4, k4, hk4, st_4, hl4_pc, hrd_lt, hrs1_lt, hl4_sp, hl4_s0, hl4_s1, hl4_s8, hl4_bs, hl4_mem⟩ :=
    step_boot_lit_p1 hlen hinv h7_pc h7_s8 h7_s9 hfl_lo hrd_call hrs1_call
  -- Step 3: rs2 (SG_PV 71..62 -> SG_PV 75)
  have st_r2c := sgVmBlk b_sg_lit_rs2_chk (by decide) hl4 hl4_pc trivial
  set hr2c := b_sg_lit_rs2_chk.res.toState hl4
  have hreach_imm :
      ∃ hl6 k6, k6 ≤ 520 ∧ Steps emuSignImage h7 k6 k6 hl6 ∧
        hl6.pc = SG_PV 75 ∧ rs2_8 < 256 ∧
        hl6.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl6.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl6.getReg .x9 = 0xfd6f78#64 ∧
        hl6.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
        SgBitStAt hl6 st4 ∧
        (∀ a, hl6.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            replaceByte (replaceByte (replaceByte (replaceByte 0#64 0 (BitVec.ofNat 8 opB.toNat)) 1 (BitVec.ofNat 8 rd8)) 2 (BitVec.ofNat 8 rs1_8)) 3 (BitVec.ofNat 8 rs2_8)
          else h7.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 1) ≠ 0
    · rw [if_pos hf8] at hrs2_call
      have hr2c_pc : hr2c.pc = SG_PV 73 := by
        simp only [hr2c, Result.toState_pc, b_sg_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval, hl4_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_false hf8]; decide
      have st_r2call := sgVmBlk b_sg_lit_rs2_call (by decide) hr2c hr2c_pc trivial
      set hr2a := b_sg_lit_rs2_call.res.toState hr2c
      have hr2a_mem : ∀ a, hr2a.getMem a = hl4.getMem a := fun _ => rfl
      have hr2a_blob : SgBlobAt hr2a := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hr2a_mem, hl4_mem, if_neg hne])
      have hr2a_bs : SgBitStAt hr2a st3 :=
        { posLe := hl4_bs.posLe, bsEq := hl4_bs.bsEq, bufLt := hl4_bs.bufLt, remLe := hl4_bs.remLe,
          s2 := hl4_bs.s2, s3 := hl4_bs.s3, s4 := hl4_bs.s4, a2 := hl4_bs.a2 }
      obtain ⟨hr2b, kr2, hkr2, st_r2h, hr2b_pc, hr2b_a0, hr2b_lt, hr2b_bs, hr2b_boot, hr2b_mem⟩ :=
        step_huff_reg (retpc := SG_PV 74) hr2a_blob hr2a_bs
          (predValid (s := hr2a) hlen hl4_s0) (predSlot (s := hr2a) hinv hl4_s0
            (fun a hne => by rw [hr2a_mem, hl4_mem, if_neg hne]))
          hrs2_call rfl hl4_sp rfl (by decide)
      have hobl_st : b_sg_lit_rs2_st.res.obligs hr2b := by
        simp only [Result.obligs, b_sg_lit_rs2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2b_boot.2.1.trans hl4_s0]; exact ⟨hmod, hv3⟩
      have st_r2st := sgVmBlk b_sg_lit_rs2_st (by decide) hr2b hr2b_pc hobl_st
      set hl6 := b_sg_lit_rs2_st.res.toState hr2b
      refine ⟨hl6, k4 + 2 + 1 + kr2 + 1, by omega,
        Steps.of_eq ((((st_4.trans st_r2c).trans st_r2call).trans st_r2h).trans st_r2st) (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_rs2_call.res, b_sg_lit_rs2_st.res]) (by dsimp only [b_sg_lit_rs2_chk.res, b_sg_lit_rs2_call.res, b_sg_lit_rs2_st.res]),
        rfl, hr2b_lt, hr2b_boot.1.trans hl4_sp, hr2b_boot.2.1.trans hl4_s0,
        hr2b_boot.2.2.1.trans hl4_s1, hr2b_boot.2.2.2.2.1.trans hl4_s8,
        { posLe := hr2b_bs.posLe, bsEq := hr2b_bs.bsEq, bufLt := hr2b_bs.bufLt, remLe := hr2b_bs.remLe,
          s2 := hr2b_bs.s2, s3 := hr2b_bs.s3, s4 := hr2b_bs.s4, a2 := hr2b_bs.a2 },
        fun a => ?_⟩
      simp only [hl6, Result.toState_getMem, b_sg_lit_rs2_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        hr2b_boot.2.1.trans hl4_s0, hal3, hbo3, hr2b_a0, BitVec.add_zero]
      rw [hr2b_mem, hr2a_mem, hl4_mem, if_pos rfl, hr2b_mem, hr2a_mem, hl4_mem]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) <;> simp [he]
    · rw [if_neg hf8] at hrs2_call
      simp only [Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨hrs2_eq, rfl⟩ := hrs2_call; subst hrs2_eq
      have hr2c_pc : hr2c.pc = SG_PV 75 := by
        simp only [hr2c, Result.toState_pc, b_sg_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval, hl4_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 1 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hr2c, k4 + 2, by omega, Steps.of_eq (st_4.trans st_r2c) (by dsimp only [b_sg_lit_rs2_chk.res]) (by dsimp only [b_sg_lit_rs2_chk.res]), hr2c_pc, by decide,
        hl4_sp, hl4_s0, hl4_s1, hl4_s8,
        { posLe := hl4_bs.posLe, bsEq := hl4_bs.bsEq, bufLt := hl4_bs.bufLt, remLe := hl4_bs.remLe,
          s2 := hl4_bs.s2, s3 := hl4_bs.s3, s4 := hl4_bs.s4, a2 := hl4_bs.a2 },
        fun a => ?_⟩
      change hl4.getMem a = _; rw [hl4_mem]
      split
      · symm; exact replaceByte_zero_noop _ 3 (by decide) (by
          rw [extractByte_replaceByte_ne _ 2 3 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 1 3 _ (by decide) (by decide) (by decide),
              extractByte_replaceByte_ne _ 0 3 _ (by decide) (by decide) (by decide)]; rfl)
      · rfl
  obtain ⟨hl6, k6, hk6, st_6, hl6_pc, hrs2_lt, hl6_sp, hl6_s0, hl6_s1, hl6_s8, hl6_bs, hl6_mem⟩ := hreach_imm
  -- Step 4: immediate (SG_PV 75..82 -> SG_PV 28)
  have st_ic0 := sgVmBlk b_sg_lit_imm_chk0 (by decide) hl6 hl6_pc trivial
  set hi0 := b_sg_lit_imm_chk0.res.toState hl6
  have hreach_next :
      ∃ hl8 k8, k8 ≤ 1130 ∧ Steps emuSignImage h7 k8 k8 hl8 ∧
        hl8.pc = SG_PV 90 ∧
        hl8.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE ∧
        hl8.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
        hl8.getReg .x9 = 0xfd6f78#64 ∧
        SgBitStAt hl8 st5 ∧
        (∀ a, hl8.getMem a =
          if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then
            sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm
          else h7.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 14) ≠ 0
    · rw [if_pos hf16] at himm_call
      have hi0_pc : hi0.pc = SG_PV 77 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_false hf16]; decide
      have hi0_mem : ∀ a, hi0.getMem a = hl6.getMem a := fun _ => rfl
      have hi0_blob : SgBlobAt hi0 := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by rw [hi0_mem, hl6_mem, if_neg hne])
      have hi0_bs : SgBitStAt hi0 st4 :=
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 }
      have hi0_s8 : hi0.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 14) := by
        change (hl6.getReg .x24 &&& 14#64) = _
        rw [hl6_s8]; exact sg_byte_and_14 flB
      obtain ⟨h82, k82, hk82, st_82, h82_pc, h82_a0, h82_sp, h82_s0, h82_s1, h82_bs, h82_mem⟩ :=
        step_boot_imm hlen hi0_pc hi0_blob hi0_bs hi0_s8 hl6_sp hl6_s0 hl6_s1 himm_call
      have hobl_st : b_sg_lit_imm_st.res.obligs h82 := by
        simp only [Result.obligs, b_sg_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h82_s0]; exact ⟨hmod, hv4⟩
      have st_ist := sgVmBlk b_sg_lit_imm_st (by decide) h82 h82_pc hobl_st
      set hl8 := b_sg_lit_imm_st.res.toState h82
      refine ⟨hl8, k6 + 2 + k82 + 1, by omega, Steps.of_eq (((st_6.trans st_ic0).trans st_82).trans st_ist) (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]) (by dsimp only [b_sg_lit_imm_chk0.res, b_sg_lit_imm_st.res]),
        rfl, h82_sp, h82_s0, h82_s1,
        { posLe := h82_bs.posLe, bsEq := h82_bs.bsEq, bufLt := h82_bs.bufLt, remLe := h82_bs.remLe,
          s2 := h82_bs.s2, s3 := h82_bs.s3, s4 := h82_bs.s4, a2 := h82_bs.a2 },
        fun a => ?_⟩
      simp only [hl8, Result.toState_getMem, b_sg_lit_imm_st.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
        h82_s0, hal4, hwo4, h82_a0, BitVec.add_zero]
      rw [h82_mem, hi0_mem, hl6_mem, if_pos rfl, h82_mem, hi0_mem, hl6_mem]
      have htr8 : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := fun n => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      by_cases he : a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · rw [if_pos he, if_pos he]
        simpa only [htr8] using replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
      · rw [if_neg he, if_neg he, if_neg he]
    · rw [if_neg hf16] at himm_call
      simp only [Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨himm_eq, rfl⟩ := himm_call; subst himm_eq
      have hi0_pc : hi0.pc = SG_PV 90 := by
        simp only [hi0, Result.toState_pc, b_sg_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval, hl6_s8]
        rw [byte_flag_eq0 flB.toNat flB.isLt 14 (by decide), decide_eq_true (by omega)]; decide
      refine ⟨hi0, k6 + 2, by omega, Steps.of_eq (st_6.trans st_ic0) (by dsimp only [b_sg_lit_imm_chk0.res]) (by dsimp only [b_sg_lit_imm_chk0.res]), hi0_pc,
        hl6_sp, hl6_s0, hl6_s1,
        { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
          s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4, a2 := hl6_bs.a2 },
        fun a => ?_⟩
      change hl6.getMem a = _; rw [hl6_mem]
      split
      · have htr8 : ∀ n : Nat, (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := fun n => by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hpk := replace_bytes_word_eq_sgPackUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt 0#64
        simp only [htr8] at hpk
        rw [← hpk]
        symm; exact replaceWord32_1_zero_noop _ (by
          rw [extractWord32_1_replaceByte_lo _ 3 _ (by decide),
              extractWord32_1_replaceByte_lo _ 2 _ (by decide),
              extractWord32_1_replaceByte_lo _ 1 _ (by decide),
              extractWord32_1_replaceByte_lo _ 0 _ (by decide)]; rfl)
      · rfl
  obtain ⟨hl8, k8, hk8, st_8, hl8_pc, hl8_sp, hl8_s0, hl8_s1, hl8_bs, hl8_mem⟩ := hreach_next
  -- Step 5: advance x8 by 8 and jump to SG_PV 92 (SG_PV 28..84)
  have st_nxt := sgVmBlk b_sg_lit_next (by decide) hl8 hl8_pc trivial
  set h9 := b_sg_lit_next.res.toState hl8
  have h9_s0 : h9.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + 1)) := by
    change hl8.getReg .x8 + 8#64 = _
    rw [hl8_s0, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h9_pc : h9.pc = SG_PV 92 := by simp only [h9, Result.toState_pc, b_sg_lit_next.res, E.eval, CmpOp.eval, hl8_bs.a2]; decide
  refine ⟨h9, k8 + 2, by omega, Steps.of_eq (st_8.trans st_nxt) (by dsimp only [b_sg_lit_next.res]) (by dsimp only [b_sg_lit_next.res]), h9_pc, {
    lenLe := by simp; omega
    sp := hl8_sp, s0 := h9_s0, s1 := hl8_s1
    blob := hinv.blob.of_set_uop (idx := acc.length) hlen (fun a hne => by change hl8.getMem a = _; rw [hl8_mem, if_neg hne])
    bs := { posLe := hl8_bs.posLe, bsEq := hl8_bs.bsEq, bufLt := hl8_bs.bufLt, remLe := hl8_bs.remLe,
            s2 := hl8_bs.s2, s3 := hl8_bs.s3, s4 := hl8_bs.s4, a2 := hl8_bs.a2 }
    uops := fun i hi => by
      change hl8.getMem _ = _
      rw [hl8_mem]
      simp only [List.length_cons] at hi
      by_cases heq : i = acc.length
      · subst heq
        rw [if_pos rfl, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
        simp [List.length_reverse, optWordVal]
      · have hlt : i < acc.length := by omega
        rw [if_neg (uops_slot_ne_earlier acc.length i hlt hlen)]
        rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
        rw [← List.getD_eq_getElem?_getD]
        exact hinv.uops i hlt
    zeroTail := fun i hi1 hi2 => by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (uops_slot_ne_later acc.length i (by simp at hi1; omega) hi2)]
      exact hinv.zeroTail i (by simp at hi1; omega) hi2
    pre0 := by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (Ne.symm (uops_slot_ne_pre0 acc.length hlen))]; exact hinv.pre0
    outM := fun a ha => by
      change hl8.getMem _ = _
      rw [hl8_mem, if_neg (uops_slot_ne_outside acc.length hlen ha)]
      exact hinv.outM a ha }⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
