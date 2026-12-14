import ShrincsGolfCandidate.Match.Machine.SgBootBase

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem sumBytes_tTag : sumBytes ((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN) ≤ 256 := by decide +kernel
theorem sgTImm_no_128 : ∀ b ∈ sgTImm.drop SG_MAX_HLEN, b.toNat ≠ 128 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmSgData.drop SG_OFF_T_REG).take SG_MAX_HLEN) ≤ 256 := by decide +kernel
theorem sumBytes_tImm : sumBytes ((vmSgData.drop SG_OFF_T_IMM).take SG_MAX_HLEN) ≤ 256 := by decide +kernel

theorem step_huff_reg {h : MachineState} {st st' : SgBitSt} {sym : Nat} {retpc : Word}
    (hblob : SgBlobAt h) (hbs : SgBitStAt h st)
    {prev : Byte} (hv : Predict.valid h) (heq : Predict.prior h = prev)
    (hcall : sgRegDecode prev sgTReg st = some (sym, st'))
    (hpc : h.pc = SG_PC_HUFF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 SG_VM_DATA_BASE)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 166 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = BitVec.ofNat 8 sym ∧
      sym < 256 ∧
      SgBitStAt h' st' ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  unfold sgRegDecode at hcall
  cases hd : sgHuffDecOrd sgTReg st with
  | none => simp [hd] at hcall
  | some z =>
    obtain ⟨idx, bs⟩ := z
    simp [hd] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    exact aux idx bs hd
  where
  aux (idx : Nat) (bs : SgBitSt) (hd : sgHuffDecOrd sgTReg st = some (idx, bs)) :
    ∃ h' steps, steps ≤ 166 ∧ Steps emuSignImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x14).truncate 8 = BitVec.ofNat 8 (if idx = 0 then prev else (sgRegOffset idx).truncate 8).toNat ∧
      (if idx = 0 then prev else (sgRegOffset idx).truncate 8).toNat < 256 ∧
      SgBitStAt h' bs ∧ SgBootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
    have st_r := sgVmBlk b_sg_huff_reg (by decide) h hpc trivial
    set h1 := b_sg_huff_reg.res.toState h
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_REG) := by
      change h.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_REG = _
      rw [hsp]; decide
    have h1_bs : SgBitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4, a2 := hbs.a2 }
    obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_a0, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_huff_dec true SG_OFF_T_REG SG_MAX_HLEN (by rw [vmSgData_len]; decide) (by decide)
        sumBytes_tReg (by intro _; rw [vmSgData_len]; decide) (show Predict.valid h1 from hv) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hd rfl h1_a0 hra hret
    refine ⟨h2, 1 + kdec, by omega,
      Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_sg_huff_reg.res]) (by dsimp only [b_sg_huff_reg.res]),
      h2_pc, ?_, (if idx = 0 then prev else (sgRegOffset idx).truncate 8).isLt, h2_bs, h2_boot, h2_mem⟩
    have hh := h2_a0.2 rfl
    have eq : Predict.prior h1 = prev := heq
    rw [hh, eq]
    by_cases hz : idx = 0
    · simp [hz, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
        BitVec.setWidth_eq, BitVec.ofNat_toNat]
    · simp only [hz, ↓reduceIte]
      change (sgRegOffset idx).truncate 8 = _
      generalize (sgRegOffset idx).truncate 8 = v
      revert v
      decide +kernel

theorem sgHuffDecAux_mem_syms : ∀ (syms cnts : List Byte) (code idx : Nat) (st st' : SgBitSt) (sym : Nat),
    sgHuffDecAux false syms cnts code idx st = some (sym, st') →
    ∃ b ∈ syms, b.toNat = sym := by
  intro syms cnts
  induction cnts with
  | nil => intro _ _ _ _ _ h; simp [sgHuffDecAux] at h
  | cons c cs ih =>
    intro code idx st st' sym h
    unfold sgHuffDecAux at h
    cases hrb : sgReadBit st with
    | none => rw [hrb] at h; cases h
    | some p =>
      rcases p with ⟨b, st1⟩
      rw [hrb] at h; simp only [Bind.bind, Option.bind_some] at h
      split at h
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hg : syms[idx + (code * 2 + b)]? with
        | none => rw [hg] at h; cases h
        | some s =>
          rw [hg] at h; simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨s, List.mem_of_getElem? hg, h.1⟩
      · exact ih _ _ _ _ _ h

/-! ### 4. Biased LZ77 copy loop (`SG_PV 20 .. SG_PV 55` → `SG_PV 92`) -/

theorem uops_slot_toNat (idx : Nat) (hi : idx < SG_N_UOPS) :
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
  simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, SG_N_UOPS] at hi ⊢; omega

private theorem uops_dword_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · rw [uops_slot_toNat idx hi, MEMORY_BYTES]; simp only [SG_N_UOPS] at hi; omega
  · rw [uops_slot_toNat idx hi]; omega

theorem uops_slot_ne_pre0 (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfcfff8#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  rw [uops_slot_toNat idx hi] at h; simp only [BitVec.toNat_ofNat] at h; omega

theorem sgLzCopy_dist_le : ∀ bias len dist acc acc',
    sgLzCopy bias len dist acc = some acc' → acc'.length = acc.length + len := by
  intro bias len
  induction len with
  | zero => intro dist acc acc' h; simp [sgLzCopy] at h; subst h; simp
  | succ m ih =>
    intro dist acc acc' h
    unfold sgLzCopy at h
    cases hg : acc[dist - 1]? with
    | none => rw [hg] at h; cases h
    | some ow =>
      rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h
      cases ow with
      | none => cases h
      | some w =>
        have := ih dist (some (w + bias) :: acc) acc' h
        simp only [List.length_cons] at this; omega

theorem opt_bind_some {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

private theorem step_lz_cp_one {h0 h : MachineState} {bias wsrc : Word} {dist m : Nat}
    {acc : List (Option Word)} {st : SgBitSt}
    (hd_pos : 0 < dist) (hda : dist ≤ acc.length) (hlen : acc.length + (m + 1) ≤ SG_N_UOPS)
    (hmle : m + 1 ≤ 15)
    (hsrc_eq : acc[dist - 1]'(by omega) = some wsrc)
    (hinv : SgBootInv h h0 acc st (m + 1))
    (hpc : h.pc = SG_PV 20)
    (ht0 : h.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) + 8#64)
    (ht2 : h.getReg .x7 = bias)
    (hs9 : h.getReg .x12 = BitVec.ofNat 64 (m + 1)) :
    ∃ h1, Steps emuSignImage h 8 8 h1 ∧
      h1.pc = (if m = 0 then SG_PV 92 else SG_PV 20) ∧
      h1.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * ((some (wsrc + bias) :: acc).length - dist)) + 8#64 ∧
      h1.getReg .x7 = bias ∧
      h1.getReg .x12 = BitVec.ofNat 64 m ∧
      SgBootInv h1 h0 (some (wsrc + bias) :: acc) st m := by
  have hsrc_idx_lt : acc.length - dist < acc.length := by omega
  have hsrc_rev : acc.reverse[acc.length - dist]?.getD none = some wsrc := by
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; exact hsrc_idx_lt)]
    rw [List.getElem_reverse]
    have heq_idx : acc.length - 1 - (acc.length - dist) = dist - 1 := by omega
    simp only [heq_idx, Option.getD_some, hsrc_eq]
  have hsrc_mem : h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = wsrc := by
    have hm := hinv.uops (acc.length - dist) hsrc_idx_lt
    rw [List.getD_eq_getElem?_getD, hsrc_rev] at hm; exact hm
  have hsrc_addr : h.getReg .x5 + 0xfffffffffffffff8#64 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) := by
    rw [ht0, BitVec.add_assoc, show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
  have hobl : b_sg_lz_cp.res.obligs h := by
    simp only [Result.obligs, b_sg_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hsrc_addr, hinv.s0, BitVec.add_zero]
    exact ⟨uops_dword_valid acc.length (by unfold SG_N_UOPS at hlen ⊢; omega),
           uops_dword_valid (acc.length - dist) (by unfold SG_N_UOPS at hlen ⊢; omega)⟩
  have st0 := sgVmBlk b_sg_lz_cp (by decide) h hpc hobl
  set hm := b_sg_lz_cp.res.toState h
  have hm_pc : hm.pc = SG_PV 90 := rfl
  have stx := sgVmBlk b_sg_lit_next (by decide) hm hm_pc trivial
  have st1 := st0.trans stx
  set h1 := b_sg_lit_next.res.toState hm
  have h1_s0 : h1.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (some (wsrc + bias) :: acc).length) := by
    change h.getReg .x8 + 8#64 = _
    rw [hinv.s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlen ⊢; omega
  have h1_t0 : h1.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * ((some (wsrc + bias) :: acc).length - dist)) + 8#64 := by
    change h.getReg .x5 + 8#64 = _
    rw [ht0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hlen hda ⊢; omega
  have h1_s9 : h1.getReg .x12 = BitVec.ofNat 64 m := by
    change h.getReg .x12 + 0xffffffffffffffff#64 = _
    rw [hs9]; exact bv_succ_add_neg1 m
  have h1_mem : ∀ a, h1.getMem a =
      if a = SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then wsrc + bias else h.getMem a := by
    intro a
    simp only [h1, hm, Result.toState_getMem, b_sg_lz_cp.res, b_sg_lit_next.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hinv.s0, hsrc_addr, ht2, BitVec.add_zero, hsrc_mem]
  have h1_pc : h1.pc = (if m = 0 then SG_PV 92 else SG_PV 20) := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl]
      simp only [h1, Result.toState_pc, b_sg_lit_next.res, E.eval, BinOp.eval, CmpOp.eval, show hm.getReg .x12 = h.getReg .x12 + 0xffffffffffffffff#64 from rfl]
      simp only [show h.getReg .x12 + 0xffffffffffffffff#64 = 0#64 from h1_s9]; decide
    · rw [if_neg hm0]
      have hnz : (BitVec.ofNat 64 m != 0#64) = true := bv_ofNat_bne_zero hm0 (by omega)
      simp only [h1, Result.toState_pc, b_sg_lit_next.res, E.eval, BinOp.eval, CmpOp.eval, show hm.getReg .x12 = h.getReg .x12 + 0xffffffffffffffff#64 from rfl]
      simp only [show h.getReg .x12 + 0xffffffffffffffff#64 = BitVec.ofNat 64 m from h1_s9, hnz]; decide
  have hacc_lt : acc.length < SG_N_UOPS := by unfold SG_N_UOPS at hlen ⊢; omega
  refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_sg_lz_cp.res, b_sg_lit_next.res]) (by dsimp only [b_sg_lz_cp.res, b_sg_lit_next.res]),
    h1_pc, h1_t0, ht2, h1_s9, {
      lenLe := by simp only [List.length_cons]; omega
      sp := hinv.sp
      s0 := h1_s0
      s1 := hinv.s1
      blob := hinv.blob.of_set_uop (idx := acc.length) hacc_lt (fun a hne => by rw [h1_mem, if_neg hne])
      bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
              remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := h1_s9 }
      uops := fun i hi => by
        rw [h1_mem]
        simp only [List.length_cons] at hi
        by_cases heq : i = acc.length
        · subst heq
          rw [if_pos rfl, List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_reverse])]
          simp [List.length_reverse, optWordVal]
        · have hlt : i < acc.length := by omega
          rw [if_neg (uops_slot_ne_earlier acc.length i hlt hacc_lt)]
          rw [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt)]
          rw [← List.getD_eq_getElem?_getD]
          exact hinv.uops i hlt
      zeroTail := fun i hi1 hi2 => by
        simp only [List.length_cons] at hi1
        rw [h1_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hi2)]
        exact hinv.zeroTail i (by omega) hi2
      pre0 := by rw [h1_mem, if_neg (Ne.symm (uops_slot_ne_pre0 acc.length hacc_lt))]; exact hinv.pre0
      outM := fun a ha => by
        rw [h1_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
        exact hinv.outM a ha }⟩

theorem step_lz_cp {h0 : MachineState} (bias : Word) (dist : Nat) (hd_pos : 0 < dist) :
    ∀ (cnt : Nat) (h : MachineState) (acc acc' : List (Option Word)) (st : SgBitSt),
      0 < cnt → cnt ≤ 15 → dist ≤ acc.length → acc.length + cnt ≤ SG_N_UOPS →
      sgLzCopy bias cnt dist acc = some acc' →
      SgBootInv h h0 acc st cnt →
      h.pc = SG_PV 20 →
      h.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) + 8#64 →
      h.getReg .x7 = bias →
      h.getReg .x12 = BitVec.ofNat 64 cnt →
      ∃ h' k, k ≤ 8 * cnt ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 92 ∧ SgBootInv h' h0 acc' st := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ h0; omega
  | succ m ih =>
    intro h acc acc' st _ hmle hda hlen hlz hinv hpc ht0 ht2 hs9
    unfold sgLzCopy at hlz
    have hsrc_lt : dist - 1 < acc.length := by omega
    rw [List.getElem?_eq_getElem hsrc_lt, opt_bind_some] at hlz
    cases hsrc_eq : acc[dist - 1]'hsrc_lt with
    | none => rw [hsrc_eq] at hlz; cases hlz
    | some wsrc =>
      rw [hsrc_eq] at hlz
      obtain ⟨h1, st1, h1_pc, h1_t0, h1_t2, h1_s9, h1_inv⟩ :=
        step_lz_cp_one hd_pos hda hlen hmle hsrc_eq hinv hpc ht0 ht2 hs9
      by_cases hm0 : m = 0
      · subst hm0
        simp only [sgLzCopy, Option.some.injEq] at hlz
        rw [if_pos rfl] at h1_pc
        rw [← hlz]
        exact ⟨h1, 8, by omega, st1, h1_pc, h1_inv⟩
      · rw [if_neg hm0] at h1_pc
        obtain ⟨h', k', hk', st', hpc', hinv'⟩ :=
          ih h1 (some (wsrc + bias) :: acc) acc' st (by omega) (by omega) (by simp; omega) (by simp; omega) hlz
            h1_inv h1_pc h1_t0 h1_t2 h1_s9
        exact ⟨h', 8 + k', by omega, st1.trans st', hpc', hinv'⟩

/-! ### 5. Literal branch (`SG_PV 55 .. SG_PV 29` → `SG_PV 92`) -/

theorem boot_slot_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have ht := uops_slot_toNat idx hi
  have hadd : ∀ (c : Nat), c ≤ 4 →
      (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 c).toNat = 0xfd0000 + 8 * idx + c := by
    intro c hc
    unfold SG_N_UOPS at hi
    rw [BitVec.toNat_add, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 0xfd0000 + 8 * idx + c < 2 ^ 64)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact accessValid_of_nat _ 1 (by rw [ht]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 1 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 2 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 1 (by rw [hadd 3 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  · exact accessValid_of_nat _ 4
      (by rw [hadd 4 (by omega)]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES; omega)
      (by rw [hadd 4 (by omega)]; omega)
  · rw [ht]; omega

private theorem prev_rs1_eq (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64 =
      BitVec.ofNat 64 (0xfcfffa + 8 * idx) := by
  have hbase : SG_VM_UOPS + 0xfffffffffffffffa#64 = 0xfcfffa#64 := by decide
  rw [BitVec.add_comm SG_VM_UOPS _, BitVec.add_assoc, hbase, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold SG_N_UOPS at hi
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem prev_rs1_valid (idx : Nat) (hi : idx < SG_N_UOPS) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) 1 = true := by
  rw [prev_rs1_eq idx hi]
  exact accessValid_of_nat _ 1 (by
    rw [BitVec.toNat_ofNat]; unfold SG_N_UOPS at hi; unfold MEMORY_BYTES
    rw [Nat.mod_eq_of_lt (by omega)]; omega) (Nat.mod_one _)

private theorem prev_rs1_addr_zero :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffffa#64) = 0xfcfff8#64 ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * 0) + 0xfffffffffffffffa#64) = 2 := by
  decide

private theorem prev_rs1_addr_succ (k : Nat) (hk : k + 1 < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64) =
      SG_VM_UOPS + BitVec.ofNat 64 (8 * k) ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64) = 2 := by
  have h1 : SG_VM_UOPS + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffffa#64 =
      BitVec.ofNat 64 (0xfd0000 + 8 * k + 2) := by
    rw [prev_rs1_eq (k + 1) hk]; congr 1; omega
  rw [h1]
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    simp only [SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hk ⊢; omega
  · unfold byteOffset
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : (0xfd0000 + 8 * k + 2) % 2 ^ 64 = 0xfd0000 + 8 * k + 2 :=
      Nat.mod_eq_of_lt (by unfold SG_N_UOPS at hk; omega)
    rw [hmod, show (7 : Nat) % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem prev_rs1_ne_cur (idx : Nat) (hi : idx < SG_N_UOPS) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) ≠
      SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  cases idx with
  | zero => rw [prev_rs1_addr_zero.1]; decide
  | succ k =>
    rw [(prev_rs1_addr_succ k hi).1]
    exact uops_slot_ne_earlier (k + 1) k (by omega) hi


theorem prev_rs1_m8_eq (idx : Nat) (hi : idx < SG_N_UOPS) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffff8#64 =
      alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) ∧
    byteOffset (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 0xfffffffffffffffa#64) = 2 := by
  cases idx with
  | zero => rw [prev_rs1_addr_zero.1, prev_rs1_addr_zero.2]; exact ⟨by decide, rfl⟩
  | succ k =>
    rw [(prev_rs1_addr_succ k hi).1, (prev_rs1_addr_succ k hi).2]
    refine ⟨?_, rfl⟩
    have h8 : BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k) := by
      have hsplit : BitVec.ofNat 64 (8 * (k + 1)) = BitVec.ofNat 64 (8 * k) + 8#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold SG_N_UOPS at hi
        rw [Nat.mod_eq_of_lt (by omega : 8 * (k + 1) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 8 * k + 8 < 2 ^ 64)]; omega
      rw [hsplit, BitVec.add_assoc, show (8#64 : Word) + 0xfffffffffffffff8#64 = 0#64 from by decide, BitVec.add_zero]
    rw [BitVec.add_assoc, h8]

def prevRs1Of : List (Option Word) → Nat
  | some p :: _ => sgUopRs1_8 p
  | _ => 0

theorem prev_rs1_read {h0 h : MachineState} {acc : List (Option Word)} {st : SgBitSt}
    (hacc_lt : acc.length < SG_N_UOPS)
    (hinv : SgBootInv h h0 acc st) :
    (extractByte (h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length) + 0xfffffffffffffff8#64)) 2).zeroExtend 64 =
    BitVec.ofNat 64 (prevRs1Of acc) ∧ prevRs1Of acc < 256 := by
  rw [(prev_rs1_m8_eq acc.length hacc_lt).1, ← (prev_rs1_m8_eq acc.length hacc_lt).2]
  cases acc with
  | nil =>
    simp only [List.length_nil]
    rw [prev_rs1_addr_zero.1, prev_rs1_addr_zero.2, hinv.pre0]
    exact ⟨by decide, by decide⟩
  | cons ow rest =>
    simp only [List.length_cons] at hacc_lt ⊢
    rw [(prev_rs1_addr_succ rest.length hacc_lt).1, (prev_rs1_addr_succ rest.length hacc_lt).2]
    have hmem := hinv.uops rest.length (by simp)
    rw [hmem, List.reverse_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
    cases ow with
    | none =>
      unfold prevRs1Of; dsimp only
      exact ⟨by decide, by decide⟩
    | some p =>
      unfold prevRs1Of; dsimp only
      refine ⟨?_, (p.extractLsb' 16 8).isLt⟩
      simp only [Option.getD_some, optWordVal, sgUopRs1_8, extractByte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
      have hp : p.toNat < 2 ^ 64 := p.isLt
      have hdiv : p.toNat / 2 ^ 16 % 256 < 2 ^ 64 := by omega
      simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

/-- Literal branch (`SG_PV 19 .. SG_PV 86` → `SG_PV 92`). -/

theorem and6_eq4_parts (n : Nat) (hn : n < 256) (h : (n &&& 96) = 64) :
    (n &&& 64) ≠ 0 ∧ (n &&& 32) = 0 := by
  have : n < 256 := hn; interval_cases n <;> simp_all

theorem and6_ne4_and2_zero_and4_zero (n : Nat) (hn : n < 256) (h6 : (n &&& 96) ≠ 64) (h2 : (n &&& 32) = 0) :
    (n &&& 64) = 0 := by
  have : n < 256 := hn; interval_cases n <;> simp_all

theorem byte_and_6_eq4 (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 96#64) != 64#64) = decide ((n &&& 96) ≠ 64) := by
  have : n < 256 := hn; interval_cases n <;> decide

end ShrincsGolfCandidate.S2769.Machine.SgVm
