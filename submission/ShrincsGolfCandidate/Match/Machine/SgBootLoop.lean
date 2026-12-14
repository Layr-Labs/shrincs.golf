import ShrincsGolfCandidate.Match.Machine.SgBootLiteral

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 5b. Main boot loop (`sg_step_boot_loop`: SKIP + Biased LZ77 + LIT) -/

private theorem ite_bind {α β : Type} (p : Prop) [Decidable p] (a b : Option α) (f : α → Option β) :
    ((if p then a else b) >>= f) = if p then (a >>= f) else (b >>= f) := by
  split <;> rfl

private theorem opt_getD_replicate_append (d : Nat) (acc : List (Option Word)) (i : Nat) :
    (List.replicate d none ++ acc).reverse[i]?.getD none =
      if i < acc.length then acc.reverse[i]?.getD none else none := by
  rw [List.reverse_append, List.reverse_replicate]
  by_cases h : i < acc.length
  · rw [if_pos h, List.getElem?_append_left (by rw [List.length_reverse]; exact h)]
  · rw [if_neg h, List.getElem?_append_right (by rw [List.length_reverse]; omega)]
    by_cases h2 : i - acc.length < d
    · rw [List.getElem?_eq_getElem (by rw [List.length_replicate, List.length_reverse]; exact h2), List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_replicate, List.length_reverse]; omega)]; rfl

private theorem sgDecodeAux_zero (tTagCnts tReg tImm tagInfo : List Byte) (fuel : Nat) (st : SgBitSt) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo fuel 0 st acc = (if st.pos = SG_BLOB_PAD_LEN then some acc.reverse else none) := by
  cases fuel <;> rfl

private theorem sgDecodeAux_zero_succ (tTagCnts tReg tImm tagInfo : List Byte) (r : Nat) (st : SgBitSt) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo 0 (r + 1) st acc = none := rfl

private theorem sgDecodeAux_succ (tTagCnts tReg tImm tagInfo : List Byte) (f r : Nat) (st : SgBitSt) (acc : List (Option Word)) :
    sgDecodeAux tTagCnts tReg tImm tagInfo (f + 1) (r + 1) st acc = (do
      let (tid, st) ← sgHuffDecOrd tTagCnts st
      let opB ← tagInfo[tid]?
      let flB ← tagInfo[SG_FLAG_BIAS + tid]?
      let op := opB.toNat
      let flags := flB.toNat
      if (flags &&& 128) ≠ 0 then
        let db := flags &&& 15
        do
          let (d0, st) ← sgReadBits db st
          let d := d0 + 1
          let opLo := op &&& 15
          if opLo = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - d) st (List.replicate d none ++ acc)
          else
            if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
            else do
              let k := op >>> 4
              let bias : Word := (BitVec.ofNat 64 k <<< 35) ||| (BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64))
              let acc' ← sgLzCopy bias opLo d acc
              sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - opLo) st acc'
      else do
        let prevRs1 : Nat := match acc with | some p :: _ => sgUopRs1_8 p | _ => 0
        let (rd8, st) ←
          if (flags &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st
          else if (flags &&& 96) = 64 then some (248, st)
          else some (0, st)
        let (rs1_8, st) ←
          if (flags &&& 16) = 0 ∧ (flags &&& 96) = 64 then some (0, st)
          else if (flags &&& 64) ≠ 0 then
            if (flags &&& 32) = 0 then some (rd8, st)
            else some (prevRs1, st)
          else if (flags &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st
          else some (0, st)
        let (rs2_8, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st else some (0, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImm st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flags &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) := rfl

private theorem sgDecodeAux_lit_split (tTagCnts tReg tImm tagInfo : List Byte)
    (f r : Nat) (st1 : SgBitSt) (acc : List (Option Word)) (opB flB : Byte) (out : List (Option Word))
    (hfl_hi : ¬ (flB.toNat &&& 128) ≠ 0)
    (hdec : (let op := opB.toNat; let flags := flB.toNat;
      if (flags &&& 128) ≠ 0 then
        let db := flags &&& 15
        do
          let (d0, st) ← sgReadBits db st1
          let d := d0 + 1
          let opLo := op &&& 15
          if opLo = 0 then
            if d > r + 1 then none
            else sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - d) st (List.replicate d none ++ acc)
          else
            if opLo > r + 1 ∨ d = 0 ∨ d > acc.length then none
            else do
              let k := op >>> 4
              let bias : Word := (BitVec.ofNat 64 k <<< 35) ||| (BitVec.ofNat 64 (flags &&& 64) <<< ((flags ||| 5) % 64))
              let acc' ← sgLzCopy bias opLo d acc
              sgDecodeAux tTagCnts tReg tImm tagInfo f (r + 1 - opLo) st acc'
      else do
        let prevRs1 : Nat := match acc with | some p :: _ => sgUopRs1_8 p | _ => 0
        let (rd8, st) ←
          if (flags &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st1
          else if (flags &&& 96) = 64 then some (248, st1)
          else some (0, st1)
        let (rs1_8, st) ←
          if (flags &&& 16) = 0 ∧ (flags &&& 96) = 64 then some (0, st)
          else if (flags &&& 64) ≠ 0 then
            if (flags &&& 32) = 0 then some (rd8, st)
            else some (prevRs1, st)
          else if (flags &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st
          else some (0, st)
        let (rs2_8, st) ← if (flags &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st else some (0, st)
        let (imm, st) ←
          if (flags &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImm st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flags &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st (some (sgPackUop op rd8 rs1_8 rs2_8 imm) :: acc)) = some out) :
    ∃ rd8 st2 rs1_8 st3 rs2_8 st4 imm st5,
      (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st1
        else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2) ∧
      (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
        else if (flB.toNat &&& 64) ≠ 0 then
          if (flB.toNat &&& 32) = 0 then some (rd8, st2)
          else some (prevRs1Of acc, st2)
        else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st2 else some (0, st2)) = some (rs1_8, st3) ∧
      (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st3 else some (0, st3)) = some (rs2_8, st4) ∧
      (if (flB.toNat &&& 14) ≠ 0 then do
          let (sym, st) ← sgHuffDec tImm st4
          let (imm0, st) ←
            if 128 < sym ∧ sym < 161 then do
              let (raw, st) ← sgReadBits (sym - 128) st
              some (sgSextNat raw (sym - 128), st)
            else if sym = 128 then none
            else some ((BitVec.ofNat 8 sym).signExtend 64, st)
          some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
        else some (0#64, st4)) = some (imm, st5) ∧
      sgDecodeAux tTagCnts tReg tImm tagInfo f r st5
        (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) = some out := by
  dsimp only at hdec
  rw [if_neg hfl_hi] at hdec
  have hrd_step : ∀ (x : Option (Nat × SgBitSt)) (k : Nat × SgBitSt → Option (List (Option Word))),
      (x >>= k) = some out → ∃ a s, x = some (a, s) ∧ k (a, s) = some out := by
    intro x k hx; cases x with | none => cases hx | some p => exact ⟨p.1, p.2, rfl, hx⟩
  have himm_step : ∀ (x : Option (Word × SgBitSt)) (k : Word × SgBitSt → Option (List (Option Word))),
      (x >>= k) = some out → ∃ a s, x = some (a, s) ∧ k (a, s) = some out := by
    intro x k hx; cases x with | none => cases hx | some p => exact ⟨p.1, p.2, rfl, hx⟩
  have hbind : ∀ {α : Type} (x : Option α) (k : α → Option (List (Option Word))), (x >>= k) = some out → ∃ a, x = some a ∧ k a = some out := by
    intro α x k hx; cases x with | none => cases hx | some a => exact ⟨a, rfl, hx⟩
  -- Pull out rd8, st2
  have hrd_ex : ∃ rd8 st2,
      (if (flB.toNat &&& 16) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st1
        else if (flB.toNat &&& 96) = 64 then some (248, st1) else some (0, st1)) = some (rd8, st2) ∧
      (do
        let (rs1_8, st) ←
          if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
          else if (flB.toNat &&& 64) ≠ 0 then
            if (flB.toNat &&& 32) = 0 then some (rd8, st2)
            else some (prevRs1Of acc, st2)
          else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st2
          else some (0, st2)
        let (rs2_8, st) ← if (flB.toNat &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st else some (0, st)
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImm st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases h1 : (flB.toNat &&& 16) ≠ 0
    · simp only [if_pos h1] at hdec ⊢
      obtain ⟨⟨rd8, st2⟩, h, hk⟩ := hbind _ _ hdec; exact ⟨rd8, st2, h, hk⟩
    · simp only [if_neg h1] at hdec ⊢
      by_cases h6 : (flB.toNat &&& 96) = 64
      · simp only [if_pos h6] at hdec ⊢; exact ⟨248, st1, rfl, hdec⟩
      · simp only [if_neg h6] at hdec ⊢; exact ⟨0, st1, rfl, hdec⟩
  obtain ⟨rd8, st2, hrd, hdec2⟩ := hrd_ex
  -- Pull out rs1_8, st3
  have hrs1_ex : ∃ rs1_8 st3,
      (if (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64 then some (0, st2)
        else if (flB.toNat &&& 64) ≠ 0 then
          if (flB.toNat &&& 32) = 0 then some (rd8, st2)
          else some (prevRs1Of acc, st2)
        else if (flB.toNat &&& 32) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st2 else some (0, st2)) = some (rs1_8, st3) ∧
      (do
        let (rs2_8, st) ← if (flB.toNat &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st3 else some (0, st3)
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImm st
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases ha : (flB.toNat &&& 16) = 0 ∧ (flB.toNat &&& 96) = 64
    · simp only [if_pos ha] at hdec2 ⊢; exact ⟨0, st2, rfl, hdec2⟩
    · simp only [if_neg ha] at hdec2 ⊢
      by_cases h4 : (flB.toNat &&& 64) ≠ 0
      · simp only [if_pos h4] at hdec2 ⊢
        by_cases h2 : (flB.toNat &&& 32) = 0
        · simp only [if_pos h2] at hdec2 ⊢; exact ⟨rd8, st2, rfl, hdec2⟩
        · simp only [if_neg h2] at hdec2 ⊢; exact ⟨prevRs1Of acc, st2, rfl, hdec2⟩
      · simp only [if_neg h4] at hdec2 ⊢
        by_cases h2 : (flB.toNat &&& 32) ≠ 0
        · simp only [if_pos h2] at hdec2 ⊢
          obtain ⟨⟨rs1_8, st3⟩, h, hk⟩ := hbind _ _ hdec2; exact ⟨rs1_8, st3, h, hk⟩
        · simp only [if_neg h2] at hdec2 ⊢; exact ⟨0, st2, rfl, hdec2⟩
  obtain ⟨rs1_8, st3, hrs1, hdec3⟩ := hrs1_ex
  -- Pull out rs2_8, st4
  have hrs2_ex : ∃ rs2_8 st4,
      (if (flB.toNat &&& 1) ≠ 0 then sgRegDecode (sgPrevRd acc) tReg st3 else some (0, st3)) = some (rs2_8, st4) ∧
      (do
        let (imm, st) ←
          if (flB.toNat &&& 14) ≠ 0 then do
            let (sym, st) ← sgHuffDec tImm st4
            let (imm0, st) ←
              if 128 < sym ∧ sym < 161 then do
                let (raw, st) ← sgReadBits (sym - 128) st
                some (sgSextNat raw (sym - 128), st)
              else if sym = 128 then none
              else some ((BitVec.ofNat 8 sym).signExtend 64, st)
            some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
          else some (0#64, st4)
        sgDecodeAux tTagCnts tReg tImm tagInfo f r st (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc)) = some out := by
    by_cases h8 : (flB.toNat &&& 1) ≠ 0
    · simp only [if_pos h8] at hdec3 ⊢
      obtain ⟨⟨rs2_8, st4⟩, h, hk⟩ := hbind _ _ hdec3; exact ⟨rs2_8, st4, h, hk⟩
    · simp only [if_neg h8] at hdec3 ⊢; exact ⟨0, st3, rfl, hdec3⟩
  obtain ⟨rs2_8, st4, hrs2, hdec4⟩ := hrs2_ex
  -- Pull out imm, st5
  have himm_ex : ∃ imm st5,
      (if (flB.toNat &&& 14) ≠ 0 then do
          let (sym, st) ← sgHuffDec tImm st4
          let (imm0, st) ←
            if 128 < sym ∧ sym < 161 then do
              let (raw, st) ← sgReadBits (sym - 128) st
              some (sgSextNat raw (sym - 128), st)
            else if sym = 128 then none
            else some ((BitVec.ofNat 8 sym).signExtend 64, st)
          some (imm0 <<< ((776 >>> (flB.toNat &&& 14)) % 64), st)
        else some (0#64, st4)) = some (imm, st5) ∧
      sgDecodeAux tTagCnts tReg tImm tagInfo f r st5 (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) = some out := by
    by_cases h16 : (flB.toNat &&& 14) ≠ 0
    · simp only [if_pos h16] at hdec4 ⊢
      obtain ⟨⟨sym, stA⟩, hs, hk1⟩ := hbind _ _ hdec4
      rw [hs, opt_bind_some]; dsimp only
      by_cases hw : 128 < sym ∧ sym < 161
      · simp only [if_pos hw] at hk1 ⊢
        obtain ⟨⟨raw, stB⟩, hr, hk2⟩ := hbind _ _ hk1
        rw [hr, opt_bind_some]; dsimp only
        exact ⟨_, stB, rfl, hk2⟩
      · simp only [if_neg hw] at hk1 ⊢
        by_cases h128 : sym = 128
        · simp only [if_pos h128] at hk1; cases hk1
        · simp only [if_neg h128] at hk1 ⊢
          exact ⟨_, stA, rfl, hk1⟩
    · simp only [if_neg h16] at hdec4 ⊢; exact ⟨0#64, st4, rfl, hdec4⟩
  obtain ⟨imm, st5, himm, hdec5⟩ := himm_ex
  exact ⟨rd8, st2, rs1_8, st3, rs2_8, st4, imm, st5, hrd, hrs1, hrs2, himm, hdec5⟩

-- The two offsets may wrap as unsigned words. Prove the equalities modulo
-- 2^64 before instantiating the symbolic state.
private theorem sg_op_address (i : Nat) :
    BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + i) + signExtend12 56#12 =
    BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + i)) := by
  rw [← Nat.add_assoc, BitVec.ofNat_add, add_right_comm,
      show BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG) + signExtend12 56#12 =
        BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_TAG_INFO) from by decide,
      BitVec.ofNat_add (SG_VM_DATA_BASE + SG_OFF_TAG_INFO) i]

private theorem sg_flag_address (i : Nat) :
    BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + i) + signExtend12 138#12 =
    BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + (SG_FLAG_BIAS + i))) := by
  rw [← Nat.add_assoc SG_OFF_TAG_INFO, ← Nat.add_assoc SG_VM_DATA_BASE, BitVec.ofNat_add,
      add_right_comm,
      show BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG) + signExtend12 138#12 =
        BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + SG_FLAG_BIAS)) from by decide,
      BitVec.ofNat_add (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + SG_FLAG_BIAS)) i]

theorem sg_step_boot_loop {h0 : MachineState} :
    ∀ (fuel rem : Nat) (h : MachineState) (acc : List (Option Word)) (st : SgBitSt) (out : List (Option Word)),
      acc.length + rem = SG_N_UOPS →
      sgDecodeAux sgTTagCnts sgTReg sgTImm sgTagInfo fuel rem st acc = some out →
      SgBootInv h h0 acc st →
      (h.pc = SG_PV 92 ∨ h.pc = SG_PV 3 ∧ 0 < rem) →
      ∃ h' k st', k ≤ 1320 * (fuel + 1) ∧ Steps emuSignImage h k k h' ∧
        h'.pc = SG_PV 93 ∧
        SgBootInv h' h0 out.reverse st' ∧ out.length = SG_N_UOPS ∧ st'.pos = SG_BLOB_PAD_LEN := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem h acc st out hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec
      have hpos : st.pos = SG_BLOB_PAD_LEN := by
        by_contra hn
        rw [if_neg hn] at hdec; cases hdec
      rw [if_pos hpos] at hdec; cases hdec
      have hpc : h.pc = SG_PV 92 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 93 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, st, by omega, st1, h1_pc, ?_, by simp; omega, hpos⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, blob := hinv.blob,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, pre0 := hinv.pre0, outM := hinv.outM }
    | succ r => rw [sgDecodeAux_zero_succ] at hdec; cases hdec
  | succ f ih =>
    intro rem h acc st out hsum hdec hinv hpc
    cases rem with
    | zero =>
      rw [sgDecodeAux_zero] at hdec
      have hpos : st.pos = SG_BLOB_PAD_LEN := by
        by_contra hn
        rw [if_neg hn] at hdec; cases hdec
      rw [if_pos hpos] at hdec; cases hdec
      have hpc : h.pc = SG_PV 92 := hpc.resolve_right (by simp)
      have st1 := sgVmBlk b_sg_bl_chk (by decide) h hpc trivial
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 93 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have heq : acc.length = SG_N_UOPS := by omega
        rw [heq]; decide
      refine ⟨h1, 1, st, by omega, st1, h1_pc, ?_, by simp; omega, hpos⟩
      rw [List.reverse_reverse]
      exact { lenLe := hinv.lenLe, sp := hinv.sp, s0 := hinv.s0, s1 := hinv.s1, blob := hinv.blob,
              bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 },
              uops := hinv.uops, zeroTail := hinv.zeroTail, pre0 := hinv.pre0, outM := hinv.outM }
    | succ r =>
      have hlen : acc.length < SG_N_UOPS := by omega
      set h1 := b_sg_bl_chk.res.toState h
      have h1_pc : h1.pc = SG_PV 3 := by
        simp only [h1, Result.toState_pc, b_sg_bl_chk.res, E.eval, CmpOp.eval, hinv.s0, hinv.s1]
        have hult : BitVec.ult (SG_VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
            (0xfd6f78#64) = true := by
          simp only [BitVec.ult, SG_VM_UOPS, SG_N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq]
          simp only [SG_N_UOPS] at hlen; omega
        rw [hult]; decide
      have hchk : ∃ c, c ≤ 1 ∧ Steps emuSignImage h c c h1 := by
        rcases hpc with hp | ⟨hp, _⟩
        · exact ⟨1, le_rfl, sgVmBlk b_sg_bl_chk (by decide) h hp trivial⟩
        · have heq : h = h1 := by
            exact ShrincsGolfCandidate.M167_2832.Machine.Rv.MachineState.ext'
              (by funext r; cases r <;> rfl) rfl rfl (hp.trans h1_pc.symm) rfl rfl rfl rfl
          exact ⟨0, by decide, by rw [← heq]; exact Steps.refl h⟩
      obtain ⟨kchk, hkchk, st_chk1⟩ := hchk
      rw [sgDecodeAux_succ] at hdec
      cases htag : sgHuffDecOrd sgTTagCnts st with
      | none => rw [htag] at hdec; cases hdec
      | some pt =>
        rcases pt with ⟨tid, st1⟩
        rw [htag, opt_bind_some] at hdec; dsimp only at hdec
        cases hop : sgTagInfo[tid]? with
        | none => rw [hop] at hdec; cases hdec
        | some opB =>
          rw [hop, opt_bind_some] at hdec
          cases hfl : sgTagInfo[SG_FLAG_BIAS + tid]? with
          | none => rw [hfl] at hdec; cases hdec
          | some flB =>
            rw [hfl, opt_bind_some] at hdec
            have st2 := sgVmBlk b_sg_bl_tag (by decide) h1 h1_pc trivial
            set h2 := b_sg_bl_tag.res.toState h1
            have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG) := by
              change h.getReg .x2 + BitVec.ofNat 64 SG_OFF_T_TAG = _
              rw [hinv.sp]; decide
            have h2_bs : SgBitStAt h2 st :=
              { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4, a2 := hinv.bs.a2 }
            have htag_m : sgHuffDecAux true [] ((vmSgData.drop SG_OFF_T_TAG).take SG_MAX_HLEN) 0 0 st = some (tid, st1) := htag
            obtain ⟨h3, kt, hkt, st3, h3_pc, h3_a3, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
              step_huff_dec true SG_OFF_T_TAG SG_MAX_HLEN (by rw [vmSgData_len]; decide) (by decide)
                sumBytes_tTag (fun _ => by rw [vmSgData_len]; decide) (predValid (s := h2) (i := acc.length) (by omega) hinv.s0) (retpc := SG_PV 5) (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag_m rfl h2_a0 rfl (by decide)
            simp only [↓reduceIte] at h3_a3
            let h4 := h3
            have htid_tag : SG_FLAG_BIAS + tid < sgTagInfo.length := by
              have := (List.getElem?_eq_some_iff.mp hfl).1; exact this
            have hti_len : sgTagInfo.length = SG_OFF_BS - SG_OFF_TAG_INFO := by
              decide +kernel
            have h4_t0 : h4.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + tid)  := h3_a3.1
            have h4_blob : SgBlobAt h4 := hinv.blob.of_mem_eq (h' := h4) h3_mem
            have h_op_at : vmSgData[SG_OFF_TAG_INFO + tid]? = some opB := by
              have hlt : tid < SG_OFF_BS - SG_OFF_TAG_INFO := by omega
              rw [← hop]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
            have h_fl_at : vmSgData[SG_OFF_TAG_INFO + (SG_FLAG_BIAS + tid)]? = some flB := by
              have hlt : SG_FLAG_BIAS + tid < SG_OFF_BS - SG_OFF_TAG_INFO := by omega
              rw [← hfl]; unfold sgTagInfo; rw [List.getElem?_take_of_lt hlt, List.getElem?_drop]
            have h5_st : Steps emuSignImage h4 1 1 (h4.setReg .x25 (BitVec.ofNat 64 opB.toNat) |>.setPC (SG_PV 6)) := by
              have haddr : h4.getReg .x13 + signExtend12 56#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + tid)) := by
                rw [h4_t0, sg_op_address]
              have hval : h4.getByte (h4.getReg .x13 + signExtend12 56#12) = opB := by
                rw [haddr, h4_blob (SG_OFF_TAG_INFO + tid) (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)]
                exact Option.some.inj ((List.getElem?_eq_getElem (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)).symm.trans h_op_at)
              have hv : accessValid (h4.getReg .x13 + signExtend12 56#12) 1 = true := by
                rw [haddr]; exact blob_addr_valid (SG_OFF_TAG_INFO + tid) (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)
              have hf : fetch emuSignImage h4 = some (.base (.LBU .x25 .x13 56#12)) := by rw [sgVm_fetch_word 5 0x0386cc83#32 (by decide) h4 h3_pc]; rfl
              have st := sg_Steps_of_lbu hf hv
              rw [hval] at st
              have hz : opB.zeroExtend 64 = BitVec.ofNat 64 opB.toNat := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := opB.isLt; omega : opB.toNat < 2 ^ 64)]
              rw [hz] at st
              have hpc10 : h4.pc + 4#64 = SG_PV 6 := by change h3.pc + 4#64 = SG_PV 6; rw [h3_pc]; decide
              rw [hpc10] at st; exact st
            set h5 := (h4.setReg .x25 (BitVec.ofNat 64 opB.toNat)).setPC (SG_PV 6)
            have h6_st : Steps emuSignImage h5 1 1 (h5.setReg .x24 (flB.signExtend 64) |>.setPC (SG_PV 7)) := by
              have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (SG_VM_DATA_BASE + SG_OFF_T_TAG + tid) := by
                simp only [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : Reg.x25 ≠ .x13), h4_t0]
              have haddr : h5.getReg .x13 + signExtend12 138#12 = BitVec.ofNat 64 (SG_VM_DATA_BASE + (SG_OFF_TAG_INFO + (SG_FLAG_BIAS + tid))) := by
                rw [h5_t0, sg_flag_address]
              have hval : h5.getByte (h5.getReg .x13 + signExtend12 138#12) = flB := by
                change h4.getByte (h5.getReg .x13 + signExtend12 138#12) = flB
                rw [haddr, h4_blob (SG_OFF_TAG_INFO + (SG_FLAG_BIAS + tid)) (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)]
                exact Option.some.inj ((List.getElem?_eq_getElem (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)).symm.trans h_fl_at)
              have hv : accessValid (h5.getReg .x13 + signExtend12 138#12) 1 = true := by
                rw [haddr]; exact blob_addr_valid (SG_OFF_TAG_INFO + (SG_FLAG_BIAS + tid)) (by rw [vmSgData_len]; unfold SG_OFF_TAG_INFO SG_OFF_BS at hti_len; unfold SG_OFF_TAG_INFO; omega)
              have hf : fetch emuSignImage h5 = some (.base (.LB .x24 .x13 138#12)) := by rw [sgVm_fetch_word 6 0x08a68c03#32 (by decide) h5 rfl]; rfl
              have st := Steps.of_lb hf hv
              rw [hval] at st
              have hpc11 : h5.pc + 4#64 = SG_PV 7 := by change SG_PV 6 + 4#64 = SG_PV 7; decide
              rw [hpc11] at st; exact st
            set h6 := (h5.setReg .x24 (flB.signExtend 64)).setPC (SG_PV 7)
            have st7 := sgVmBlk b_sg_bl_lz_chk (by decide) h6 rfl trivial
            set h7 := b_sg_bl_lz_chk.res.toState h6
            have h7_inv : SgBootInv h7 h0 acc st1 := {
              lenLe := hinv.lenLe
              sp := h3_boot.1.trans hinv.sp
              s0 := h3_boot.2.1.trans hinv.s0
              s1 := h3_boot.2.2.1.trans hinv.s1
              blob := hinv.blob.of_mem_eq (h' := h7) h3_mem
              bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt,
                      remLe := h3_bs.remLe, s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4, a2 := h3_bs.a2 }
              uops := fun i hi => (h3_mem _).trans (hinv.uops i hi)
              zeroTail := fun i hi1 hi2 => (h3_mem _).trans (hinv.zeroTail i hi1 hi2)
              pre0 := (h3_mem _).trans hinv.pre0
              outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
            have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
              simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
            have h7_s8 : h7.getReg .x24 = flB.signExtend 64 := h6_s8
            have h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
              change h6.getReg .x25 = _
              simp [h6, h5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne, MachineState.getReg_setReg_eq]
            have st_pre : Steps emuSignImage h (kchk + 2 + kt + 1 + 1 + 1) (kchk + 2 + kt + 1 + 1 + 1) h7 :=
              Steps.of_eq (((((st_chk1.trans st2).trans st3).trans h5_st).trans h6_st).trans st7)
                (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res])
                (by dsimp only [b_sg_bl_tag.res, b_sg_bl_lz_chk.res])
            by_cases hfl_hi : (flB.toNat &&& 128) ≠ 0
            · -- LZ / SKIP branch
              rw [if_pos hfl_hi] at hdec
              · cases hrb : sgReadBits (flB.toNat &&& 15) st1 with
                | none => rw [hrb] at hdec; cases hdec
                | some prb =>
                  rcases prb with ⟨d0, st2⟩
                  rw [hrb, opt_bind_some] at hdec; dsimp only at hdec
                  have h7_pc : h7.pc = SG_PV 8 := by
                    simp only [h7, Result.toState_pc, b_sg_bl_lz_chk.res, E.eval, CmpOp.eval, h6_s8]
                    rw [signExtend_byte_bge_zero flB, decide_eq_false (by omega)]; decide
                  have st_dc := sgVmBlk b_sg_lz_dist_call (by decide) h7 h7_pc trivial
                  set hdc := b_sg_lz_dist_call.res.toState h7
                  have hdc_a0 : hdc.getReg .x10 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                    change h7.getReg .x24 &&& 15#64 = _; rw [h7_s8]; exact signExtend_byte_and_15 flB
                  have hdc_bs : SgBitStAt hdc st1 :=
                    { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt,
                      remLe := h7_inv.bs.remLe, s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4, a2 := h7_inv.bs.a2 }
                  have hdb_le : (flB.toNat &&& 15) ≤ 15 := by have := Nat.and_lt_two_pow flB.toNat (n := 4) (by decide : 15 < 2 ^ 4); omega
                  obtain ⟨hd, krb, hkrb, st_rb, hd_pc, hd_a0, hd_lt, hd_bs, hd_boot, hd_mem⟩ :=
                    step_read_bits (retpc := SG_PV 10) (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a0 rfl (by decide)
                  have hd_s9 : hd.getReg .x25 = BitVec.ofNat 64 opB.toNat := hd_boot.2.2.2.2.2.trans h7_s9
                  have hd_s8 : hd.getReg .x24 = flB.signExtend 64 := hd_boot.2.2.2.2.1.trans h7_s8
                  have st_sh := sgVmBlk b_sg_lz_sh (by decide) hd hd_pc trivial
                  set hsh := b_sg_lz_sh.res.toState hd
                  have hd0_lt : d0 < 2 ^ 15 := lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) hdb_le)
                  have hsh_a1 : hsh.getReg .x11 = BitVec.ofNat 64 (8 * d0) := by
                    change hd.getReg .x11 <<< ((3#64 : Word).toNat % 64) = _
                    rw [hd_a0]
                    have h3m : ((3#64 : Word).toNat % 64) = 3 := by decide
                    rw [h3m]; apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
                    omega
                  have hsh_a2 : hsh.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := by
                    change hd.getReg .x25 &&& 15#64 = _; rw [hd_s9]; exact op_and_15 opB
                  by_cases hop0 : (opB.toNat &&& 15) = 0
                  · -- SKIP branch
                    rw [if_pos hop0] at hdec
                    by_cases hgt : d0 + 1 > r + 1
                    · rw [if_pos hgt] at hdec; cases hdec
                    · rw [if_neg hgt] at hdec
                      have hsh_pc : hsh.pc = NAT_PC_skip := by
                        simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, op_and_15, hop0]
                        decide
                      have st_sk := symRun_sound b_sg_skip codeAt_sg_skip hsh hsh_pc trivial
                      set hsk := b_sg_skip.res.toState hsh
                      have hsk_s0 : hsk.getReg .x8 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length + (d0 + 1))) := by
                        change (hd.getReg .x8 + hsh.getReg .x11) + 8#64 = _
                        rw [hd_boot.2.1.trans h7_inv.s0, hsh_a1, BitVec.add_assoc, BitVec.add_assoc]; congr 1
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      have hsk_inv : SgBootInv hsk h0 (List.replicate (d0 + 1) none ++ acc) st2 := {
                        lenLe := by simp; omega
                        sp := hd_boot.1.trans h7_inv.sp
                        s0 := by rw [List.length_append, List.length_replicate, Nat.add_comm]; exact hsk_s0
                        s1 := hd_boot.2.2.1.trans h7_inv.s1
                        blob := h7_inv.blob.of_mem_eq (h' := hsk) hd_mem
                        bs := { posLe := hd_bs.posLe, bsEq := hd_bs.bsEq, bufLt := hd_bs.bufLt,
                                remLe := hd_bs.remLe, s2 := hd_bs.s2, s3 := hd_bs.s3, s4 := hd_bs.s4, a2 := by rw [← hop0]; exact hsh_a2 }
                        uops := fun i hi => by
                          change hd.getMem _ = _
                          rw [hd_mem, List.getD_eq_getElem?_getD, opt_getD_replicate_append]
                          by_cases hlt : i < acc.length
                          · rw [if_pos hlt, ← List.getD_eq_getElem?_getD]; exact h7_inv.uops i hlt
                          · rw [if_neg hlt]; simp only [optWordVal]
                            exact h7_inv.zeroTail i (by omega) (by simp at hi; omega)
                        zeroTail := fun i hi1 hi2 => by
                          change hd.getMem _ = _
                          rw [hd_mem]; exact h7_inv.zeroTail i (by simp at hi1; omega) hi2
                        pre0 := (hd_mem _).trans h7_inv.pre0
                        outM := fun a ha => (hd_mem a).trans (h7_inv.outM a ha) }
                      obtain ⟨hf', kf, stf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                        ih (r + 1 - (d0 + 1)) hsk (List.replicate (d0 + 1) none ++ acc) st2 out
                          (by simp; omega) hdec hsk_inv (.inl rfl)
                      exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + 2 + krb + 3 + 3 + kf, stf, by omega,
                        Steps.of_eq (((((st_pre.trans st_dc).trans st_rb).trans st_sh).trans st_sk).trans st_f)
                          (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_skip.res])
                          (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_skip.res]),
                        hf_pc, hf_inv, hf_len⟩
                  · -- Biased LZ branch
                    rw [if_neg hop0] at hdec
                    by_cases hbad : (opB.toNat &&& 15) > r + 1 ∨ d0 + 1 = 0 ∨ d0 + 1 > acc.length
                    · rw [if_pos hbad] at hdec; cases hdec
                    · rw [if_neg hbad] at hdec
                      set bias : Word := (BitVec.ofNat 64 (opB.toNat >>> 4) <<< 35) |||
                        (BitVec.ofNat 64 (flB.toNat &&& 64) <<< ((flB.toNat ||| 5) % 64))
                      cases hlz : sgLzCopy bias (opB.toNat &&& 15) (d0 + 1) acc with
                      | none => rw [hlz] at hdec; cases hdec
                      | some acc' =>
                        rw [hlz, opt_bind_some] at hdec
                        have hop_lt : (opB.toNat &&& 15) < 16 := Nat.and_lt_two_pow _ (n := 4) (by decide : 15 < 2 ^ 4)
                        have hsh_pc : hsh.pc = SG_PV 13 := by
                          simp only [hsh, Result.toState_pc, b_sg_lz_sh.res, E.eval, BinOp.eval, CmpOp.eval, hd_s9, op_and_15]
                          rw [beq_eq_false_iff_ne.mpr (bne_iff_ne.mp (bv_ofNat_bne_zero hop0 (by omega)))]; decide
                        have st_bi := sgVmBlk b_sg_lz_bias (by decide) hsh hsh_pc trivial
                        set hbi := b_sg_lz_bias.res.toState hsh
                        have hbi_t0 : hbi.getReg .x5 = SG_VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) + 8#64 := by
                          change hd.getReg .x8 - hsh.getReg .x11 = _
                          rw [hd_boot.2.1.trans h7_inv.s0, hsh_a1]
                          apply BitVec.eq_of_toNat_eq
                          simp only [SG_VM_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                          omega
                        have hbi_t2 : hbi.getReg .x7 = bias := by
                          change (((hd.getReg .x25 &&& 0xfffffffffffffff0#64) <<< ((31#64 : Word).toNat % 64)) |||
                            ((hd.getReg .x24 &&& 64#64) <<< ((hd.getReg .x24 ||| 5#64).toNat % 64))) = bias
                          rw [hd_s9, hd_s8]; exact sg_lz_bias_eq opB flB
                        have hbi_s9 : hbi.getReg .x12 = BitVec.ofNat 64 (opB.toNat &&& 15) := hsh_a2
                        have hbi_inv : SgBootInv hbi h0 acc st2 (opB.toNat &&& 15) := {
                          lenLe := h7_inv.lenLe
                          sp := hd_boot.1.trans h7_inv.sp
                          s0 := hd_boot.2.1.trans h7_inv.s0
                          s1 := hd_boot.2.2.1.trans h7_inv.s1
                          blob := h7_inv.blob.of_mem_eq (h' := hbi) hd_mem
                          bs := { posLe := hd_bs.posLe, bsEq := hd_bs.bsEq, bufLt := hd_bs.bufLt,
                                  remLe := hd_bs.remLe, s2 := hd_bs.s2, s3 := hd_bs.s3, s4 := hd_bs.s4, a2 := hbi_s9 }
                          uops := fun i hi => (hd_mem _).trans (h7_inv.uops i hi)
                          zeroTail := fun i hi1 hi2 => (hd_mem _).trans (h7_inv.zeroTail i hi1 hi2)
                          pre0 := (hd_mem _).trans h7_inv.pre0
                          outM := fun a ha => (hd_mem a).trans (h7_inv.outM a ha) }
                        obtain ⟨hcp, kcp, hkcp, st_cp, hcp_pc, hcp_inv⟩ :=
                          step_lz_cp bias (d0 + 1) (by omega) (opB.toNat &&& 15) hbi acc acc' st2
                            (by omega) (by omega) (by omega) (by omega) hlz hbi_inv rfl hbi_t0 hbi_t2 hbi_s9
                        have hlen' := sgLzCopy_dist_le bias (opB.toNat &&& 15) (d0 + 1) acc acc' hlz
                        obtain ⟨hf', kf, stf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                          ih (r + 1 - (opB.toNat &&& 15)) hcp acc' st2 out (by omega) hdec hcp_inv (.inl hcp_pc)
                        exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + 2 + krb + 3 + 7 + kcp + kf, stf, by omega,
                          Steps.of_eq ((((((st_pre.trans st_dc).trans st_rb).trans st_sh).trans st_bi).trans st_cp).trans st_f)
                            (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_lz_bias.res])
                            (by dsimp only [b_sg_lz_dist_call.res, b_sg_lz_sh.res, b_sg_lz_bias.res]),
                          hf_pc, hf_inv, hf_len⟩
            · -- LIT branch
              obtain ⟨rd8, st2, rs1_8, st3, rs2_8, st4, imm, st5, hrd_c, hrs1_c, hrs2_c, himm_c, hdec'⟩ :=
                sgDecodeAux_lit_split sgTTagCnts sgTReg sgTImm sgTagInfo f r st1 acc opB flB out hfl_hi hdec
              have hfl_lo : (flB.toNat &&& 128) = 0 := by omega
              have h7_pc : h7.pc = SG_PV 55 := by
                simp only [h7, Result.toState_pc, b_sg_bl_lz_chk.res, E.eval, CmpOp.eval, h6_s8]
                rw [signExtend_byte_bge_zero flB, decide_eq_true hfl_lo]; decide
              have h7_s8' : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat := by
                rw [h7_s8]; exact signExtend_byte_eq_ofNat flB hfl_lo
              obtain ⟨hlit, klit, hklit, st_lit, hlit_pc, hlit_inv⟩ :=
                step_boot_lit hlen h7_inv h7_pc h7_s8' h7_s9 hfl_lo hrd_c hrs1_c hrs2_c himm_c
              obtain ⟨hf', kf, stf, hkf, st_f, hf_pc, hf_inv, hf_len⟩ :=
                ih r hlit (some (sgPackUop opB.toNat rd8 rs1_8 rs2_8 imm) :: acc) st5 out
                  (by simp; omega) hdec' hlit_inv (.inl hlit_pc)
              exact ⟨hf', (kchk + 2 + kt + 1 + 1 + 1) + klit + kf, stf, by omega,
                (st_pre.trans st_lit).trans st_f, hf_pc, hf_inv, hf_len⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
