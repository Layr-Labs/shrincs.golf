import ShrincsGolfCandidate.Cubic3S.Machine.FtsVerifyBlocks

namespace ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire hiding mkQuery packWords unpackWord packWords_toNat unpackWord_packWords
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain

/-! ============================================================================
    5. Stage Proofs: Prologue, Terminal `SdT2`, `16` Mid Rows, Upper `u = 3` + Epi
    ============================================================================ -/

private theorem sp_add_neg_toNat (sp off : Word) (hsp : 64 ≤ sp.toNat)
    (hoff1 : 18446744073709551552 ≤ off.toNat) (hoff2 : off.toNat ≤ 18446744073709551608) :
    (sp + off).toNat = sp.toNat - (18446744073709551616 - off.toNat) := by
  have hlt := sp.isLt
  have hlt2 := off.isLt
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, h64]
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_ofNat_add_neg1 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 18446744073709551616) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hneg : (0xffffffffffffffff#64 : Word).toNat = 18446744073709551615 := rfl
  rw [BitVec.toNat_add, hneg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
    Nat.mod_eq_of_lt (by omega : n < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : n - 1 < 18446744073709551616),
    Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv_ofNat_shl2 (n : Nat) (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n <<< (2 : Nat)) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have h60 : (2 : Nat) ^ 60 = 1152921504606846976 := rfl
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    h64, Nat.mod_eq_of_lt (by omega : n < 18446744073709551616), Nat.shiftLeft_eq,
    show (2 : Nat) ^ 2 = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 200000 in
private theorem fvPrologue_steps (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (sp : Word)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = VR_PC_fts_ver_all) (hxs2 : s.getReg .x2 = sp)
    (hro : RoDataAt s) (hdig : DigFtsAt s pos path53) (hrk : FtsRanksAt s midRanks termRank) :
    ∃ u : MachineState,
      Steps verifyImage s 27 27 u ∧
      u.pc = 0x18f0#64 ∧
      u.getReg .x4 = BitVec.ofNat 64 pos ∧
      u.getReg .x8 = BitVec.ofNat 64 (path53 % 4) ∧
      u.getReg .x9 = BitVec.ofNat 64 ((path53 / 4) % W_FULL) ∧
      u.getReg .x10 = 4#64 ∧
      u.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64 ∧
      u.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
      FtsSavedFrame s u sp ∧
      RegsPreserved fvProClob s u ∧
      MemEqOutside [(sp.toNat - 64, sp.toNat)] s u := by
  have sp_valid : ∀ off : Word, 18446744073709551552 ≤ off.toNat → off.toNat ≤ 18446744073709551600 →
      off.toNat % 8 = 0 → accessValid (sp + off) 8 = true := by
    intro off hoff1 hoff2 _
    apply accessValid_of_nat _ 8
    · have hsp1 := hsp.1; have hsp2 := hsp.2.1
      rw [sp_add_neg_toNat sp off (by omega) hoff1 (by omega)]
      unfold RODATA_LO MEMORY_BYTES at *; omega
    · have hsp1 := hsp.1; have hsp3 := hsp.2.2
      rw [sp_add_neg_toNat sp off (by omega) hoff1 (by omega)]
      omega
  have hobl0a : fvSymPro0a.res.obligs s := by
    simp only [Result.obligs, fvSymPro0a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hxs2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact sp_valid _ (by decide) (by decide) (by decide)
  obtain ⟨u0a, hu0a⟩ : ∃ u0a, u0a = fvSymPro0a.res.st.toState s (fvSymPro0a.res.pc.eval s) := ⟨_, rfl⟩
  have hst0a : Steps verifyImage s fvSymPro0a.res.steps fvSymPro0a.res.cycles u0a :=
    hu0a ▸ symRun_sound fvSymPro0a (fv_code_sub (lo := 0) (len := 8) (by decide)) s hpc hobl0a
  have hu0apc : u0a.pc = 0x18a4#64 := by simp only [hu0a, SymState.toState_pc, fvSymPro0a.res, E.eval]
  have hmem0a : MemEqOutside [(sp.toNat - 64, sp.toNat)] s u0a :=
    hu0a ▸ SymState.memEqOutside (ranges := [(sp.toNat - 64, sp.toNat)]) s (fvSymPro0a.res.pc.eval s) (by
      intro kv hkv addr had
      have hdisj := had (sp.toNat - 64, sp.toNat) List.mem_cons_self
      simp only [fvSymPro0a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      have hsp1 := hsp.1
      have hkill : ∀ off : Word, addr = sp + off → 18446744073709551552 ≤ off.toNat →
          off.toNat ≤ 18446744073709551600 → False := by
        intro off heq h1 h2
        rw [heq, sp_add_neg_toNat sp off (by omega) h1 (by omega)] at hdisj
        omega
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact fun heq => hkill _ (by simpa only [Addr.eval, E.eval, hxs2] using heq) (by decide) (by decide))
  have hsf0a : FtsSavedFrame s u0a sp := by
    have h2 : u0a.getReg .x2 = sp + 0xffffffffffffffc0#64 := by
      simp only [hu0a, SymState.toState_getReg, fvSymPro0a.res, RegFile.get, E.eval, BinOp.eval, hxs2]
    have hne : ∀ (a b : Word), (a == b) = false → sp + a ≠ sp + b := fun a b h heq => by
      have h1 : a = b := (word_add_eq_iff sp a b).mp heq
      subst h1; simp at h
    have hstep : ∀ (off : Word), u0a.getMem (sp + off) =
        if sp + off = sp + 0xfffffffffffffff0#64 then s.getReg .x21
        else if sp + off = sp + 0xffffffffffffffe8#64 then s.getReg .x20
        else if sp + off = sp + 0xffffffffffffffe0#64 then s.getReg .x19
        else if sp + off = sp + 0xffffffffffffffd8#64 then s.getReg .x18
        else if sp + off = sp + 0xffffffffffffffd0#64 then s.getReg .x9
        else if sp + off = sp + 0xffffffffffffffc8#64 then s.getReg .x8
        else if sp + off = sp + 0xffffffffffffffc0#64 then s.getReg .x1
        else s.getMem (sp + off) := fun off => by
      rw [hu0a, SymState.toState_getMem]
      simp only [fvSymPro0a.res, memEval, Addr.eval, E.eval, hxs2]
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep]; repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 8#64 : Word) = 0xffffffffffffffc8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 16#64 : Word) = 0xffffffffffffffd0#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 24#64 : Word) = 0xffffffffffffffd8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 32#64 : Word) = 0xffffffffffffffe0#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 40#64 : Word) = 0xffffffffffffffe8#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
    · rw [BitVec.add_assoc, show (0xffffffffffffffc0#64 + 48#64 : Word) = 0xfffffffffffffff0#64 from rfl, hstep]
      repeat' first | rw [if_pos rfl] | rw [if_neg (hne _ _ rfl)]
  have hdig0 : u0a.getMem 0x1240#64 = s.getMem ADDR_DIG := by
    rw [ADDR_DIG]; apply hmem0a
    intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
    rw [show (0x1240#64 : Word).toNat = 0x1240 from rfl]; omega
  have hdig8 : u0a.getMem 0x1248#64 = s.getMem (ADDR_DIG + 8#64) := by
    rw [show (ADDR_DIG + 8#64) = 0x1248#64 from rfl]; apply hmem0a
    intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
    rw [show (0x1248#64 : Word).toNat = 0x1248 from rfl]; omega
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = fvSymPro0b.res.st.toState u0a (fvSymPro0b.res.pc.eval u0a) := ⟨_, rfl⟩
  have hst0b : Steps verifyImage u0a fvSymPro0b.res.steps fvSymPro0b.res.cycles u0 :=
    hu0 ▸ symRun_sound fvSymPro0b (fv_code_sub (lo := 8) (len := 12) (by decide)) u0a hu0apc trivial
  have hu0pc : u0.pc = 0x18d4#64 := by simp only [hu0, SymState.toState_pc, fvSymPro0b.res, E.eval]
  have hmem0b : ∀ a, u0.getMem a = u0a.getMem a := hu0 ▸ SymState.memEq_of_nil fvMemPro0b u0a (fvSymPro0b.res.pc.eval u0a)
  have hu0_5 : u0.getReg .x5 = 0x1280#64 := by
    simp only [hu0, SymState.toState_getReg, fvSymPro0b.res, RegFile.get, E.eval]
  have hu0_4 : u0.getReg .x4 = BitVec.ofNat 64 pos := by
    simp only [hu0, SymState.toState_getReg, fvSymPro0b.res, RegFile.get, E.eval, BinOp.eval, hdig0]
    exact hdig.2.2.1
  have hu0_path : ((u0a.getMem 0x1248#64 <<< 11) >>> 11) = BitVec.ofNat 64 path53 := by
    rw [hdig8]; exact hdig.2.2.2
  have h11 : ((11#64 : Word).toNat % 64) = 11 := rfl
  have h2  : ((2#64 : Word).toNat % 64) = 2 := rfl
  have h53_64 : path53 < 2 ^ 64 := by
    have hp := hdig.2.1
    have h53 : (2 : Nat) ^ 53 = 9007199254740992 := rfl
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    omega
  have hu0_23 : u0.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := by
    simp only [hu0, SymState.toState_getReg, fvSymPro0b.res, RegFile.get, E.eval, BinOp.eval, h11, h2, hu0_path]
    exact bv_shr_ofNat h53_64
  have hu0_8 : u0.getReg .x8 = BitVec.ofNat 64 (path53 % 4) := by
    simp only [hu0, SymState.toState_getReg, fvSymPro0b.res, RegFile.get, E.eval, BinOp.eval, h11, hu0_path]
    exact bv_and_mask_ofNat h53_64 (k := 2) rfl (by decide)
  have hu0_9 : u0.getReg .x9 = BitVec.ofNat 64 ((path53 / 4) % W_FULL) := by
    simp only [hu0, SymState.toState_getReg, fvSymPro0b.res, RegFile.get, E.eval, BinOp.eval, h11, h2, hu0_path]
    have hp2 : (2 : Nat) ^ 2 = 4 := rfl
    have hwf : W_FULL = 512 := rfl
    rw [bv_shr_ofNat h53_64, hp2, hwf]
    exact bv_and_mask_ofNat (lt_of_le_of_lt (Nat.div_le_self _ _) h53_64) (k := 9) rfl (by decide)
  have hf20 : fetch verifyImage u0 = some (.base (.LBU .x5 .x5 16#12)) := by
    rw [CodeAt.fetch_at codeAt_fts 20 0x0102c283#32 rfl u0 (by rw [hu0pc, VR_PC_fts_ver_all]; rfl)]
    rfl
  have hv20 : accessValid (u0.getReg .x5 + signExtend12 16#12) 1 = true := by
    rw [hu0_5]; decide
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = (u0.setReg .x5 ((u0.getByte (u0.getReg .x5 + signExtend12 16#12)).zeroExtend 64)).setPC (u0.pc + 4#64) := ⟨_, rfl⟩
  have hst20 : Steps verifyImage u0 1 1 u1 := hu1 ▸ Steps.of_lbu hf20 hv20
  have hu1pc : u1.pc = 0x18d8#64 := by rw [hu1]; change u0.pc + 4#64 = 0x18d8#64; rw [hu0pc]; rfl
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 termRank.val := by
    have hb : u0.getByte (u0.getReg .x5 + signExtend12 16#12) = BitVec.ofNat 8 termRank.val := by
      have ha : u0.getReg .x5 + signExtend12 16#12 = ADDR_RANKS + 16#64 := by rw [hu0_5, ADDR_RANKS]; rfl
      rw [ha]
      have hgb : u0.getByte (ADDR_RANKS + 16#64) = s.getByte (ADDR_RANKS + 16#64) := by
        apply MemEqOutside.getByte (fun a ha => (hmem0b a).trans (hmem0a a ha))
          (fun rng hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ⟨by omega, hsp.2.2⟩)
        intro rng hrng
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        have hval : (ADDR_RANKS + 16#64 : Word).toNat = 0x1290 := rfl
        rw [hval]; omega
      exact hgb.trans hrk.2
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x5) (by decide), hb]
    apply BitVec.eq_of_toNat_eq
    have ht := termRank.isLt
    unfold N_TERM at ht
    have h8 : (2 : Nat) ^ 8 = 256 := rfl
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    change ((BitVec.ofNat 8 termRank.val).setWidth 64).toNat = (BitVec.ofNat 64 termRank.val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8, h64,
      Nat.mod_eq_of_lt (by omega : termRank.val < 256),
      Nat.mod_eq_of_lt (by omega : termRank.val < 18446744073709551616)]
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = fvSymPro1.res.st.toState u1 (fvSymPro1.res.pc.eval u1) := ⟨_, rfl⟩
  have hst1 : Steps verifyImage u1 fvSymPro1.res.steps fvSymPro1.res.cycles u2 :=
    hu2 ▸ symRun_sound fvSymPro1 (fv_code_sub (lo := 21) (len := 4) (by decide)) u1 hu1pc trivial
  have hu2pc : u2.pc = 0x18e8#64 := by simp only [hu2, SymState.toState_pc, fvSymPro1.res, E.eval]
  have hu2_5 : u2.getReg .x5 = RODATA_BASE + BitVec.ofNat 64 (160 + 4 * termRank.val) := by
    simp only [hu2, SymState.toState_getReg, fvSymPro1.res, RegFile.get, E.eval, BinOp.eval, hu1_5, RODATA_BASE]
    have ht := termRank.isLt; unfold N_TERM at ht
    rw [show ((2#64 : Word).toNat % 64) = 2 from rfl, bv_ofNat_shl2 termRank.val (by omega)]
    apply BitVec.eq_of_toNat_eq
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have hc1 : (16776720#64 : Word).toNat = 16776720 := rfl
    have hc2 : (16776560#64 : Word).toNat = 16776560 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, hc1, hc2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
      Nat.mod_eq_of_lt (by omega : 4 * termRank.val < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : 160 + 4 * termRank.val < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : 4 * termRank.val + 16776720 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : 16776560 + (160 + 4 * termRank.val) < 18446744073709551616)]
    omega
  have hf25 : fetch verifyImage u2 = some (.base (.LWU .x18 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_fts 25 0x0002e903#32 rfl u2 (by rw [hu2pc, VR_PC_fts_ver_all]; rfl)]
    rfl
  have hv25 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    have hse : signExtend12 0#12 = 0#64 := rfl
    rw [hu2_5, hse, BitVec.add_zero]
    have ht := termRank.isLt; unfold N_TERM at ht
    have hto := roData_addr_toNat (160 + 4 * termRank.val) (by unfold RODATA_LEN; omega)
    exact accessValid_of_nat _ 4 (by rw [hto]; unfold RODATA_LO MEMORY_BYTES; omega)
      (by rw [hto]; unfold RODATA_LO; omega)
  obtain ⟨u3, hu3⟩ : ∃ u3, u3 = (u2.setReg .x18 ((u2.getWord32 (u2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u2.pc + 4#64) := ⟨_, rfl⟩
  have hst25 : Steps verifyImage u2 1 1 u3 := hu3 ▸ Steps.of_lwu hf25 hv25
  have hu3pc : u3.pc = 0x18ec#64 := by rw [hu3]; change u2.pc + 4#64 = 0x18ec#64; rw [hu2pc]; rfl
  obtain ⟨u, hu⟩ : ∃ u, u = fvSymPro2.res.st.toState u3 (fvSymPro2.res.pc.eval u3) := ⟨_, rfl⟩
  have hst2 : Steps verifyImage u3 fvSymPro2.res.steps fvSymPro2.res.cycles u :=
    hu ▸ symRun_sound fvSymPro2 (fv_code_sub (lo := 26) (len := 1) (by decide)) u3 hu3pc trivial
  have hupc : u.pc = 0x18f0#64 := by simp only [hu, SymState.toState_pc, fvSymPro2.res, E.eval]
  have hsteps : Steps verifyImage s 27 27 u :=
    Steps.of_eq (((((hst0a.trans hst0b).trans hst20).trans hst1).trans hst25).trans hst2) (by decide) (by decide)
  have hmem_0a_u : ∀ a, u.getMem a = u0a.getMem a := by
    intro a
    have hm1 := SymState.memEq_of_nil fvMemPro1 u1 (fvSymPro1.res.pc.eval u1) a
    have hm2 := SymState.memEq_of_nil fvMemPro2 u3 (fvSymPro2.res.pc.eval u3) a
    have h1 : u1.getMem a = u0a.getMem a := by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem0b a
    have h2 : u2.getMem a = u0a.getMem a := (hu2 ▸ hm1).trans h1
    have h3 : u3.getMem a = u0a.getMem a := by
      rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact h2
    exact (hu ▸ hm2).trans h3
  have hro2 : RoDataAt u2 :=
    (hro.of_memEqOutside hmem0a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact hsp.2.1)).of_memEqOutside
      (ranges := [(0, 0)]) (fun a _ =>
        (hu2 ▸ SymState.memEq_of_nil fvMemPro1 u1 (fvSymPro1.res.pc.eval u1) a).trans
          (by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem0b a))
      (fun rng hrng => by simp at hrng; subst hrng; unfold RODATA_LO; omega)
  have hu3_18 : u3.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64 := by
    have hse : signExtend12 0#12 = 0#64 := rfl
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x18) (by decide), hu2_5, hse, BitVec.add_zero]
    have ht := termRank.isLt; unfold N_TERM at ht
    rw [roData_getWord32 hro2 (160 + 4 * termRank.val) (by omega) (by unfold RODATA_LEN; omega), roU32_cbTerm]
  have hpres_0_u : RegsPreserved [.x5, .x6, .x10, .x18] u0 u := by
    have hr20 : RegsPreserved [.x5, .x6, .x10, .x18] u0 u1 := hu1 ▸
      (setReg_regsPreserved (clob := [.x5, .x6, .x10, .x18]) (by decide) u0 _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    have hr1 : RegsPreserved [.x5, .x6, .x10, .x18] u1 u2 :=
      (hu2 ▸ SymState.regsPreserved fvPresPro1 u1 (fvSymPro1.res.pc.eval u1)).mono (by decide)
    have hr25 : RegsPreserved [.x5, .x6, .x10, .x18] u2 u3 := hu3 ▸
      (setReg_regsPreserved (clob := [.x5, .x6, .x10, .x18]) (by decide) u2 _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    have hr2 : RegsPreserved [.x5, .x6, .x10, .x18] u3 u :=
      (hu ▸ SymState.regsPreserved fvPresPro2 u3 (fvSymPro2.res.pc.eval u3)).mono (by decide)
    have hr02 : RegsPreserved [.x5, .x6, .x10, .x18] u0 u2 := hr20.trans hr1 (by decide) (by decide)
    have hr03 : RegsPreserved [.x5, .x6, .x10, .x18] u0 u3 := hr02.trans hr25 (by decide) (by decide)
    exact hr03.trans hr2 (by decide) (by decide)
  have hpres_0a_u : RegsPreserved fvPro0bTailClob u0a u :=
    (hu0 ▸ SymState.regsPreserved fvPresPro0b u0a (fvSymPro0b.res.pc.eval u0a)).trans hpres_0_u (by decide) (by decide)
  have hpres_s_u : RegsPreserved fvProClob s u :=
    (hu0a ▸ SymState.regsPreserved fvPresPro0a s (fvSymPro0a.res.pc.eval s)).trans hpres_0a_u (by decide) (by decide)
  refine ⟨u, hsteps, hupc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hpres_0_u .x4 (by decide)).trans hu0_4
  · exact (hpres_0_u .x8 (by decide)).trans hu0_8
  · exact (hpres_0_u .x9 (by decide)).trans hu0_9
  · simp only [hu, SymState.toState_getReg, fvSymPro2.res, RegFile.get, E.eval]
  · exact (hu ▸ SymState.regsPreserved fvPresPro2 u3 (fvSymPro2.res.pc.eval u3) .x18 (by decide)).trans hu3_18
  · exact (hpres_0_u .x23 (by decide)).trans hu0_23
  · refine ⟨(hpres_0a_u .x2 (by decide)).trans hsf0a.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hmem_0a_u _).trans hsf0a.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.2.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.2.2.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.2.2.2.2.1
    · exact (hmem_0a_u _).trans hsf0a.2.2.2.2.2.2.2
  · exact hpres_s_u
  · exact fun a ha => (hmem_0a_u a).trans (hmem0a a ha)

private theorem fvTermLeaf_spec (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53)
    (u : MachineState) (hpc : u.pc = 0x18f0#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu8 : u.getReg .x8 = BitVec.ofNat 64 (path53 % 4))
    (hu9 : u.getReg .x9 = BitVec.ofNat 64 ((path53 / 4) % W_FULL))
    (hu10 : u.getReg .x10 = 4#64)
    (hu18 : u.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64)
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 (path53 / 4))
    (hro : RoDataAt u) (hrk : FtsRanksAt u midRanks termRank) (hna : FtsNarrAt u p)
    (hsf : FtsSavedFrame s0 u sp) :
    let x15 := path53 % 4
    let who15 := (path53 / 4) % W_FULL
    let cwT := decodeTermCw termRank
    let idealLeaf : OracleComp HashSpec Node := do
      let gtop ← ftsGuardChainM pos S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
      pure (chainNodeOf (← HashSpec.query (wireFtsLeaf pos who15 x15 gtop)))
    SimRun verifyImage u idealLeaf (74 + 28 * cwT 2)
      (fun t cur c =>
        t.pc = 0x1990#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x8 = BitVec.ofNat 64 x15 ∧
        t.getReg .x9 = BitVec.ofNat 64 who15 ∧
        t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
        t.getReg .x19 = 1#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 cur ∧
        t.getReg .x15 = nodeLo1 cur ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 74 + 28 * cwT 2 ∧
        c.cycles ≤ 206 + 160 * cwT 2 ∧
        c.blocks = cwT 2 + 1 ∧
        c.calls = cwT 2 + 1) := by
  intro x15 who15 cwT idealTerm
  have hx15 : x15 < 4 := Nat.mod_lt _ (by decide)
  have hwho15 : who15 < 512 := Nat.mod_lt _ (by decide)
  have hcw := decodeTermCw_bounds termRank
  have hcw0 : cwT 0 ≤ 12 := Nat.le_trans hcw.1 (by unfold CAPS_TERM_0; decide)
  have hcw1 : cwT 1 ≤ 12 := Nat.le_trans hcw.2.1 (by unfold CAPS_TERM_1; decide)
  have hcw2 : cwT 2 ≤ 11 := hcw.2.2.1
  have hcw2' : cwT 2 ≤ 12 := by omega
  have hpk := packCw3_zeroExtend cwT hcw0 hcw1 hcw2'
  obtain ⟨u1, hst27, hu1pc, hu1_14, hu1_15, hu1_16, hregs27, hmem27⟩ :=
    call_readNarr (idx := 27) rfl rfl rfl u hpc 4 (by decide) (p.step1 ⟨4, by decide⟩) hna.1 hu10
  have hu1_4 : u1.getReg .x4 = BitVec.ofNat 64 pos := (hregs27 .x4 (by decide)).trans hu4
  have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 x15 := (hregs27 .x8 (by decide)).trans hu8
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 who15 := (hregs27 .x9 (by decide)).trans hu9
  have hu1_18 : u1.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hregs27 .x18 (by decide)).trans hu18
  have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hregs27 .x23 (by decide)).trans hu23
  have hstSetup := symRun_sound fvSymTLeafSetup (fv_code_sub (lo := 28) (len := 12) (by decide)) u1
    (by simpa using hu1pc) trivial
  set u2 := fvSymTLeafSetup.res.st.toState u1 (fvSymTLeafSetup.res.pc.eval u1) with hu2
  have hu2pc : u2.pc = 0x1924#64 := by simp only [hu2, SymState.toState_pc, fvSymTLeafSetup.res, E.eval]
  have hmemSetup : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil fvMemTLeafSetup u1 _
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 (cwT 2) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, BinOp.eval, hu1_18, hpk]
    exact cw3_byte_extract cwT hcw0 hcw1 hcw2' 2 (by decide)
  have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 (CAPS_TERM_2 - cwT 2) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, BinOp.eval, hu1_18, hpk]
    rw [show ((16#64 : Word).toNat % 64) = ((2#64 <<< 3 : Word).toNat % 64) from rfl,
      cw3_byte_extract cwT hcw0 hcw1 hcw2' 2 (by decide)]
    exact bv_ofNat_sub hcw2 (by decide)
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM 2 who15 x15) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, BinOp.eval, hu1_8, hu1_9]
    have hpre : (0x5003#64 : Word) =
        ((BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8)) ||| (BitVec.ofNat 64 2 <<< 13) := rfl
    rw [hpre]
    exact w0FtsGuard_bv S_TERM 2 who15 x15 (by unfold S_TERM; decide) (by decide) hwho15 (by omega)
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 pos := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, hu1_4]
  have hu2_14 : u2.getReg .x14 = nodeLo0 (p.step1 ⟨4, by decide⟩) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, hu1_14]
  have hu2_15 : u2.getReg .x15 = nodeLo1 (p.step1 ⟨4, by decide⟩) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, hu1_15]
  have hu2_16 : u2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (p.step1 ⟨4, by decide⟩)) := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval, hu1_16]
  have hu2_17 : u2.getReg .x17 = 1#64 := by
    simp only [hu2, SymState.toState_getReg, fvSymTLeafSetup.res, RegFile.get, E.eval]
  have hrc := call_runChain (idx := 40) rfl rfl rfl u2 hu2pc pos S_TERM 2 who15 x15 true
    (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
    (by unfold w0FtsGuard TAG_FTS_GUARD S_TERM; omega) (by unfold CAPS_TERM_2; omega)
    hu2_10 hu2_11 hu2_12 hu2_13 hu2_14 hu2_15 hu2_16 hu2_17
  have hst_u_2 : Steps verifyImage u 20 20 u2 := Steps.of_eq (hst27.trans hstSetup) (by decide) (by decide)
  have hregs_u_2 : RegsPreserved fvCallClob u u2 :=
    hregs27.trans (SymState.regsPreserved fvPresTLeafSetup u1 _) (by decide) (by decide)
  have hmem_u_2 : MemEqOutside ftsWorkRanges u u2 := fun a _ => (hmemSetup a).trans (hmem27 a)
  refine ((SimRun.steps_then hst_u_2 hrc).bind
    (ideal₂ := fun gtop => (HashSpec.query (wireFtsLeaf pos who15 x15 gtop) >>= fun ans => pure (chainNodeOf ans)))
    (m₂ := 41)
    (P₂ := fun _ _ _ t cur c =>
      t.pc = 0x1990#64 ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 x15 ∧
      t.getReg .x9 = BitVec.ofNat 64 who15 ∧ t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
      t.getReg .x19 = 1#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
      t.getReg .x14 = nodeLo0 cur ∧ t.getReg .x15 = nodeLo1 cur ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) ∧
      RegsPreserved fvLoopClob u t ∧ MemEqOutside ftsWorkRanges u t ∧
      c.steps ≤ 41 ∧ c.cycles ≤ 43 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1)
    ?_).conseq ?_ ?_
  · rintro u3 gtop _ ⟨c₁', ⟨hu3pc, hu3_14, hu3_15, hu3_16, hregs3, hmem3, hst3, hcyc3, _, _⟩, -, rfl⟩ _
    have hregs_u_3 : RegsPreserved fvCallClob u u3 :=
      hregs_u_2.trans hregs3 (by decide) (by decide)
    have hmem_u_3 : MemEqOutside ftsWorkRanges u u3 := hmem_u_2.trans hmem3
    have hu3_4 : u3.getReg .x4 = BitVec.ofNat 64 pos := (hregs_u_3 .x4 (by decide)).trans hu4
    have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 x15 := (hregs_u_3 .x8 (by decide)).trans hu8
    have hu3_9 : u3.getReg .x9 = BitVec.ofNat 64 who15 := (hregs_u_3 .x9 (by decide)).trans hu9
    have hu3_18 : u3.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hregs_u_3 .x18 (by decide)).trans hu18
    have hu3_23 : u3.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hregs_u_3 .x23 (by decide)).trans hu23
    have hoblPre : fvSymTLeafPre.res.obligs u3 := by
      simp only [Result.obligs, fvSymTLeafPre.res, Oblig.all]
    have hstPre := symRun_sound fvSymTLeafPre (fv_code_sub (lo := 41) (len := 21) (by decide)) u3
      (by simpa using hu3pc) hoblPre
    set u4 := fvSymTLeafPre.res.st.toState u3 (fvSymTLeafPre.res.pc.eval u3) with hu4_def
    have hu4pc : u4.pc = 0x197c#64 := by simp only [hu4_def, SymState.toState_pc, fvSymTLeafPre.res, E.eval]
    have hmemPre : MemEqOutside ftsWorkRanges u3 u4 := SymState.memEqOutside (ranges := ftsWorkRanges) u3 _ (by
      intro kv hkv addr had
      have hdisj := had (0x1000, 0x1040) (by simp [ftsWorkRanges])
      simp only [fvSymTLeafPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
         simp only [Addr.eval]; intro heq; rw [heq] at hdisj
         simp only [BitVec.toNat_ofNat] at hdisj; omega))
    have hfec : fetch verifyImage u4 = some (.base .ECALL) := by
      rw [CodeAt.fetch_at codeAt_fts 62 0x00000073#32 rfl u4 (by simpa [VR_PC_fts_ver_all] using hu4pc)]
      rfl
    have hu4_5 : u4.getReg .x5 = 0#64 := by simp only [hu4_def, SymState.toState_getReg, fvSymTLeafPre.res, RegFile.get, E.eval]
    have hu4_10 : u4.getReg .x10 = ADDR_HBUF := by simp only [hu4_def, SymState.toState_getReg, fvSymTLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp only [hu4_def, SymState.toState_getReg, fvSymTLeafPre.res, RegFile.get, E.eval]
    have hu4_12 : u4.getReg .x12 = ADDR_HOUT := by simp only [hu4_def, SymState.toState_getReg, fvSymTLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hhv : hashArgumentsValid u4 = true :=
      hashArgumentsValid_of u4 ADDR_HBUF ADDR_HOUT 1 hu4_10 hu4_11 hu4_12 (by decide)
        (by unfold ADDR_HBUF; decide) (by unfold ADDR_HBUF MEMORY_BYTES; decide)
        (by unfold ADDR_HOUT; decide) (by unfold ADDR_HOUT MEMORY_BYTES; decide)
    have hq : hashInput u4 = wireFtsLeaf pos who15 x15 gtop := by
      rw [hashInput_eq_mkQuery u4 ADDR_HBUF 1 (by decide) hu4_10 hu4_11 (by decide) (by decide)]
      apply mkQuery_congr; intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        rw [hu3_8, hu3_9, hu3_16]
        exact w0FtsLeaf_bv who15 x15 gtop hwho15 hx15
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 1) = 0x1008#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hu3_4
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 2) = 0x1010#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hu3_14
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 3) = 0x1018#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        exact hu3_15
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 4) = 0x1020#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 5) = 0x1028#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 6) = 0x1030#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
      · simp only [hu4_def, fvSymTLeafPre.res, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, show (0x1000#64 + BitVec.ofNat 64 (8 * 7) = 0x1038#64) from rfl]
        repeat first | rw [if_pos rfl] | rw [if_neg (by decide)]
        rfl
    have hhash := SimRun.of_hash hfec hu4_5 hhv hq
    refine ((SimRun.steps_then hstPre hhash).bind
      (ideal₂ := fun ans => pure (chainNodeOf ans))
      (m₂ := 19)
      (P₂ := fun _ ans _ t cur c =>
        t.pc = 0x1990#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 x15 ∧
        t.getReg .x9 = BitVec.ofNat 64 who15 ∧ t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
        t.getReg .x19 = 1#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 cur ∧ t.getReg .x15 = nodeLo1 cur ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) ∧
        RegsPreserved (.x19 :: fvCallClob) u3 t ∧ MemEqOutside ftsWorkRanges u3 t ∧
        c = ⟨19, 22, 0, 0⟩) ?_).conseq (by simp only [fvSymTLeafPre.res]; omega) ?_
    · rintro u5 ans _ ⟨_, ⟨rfl, rfl⟩, -, rfl⟩ _
      set u4w := writeHash u4 ans
      have hu4w_pc : u4w.pc = 0x1980#64 := by simp only [u4w, writeHash, MachineState.setPC, hu4pc]; rfl
      have hwh := writeHash_getMem_eq u4 ans
      rw [hu4_12] at hwh
      have hstPost := symRun_sound fvSymTLeafPost (fv_code_sub (lo := 63) (len := 2) (by decide)) u4w hu4w_pc trivial
      set u5' := fvSymTLeafPost.res.st.toState u4w (fvSymTLeafPost.res.pc.eval u4w) with hu5'
      have hu5'pc : u5'.pc = 0x1988#64 := by simp only [hu5', SymState.toState_pc, fvSymTLeafPost.res, E.eval]
      have hmemPost : ∀ a, u5'.getMem a = u4w.getMem a := SymState.memEq_of_nil fvMemTLeafPost u4w _
      obtain ⟨u6, hst65, hu6pc, hu6_14, hu6_15, hu6_16, hregs65, hmem65⟩ :=
        call_houtRed_chain (idx := 65) rfl rfl rfl u5' hu5'pc ans
          ((hmemPost _).trans hwh.1) ((hmemPost _).trans hwh.2.1) ((hmemPost _).trans hwh.2.2.1)
          (by simp only [hu5', SymState.toState_getReg, fvSymTLeafPost.res, RegFile.get, E.eval])
          (by simp only [hu5', SymState.toState_getReg, fvSymTLeafPost.res, RegFile.get, E.eval])
      have hstInit := symRun_sound fvSymTEdgeInit (fv_code_sub (lo := 66) (len := 1) (by decide)) u6
        (by simpa using hu6pc) trivial
      set u7 := fvSymTEdgeInit.res.st.toState u6 (fvSymTEdgeInit.res.pc.eval u6) with hu7
      have hmemInit : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil fvMemTEdgeInit u6 _
      have htail : Steps verifyImage u4w 19 22 u7 :=
        Steps.of_eq ((hstPost.trans hst65).trans hstInit) (by decide) (by decide)
      have hr_pre : RegsPreserved fvCallClob u3 u4 := SymState.regsPreserved fvPresTLeafPre u3 _
      have hr_w : RegsPreserved fvCallClob u4 u4w := writeHash_regsPreserved _ _ _
      have hr_post : RegsPreserved fvCallClob u4w u5' := SymState.regsPreserved fvPresTLeafPost u4w _
      have hr_init : RegsPreserved [.x19] u6 u7 := SymState.regsPreserved fvPresTEdgeInit u6 _
      have hr_3_7 : RegsPreserved (.x19 :: fvCallClob) u3 u7 := by
        have hr_3_4w : RegsPreserved fvCallClob u3 u4w := hr_pre.trans hr_w (by decide) (by decide)
        have hr_3_5' : RegsPreserved fvCallClob u3 u5' := hr_3_4w.trans hr_post (by decide) (by decide)
        have hr_3_6 : RegsPreserved fvCallClob u3 u6 := hr_3_5'.trans hregs65 (by decide) (by decide)
        exact hr_3_6.trans hr_init (by decide) (by decide)
      have hm_3_7 : MemEqOutside ftsWorkRanges u3 u7 :=
        hmemPre.trans (writeHash_memEqOutside u4 ans hu4_12)
          |>.trans (fun a _ => (hmemInit a).trans ((hmem65 a).trans (hmemPost a)))
      refine (SimRun.of_steps_val (chainNodeOf ans) htail).conseq (by decide) ?_
      rintro u7' cur' _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨by simp only [hu7, SymState.toState_pc, fvSymTEdgeInit.res, E.eval],
        (hr_3_7 .x4 (by decide)).trans hu3_4,
        (hr_3_7 .x8 (by decide)).trans hu3_8,
        (hr_3_7 .x9 (by decide)).trans hu3_9,
        (hr_3_7 .x18 (by decide)).trans hu3_18,
        by simp only [hu7, SymState.toState_getReg, fvSymTEdgeInit.res, RegFile.get, E.eval],
        (hr_3_7 .x23 (by decide)).trans hu3_23,
        (hr_init .x14 (by decide)).trans hu6_14,
        (hr_init .x15 (by decide)).trans hu6_15,
        (hr_init .x16 (by decide)).trans hu6_16,
        hr_3_7, hm_3_7, rfl⟩
    · rintro t cur _ ⟨_, ans, c₁, c₂, ⟨cₐ, ⟨rfl, rfl⟩, -, rfl⟩, -,
        ⟨hpc7, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg37, hmem37, rfl⟩, -, rfl⟩ _
      have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      have hbl : (wireFtsLeaf pos who15 x15 gtop).blocks = 1 := rfl
      refine ⟨hpc7, h4, h8, h9, h18, h19, h23, h14, h15, h16,
        hregs_u_3.trans hreg37 (by decide) (by decide),
        hmem_u_3.trans hmem37, ?_, ?_, rfl, rfl⟩
      · simp only [ExecCost.add, fvSymTLeafPre.res]; omega
      · simp only [ExecCost.add, fvSymTLeafPre.res, hqcyc, hbl]; omega
  · omega
  · rintro t cur _ ⟨u3, gtop, c₁, c₂, ⟨c₁', ⟨hu3pc, hu3_14, hu3_15, hu3_16, hregs3, hmem3, hst3, hcyc3, hblk1, hcal1⟩, -, rfl⟩,
      -, ⟨hpc7, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg_ut, hmem_ut, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    refine ⟨hpc7, h4, h8, h9, h18, h19, h23, h14, h15, h16,
      roData_of_work hro hmem_ut, ranks_of_work hrk hmem_ut, narr_of_work hna hmem_ut,
      savedFrame_of_work hsp.1 hsf (hreg_ut .x2 (by decide)) hmem_ut,
      hreg_ut, hmem_ut, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl; simp only [ExecCost.add, hqcyc] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]; omega
    · simp only [ExecCost.add, hcal1, hcal2]; omega

private theorem fvTermJ_step (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53)
    (j idx : Nat) (hj : j = 0 ∨ j = 1) (hidx : idx < 4) (cur : Node)
    (u : MachineState) (hpc : u.pc = 0x1990#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu8 : u.getReg .x8 = BitVec.ofNat 64 idx)
    (hu9 : u.getReg .x9 = BitVec.ofNat 64 ((path53 / 4) % W_FULL))
    (hu18 : u.getReg .x18 = (packCw3 (decodeTermCw termRank)).zeroExtend 64)
    (hu19 : u.getReg .x19 = BitVec.ofNat 64 j)
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 (path53 / 4))
    (hu14 : u.getReg .x14 = nodeLo0 cur)
    (hu15 : u.getReg .x15 = nodeLo1 cur)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hro : RoDataAt u) (hrk : FtsRanksAt u midRanks termRank) (hna : FtsNarrAt u p)
    (hsf : FtsSavedFrame s0 u sp) :
    let who15 := (path53 / 4) % W_FULL
    let cwT := decodeTermCw termRank
    let cap := if j = 0 then CAPS_TERM_0 else CAPS_TERM_1
    let sibSlot := if hj1 : j = 1 then p.chains ⟨0, by decide⟩ else p.chains ⟨1, by decide⟩
    let idealJ : OracleComp HashSpec Node := do
      let curj ← ftsGuardChainM pos S_TERM j who15 idx false 0 cap cur
      let sibj ← ftsGuardChainM pos S_TERM j who15 (idx ^^^ 1) false (cap - cwT ⟨j, by omega⟩) (cwT ⟨j, by omega⟩) sibSlot
      let (lt, rt) := if idx % 2 = 0 then (curj, sibj) else (sibj, curj)
      pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM j who15 (idx / 2) lt rt)))
    SimRun verifyImage u idealJ (324 + 28 * cwT ⟨j, by omega⟩)
      (fun t nxt c =>
        t.pc = (if j = 0 then 0x1a94#64 else 0x1990#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x8 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x9 = BitVec.ofNat 64 who15 ∧
        t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
        t.getReg .x19 = 0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 nxt ∧
        t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 324 + 28 * cwT ⟨j, by omega⟩ ∧
        c.cycles ≤ 1380 + 160 * cwT ⟨j, by omega⟩ ∧
        c.blocks = 8 + cwT ⟨j, by omega⟩ ∧
        c.calls = 8 + cwT ⟨j, by omega⟩) := by
  intro who15 cwT cap sibSlot
  have hcap : cap = 7 := by rcases hj with rfl | rfl <;> rfl
  have hwho15 : who15 < 512 := Nat.mod_lt _ (by decide)
  have hcw := decodeTermCw_bounds termRank
  have hcw0 : cwT 0 ≤ 12 := Nat.le_trans hcw.1 (by unfold CAPS_TERM_0; decide)
  have hcw1 : cwT 1 ≤ 12 := Nat.le_trans hcw.2.1 (by unfold CAPS_TERM_1; decide)
  have hcw2 : cwT 2 ≤ 12 := Nat.le_trans hcw.2.2.1 (by unfold CAPS_TERM_2; decide)
  have hcwj : cwT ⟨j, by omega⟩ ≤ 7 := by
    rcases hj with rfl | rfl
    · exact hcw.1
    · exact hcw.2.1
  have hpk := packCw3_zeroExtend cwT hcw0 hcw1 hcw2
  have hsib_slot : NarrAt u (6 - j) sibSlot := by
    rcases hj with rfl | rfl
    · simpa [sibSlot] using hna.2.1 ⟨1, by decide⟩
    · simpa [sibSlot] using hna.2.1 ⟨0, by decide⟩
  -- Block TermJ0 [67..80) -> run_chain active
  have hst0 := symRun_sound fvSymTermJ0 (fv_code_sub (lo := 67) (len := 13) (by decide)) u hpc trivial
  set u1 := fvSymTermJ0.res.st.toState u (fvSymTermJ0.res.pc.eval u) with hu1
  have hu1pc : u1.pc = 0x19c4#64 := by simp only [hu1, SymState.toState_pc, fvSymTermJ0.res, E.eval]
  have hmem0 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil fvMemTermJ0 u _
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM j who15 idx) := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, BinOp.eval, hu8, hu9, hu19]
    have hpre : (0x1003#64 : Word) = (BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8) := rfl
    rw [hpre]
    exact w0FtsGuard_bv S_TERM j who15 idx (by unfold S_TERM; decide) (by omega) hwho15 (by omega)
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 pos := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hu4]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 0 := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 cap := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hcap]
  have hu1_14 : u1.getReg .x14 = nodeLo0 cur := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hu14]
  have hu1_15 : u1.getReg .x15 = nodeLo1 cur := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hu15]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hu16]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (if false then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval]; rfl
  have hrc1 := call_runChain (idx := 80) rfl rfl rfl u1 hu1pc pos S_TERM j who15 idx false 0 cap cur
    (by unfold w0FtsGuard TAG_FTS_GUARD S_TERM; omega) (by rw [hcap]; decide)
    hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_15 hu1_16 hu1_17
  have hreg_u_1 : RegsPreserved (.x27 :: fvCallNoNodeClob) u u1 := SymState.regsPreserved fvPresTermJ0 u _
  have hmem_u_1 : MemEqOutside ftsWorkRanges u u1 := fun a _ => hmem0 a
  -- Bind active run_chain into sibling + merge + hout_red
  refine ((SimRun.steps_then hst0 hrc1).bind
    (ideal₂ := fun curj => do
      let sibj ← ftsGuardChainM pos S_TERM j who15 (idx ^^^ 1) false (cap - cwT ⟨j, by omega⟩) (cwT ⟨j, by omega⟩) sibSlot
      let (lt, rt) := if idx % 2 = 0 then (curj, sibj) else (sibj, curj)
      pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM j who15 (idx / 2) lt rt))))
    (m₂ := 102 + 28 * cwT ⟨j, by omega⟩)
    (P₂ := fun _ _ _ t nxt c =>
      t.pc = (if j = 0 then 0x1a94#64 else 0x1990#64) ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (idx / 2) ∧
      t.getReg .x9 = BitVec.ofNat 64 who15 ∧ t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
      t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
      RegsPreserved (.x8 :: .x19 :: .x24 :: .x25 :: .x26 :: fvCallClob) u1 t ∧ MemEqOutside ftsWorkRanges u1 t ∧
      c.steps ≤ 102 + 28 * cwT ⟨j, by omega⟩ ∧
      c.cycles ≤ 234 + 160 * cwT ⟨j, by omega⟩ ∧
      c.blocks = 1 + cwT ⟨j, by omega⟩ ∧
      c.calls = 1 + cwT ⟨j, by omega⟩)
    ?_).conseq (by simp only [fvSymTermJ0.res]; rw [hcap]; omega) ?_
  · rintro u2 curj _ ⟨c₁', ⟨hu2pc, hu2_14, hu2_15, hu2_16, hregs2, hmem2, -, -, _, _⟩, -, rfl⟩ _
    have hreg_u_2 : RegsPreserved (.x27 :: fvCallClob) u u2 := hreg_u_1.trans hregs2 (by decide) (by decide)
    have hmem_u_2 : MemEqOutside ftsWorkRanges u u2 := hmem_u_1.trans hmem2
    have hu2_4 : u2.getReg .x4 = BitVec.ofNat 64 pos := (hreg_u_2 .x4 (by decide)).trans hu4
    have hu2_8 : u2.getReg .x8 = BitVec.ofNat 64 idx := (hreg_u_2 .x8 (by decide)).trans hu8
    have hu2_9 : u2.getReg .x9 = BitVec.ofNat 64 who15 := (hreg_u_2 .x9 (by decide)).trans hu9
    have hu2_18 : u2.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hreg_u_2 .x18 (by decide)).trans hu18
    have hu2_19 : u2.getReg .x19 = BitVec.ofNat 64 j := (hreg_u_2 .x19 (by decide)).trans hu19
    have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hreg_u_2 .x23 (by decide)).trans hu23
    have hst1 := symRun_sound fvSymTermJ1 (fv_code_sub (lo := 81) (len := 5) (by decide)) u2
      (by simpa using hu2pc) trivial
    set u3 := fvSymTermJ1.res.st.toState u2 (fvSymTermJ1.res.pc.eval u2) with hu3
    have hu3pc : u3.pc = 0x19dc#64 := by simp only [hu3, SymState.toState_pc, fvSymTermJ1.res, E.eval]
    have hmem1 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil fvMemTermJ1 u2 _
    have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (6 - j) := by
      simp only [hu3, SymState.toState_getReg, fvSymTermJ1.res, RegFile.get, E.eval, BinOp.eval, hu2_19]
      exact bv_ofNat_sub (by omega) (by decide)
    have hna3 : NarrAt u3 (6 - j) sibSlot := by
      have hm03 : MemEqOutside ftsWorkRanges u u3 := hmem_u_2.trans (fun a _ => hmem1 a)
      rcases hj with rfl | rfl
      · simpa [sibSlot] using (narr_of_work hna hm03).2.1 ⟨1, by decide⟩
      · simpa [sibSlot] using (narr_of_work hna hm03).2.1 ⟨0, by decide⟩
    obtain ⟨u4, hst86, hu4pc, hu4_14, hu4_15, hu4_16, hregs86, hmem86⟩ :=
      call_readNarr (idx := 86) rfl rfl rfl u3 hu3pc (6 - j) (by omega) sibSlot hna3 hu3_10
    have hreg_2_4 : RegsPreserved (.x24 :: .x25 :: .x26 :: fvCallClob) u2 u4 :=
      (SymState.regsPreserved fvPresTermJ1 u2 _).trans hregs86 (by decide) (by decide)
    have hu4_24 : u4.getReg .x24 = nodeLo0 curj := by
      rw [hregs86 .x24 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymTermJ1.res, RegFile.get, E.eval, hu2_14]
    have hu4_25 : u4.getReg .x25 = nodeLo1 curj := by
      rw [hregs86 .x25 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymTermJ1.res, RegFile.get, E.eval, hu2_15]
    have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := by
      rw [hregs86 .x26 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymTermJ1.res, RegFile.get, E.eval, hu2_16]
    have hu4_4  : u4.getReg .x4  = BitVec.ofNat 64 pos := (hreg_2_4 .x4 (by decide)).trans hu2_4
    have hu4_8  : u4.getReg .x8  = BitVec.ofNat 64 idx := (hreg_2_4 .x8 (by decide)).trans hu2_8
    have hu4_9  : u4.getReg .x9  = BitVec.ofNat 64 who15 := (hreg_2_4 .x9 (by decide)).trans hu2_9
    have hu4_18 : u4.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hreg_2_4 .x18 (by decide)).trans hu2_18
    have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 j := (hreg_2_4 .x19 (by decide)).trans hu2_19
    have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hreg_2_4 .x23 (by decide)).trans hu2_23
    have hu4_27 : u4.getReg .x27 = BitVec.ofNat 64 cap := by
      rw [hregs86 .x27 (by decide)]
      have : u3.getReg .x27 = u2.getReg .x27 := SymState.regsPreserved fvPresTermJ1 u2 _ .x27 (by decide)
      rw [this, hregs2 .x27 (by decide)]
      simp only [hu1, SymState.toState_getReg, fvSymTermJ0.res, RegFile.get, E.eval, hcap]
    have hst2 := symRun_sound fvSymTermJ2 (fv_code_sub (lo := 87) (len := 15) (by decide)) u4 hu4pc trivial
    set u5 := fvSymTermJ2.res.st.toState u4 (fvSymTermJ2.res.pc.eval u4) with hu5
    have hu5pc : u5.pc = 0x1a1c#64 := by simp only [hu5, SymState.toState_pc, fvSymTermJ2.res, E.eval]
    have hmem2' : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil fvMemTermJ2 u4 _
    have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 (cwT ⟨j, by omega⟩) := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_18, hu4_19, hpk]
      exact cw3_byte_extract cwT hcw0 hcw1 hcw2 j (by omega)
    have hu5_12 : u5.getReg .x12 = BitVec.ofNat 64 (cap - cwT ⟨j, by omega⟩) := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_27, hu4_18, hu4_19, hpk]
      have hsh3 : ((3#64 : Word).toNat % 64) = 3 := rfl
      rw [hsh3, cw3_byte_extract cwT hcw0 hcw1 hcw2 j (by omega)]
      exact bv_ofNat_sub (by omega) (by omega)
    have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard S_TERM j who15 (idx ^^^ 1)) := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_8, hu4_9, hu4_19]
      rw [bv_xor_one_ofNat (by omega)]
      have hpre : (0x1003#64 : Word) = (BitVec.ofNat 64 TAG_FTS_GUARD) ||| (BitVec.ofNat 64 S_TERM <<< 8) := rfl
      rw [hpre]
      exact w0FtsGuard_bv S_TERM j who15 (idx ^^^ 1) (by unfold S_TERM; decide) (by omega) hwho15
        (by have : idx ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide); omega)
    have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 pos := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, hu4_4]
    have hu5_14 : u5.getReg .x14 = nodeLo0 sibSlot := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, hu4_14]
    have hu5_15 : u5.getReg .x15 = nodeLo1 sibSlot := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, hu4_15]
    have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sibSlot) := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval, hu4_16]
    have hu5_17 : u5.getReg .x17 = BitVec.ofNat 64 (if false then 1 else 0) := by
      simp only [hu5, SymState.toState_getReg, fvSymTermJ2.res, RegFile.get, E.eval]; rfl
    have hrc2 := call_runChain (idx := 102) rfl rfl rfl u5 hu5pc pos S_TERM j who15 (idx ^^^ 1) false
      (cap - cwT ⟨j, by omega⟩) (cwT ⟨j, by omega⟩) sibSlot
      (by unfold w0FtsGuard TAG_FTS_GUARD S_TERM
          have : idx ^^^ 1 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by decide)
          omega)
      (by omega)
      hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_15 hu5_16 hu5_17
    have hst_2_5 : Steps verifyImage u2 28 28 u5 := Steps.of_eq ((hst1.trans hst86).trans hst2) (by decide) (by decide)
    have hreg_2_5 : RegsPreserved (.x24 :: .x25 :: .x26 :: fvCallClob) u2 u5 :=
      hreg_2_4.trans (SymState.regsPreserved fvPresTermJ2 u4 _) (by decide) (by decide)
    have hmem_2_5 : MemEqOutside ftsWorkRanges u2 u5 := fun a _ => (hmem2' a).trans ((hmem86 a).trans (hmem1 a))
    have hreg_1_5 : RegsPreserved (.x24 :: .x25 :: .x26 :: fvCallClob) u1 u5 := hregs2.trans hreg_2_5 (by decide) (by decide)
    have hmem_1_5 : MemEqOutside ftsWorkRanges u1 u5 := hmem2.trans hmem_2_5
    have hu5_24 : u5.getReg .x24 = nodeLo0 curj := (SymState.regsPreserved fvPresTermJ2 u4 _ .x24 (by decide)).trans hu4_24
    have hu5_25 : u5.getReg .x25 = nodeLo1 curj := (SymState.regsPreserved fvPresTermJ2 u4 _ .x25 (by decide)).trans hu4_25
    have hu5_26 : u5.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := (SymState.regsPreserved fvPresTermJ2 u4 _ .x26 (by decide)).trans hu4_26
    have hpair_eq : (fun sibj => (do
        let (lt, rt) := if idx % 2 = 0 then (curj, sibj) else (sibj, curj)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM j who15 (idx / 2) lt rt))) : OracleComp HashSpec Node)) =
      (fun sibj => (do
        let lt := if idx % 2 = 0 then curj else sibj
        let rt := if idx % 2 = 0 then sibj else curj
        let ans ← HashSpec.query (wireFtsNode pos S_TERM j who15 (idx / 2) lt rt)
        pure (chainNodeOf ans) : OracleComp HashSpec Node)) := by
      funext sibj; split_ifs <;> rfl
    rw [hpair_eq]
    refine ((SimRun.steps_then hst_2_5 hrc2).bind
      (ideal₂ := fun sibj => do
        let lt := if idx % 2 = 0 then curj else sibj
        let rt := if idx % 2 = 0 then sibj else curj
        let ans ← HashSpec.query (wireFtsNode pos S_TERM j who15 (idx / 2) lt rt)
        pure (chainNodeOf ans))
      (m₂ := 61)
      (P₂ := fun u6' _ _ t nxt c =>
        t.pc = (if j = 0 then 0x1a94#64 else 0x1990#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x9 = BitVec.ofNat 64 who15 ∧ t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
        t.getReg .x19 = 0#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RegsPreserved (.x8 :: .x19 :: fvCallClob) u6' t ∧ MemEqOutside ftsWorkRanges u6' t ∧
        c.steps ≤ 61 ∧ c.cycles ≤ 63 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1)
      ?_).conseq (by omega) ?_
    · rintro u6 sibj _ ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, hregs6, hmem6, -, -, _, _⟩, -, rfl⟩ _
      have hreg_2_6 : RegsPreserved (.x24 :: .x25 :: .x26 :: fvCallClob) u2 u6 := hreg_2_5.trans hregs6 (by decide) (by decide)
      have hmem_2_6 : MemEqOutside ftsWorkRanges u2 u6 := hmem_2_5.trans hmem6
      have hu6_4  : u6.getReg .x4  = BitVec.ofNat 64 pos := (hreg_2_6 .x4 (by decide)).trans hu2_4
      have hu6_8  : u6.getReg .x8  = BitVec.ofNat 64 idx := (hreg_2_6 .x8 (by decide)).trans hu2_8
      have hu6_9  : u6.getReg .x9  = BitVec.ofNat 64 who15 := (hreg_2_6 .x9 (by decide)).trans hu2_9
      have hu6_18 : u6.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hreg_2_6 .x18 (by decide)).trans hu2_18
      have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 j := (hreg_2_6 .x19 (by decide)).trans hu2_19
      have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hreg_2_6 .x23 (by decide)).trans hu2_23
      have hu6_24 : u6.getReg .x24 = nodeLo0 curj := (hregs6 .x24 (by decide)).trans hu5_24
      have hu6_25 : u6.getReg .x25 = nodeLo1 curj := (hregs6 .x25 (by decide)).trans hu5_25
      have hu6_26 : u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := (hregs6 .x26 (by decide)).trans hu5_26
      -- Order (curj, sibj) into (lt, rt)
      have hord : ∃ u7 : MachineState, ∃ k, k ≤ 9 ∧
          Steps verifyImage u6 k k u7 ∧ u7.pc = 0x1a50#64 ∧
          u7.getReg .x14 = nodeLo0 (if idx % 2 = 0 then curj else sibj) ∧
          u7.getReg .x15 = nodeLo1 (if idx % 2 = 0 then curj else sibj) ∧
          u7.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if idx % 2 = 0 then curj else sibj)) ∧
          u7.getReg .x28 = nodeLo0 (if idx % 2 = 0 then sibj else curj) ∧
          u7.getReg .x29 = nodeLo1 (if idx % 2 = 0 then sibj else curj) ∧
          u7.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (if idx % 2 = 0 then sibj else curj)) ∧
          RegsPreserved [.x5, .x14, .x15, .x16, .x28, .x29, .x30] u6 u7 ∧ (∀ a, u7.getMem a = u6.getMem a) := by
        have hstBr := symRun_sound fvSymTermOrdBr (fv_code_sub (lo := 103) (len := 2) (by decide)) u6
          (by simpa using hu6pc) trivial
        set u6b := fvSymTermOrdBr.res.st.toState u6 (fvSymTermOrdBr.res.pc.eval u6) with hu6b
        have hmemBr : ∀ a, u6b.getMem a = u6.getMem a := SymState.memEq_of_nil fvMemTermOrdBr u6 _
        have hregBr : RegsPreserved [.x5] u6 u6b := SymState.regsPreserved fvPresTermOrdBr u6 _
        have hbit : (u6.getReg .x8 &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
          rw [hu6_8]; exact bv_and_mask_ofNat (by omega) (k := 1) rfl (by decide)
        by_cases he : idx % 2 = 0
        · have hu6bpc : u6b.pc = 0x1a28#64 := by
            simp only [hu6b, SymState.toState_pc, fvSymTermOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, he]
            rfl
          have hstE := symRun_sound fvSymTermOrdEven (fv_code_sub (lo := 105) (len := 7) (by decide)) u6b hu6bpc trivial
          set u7 := fvSymTermOrdEven.res.st.toState u6b (fvSymTermOrdEven.res.pc.eval u6b) with hu7
          have hmemE : ∀ a, u7.getMem a = u6b.getMem a := SymState.memEq_of_nil fvMemTermOrdEven u6b _
          refine ⟨u7, 9, by decide, hstBr.trans hstE,
            by simp only [hu7, SymState.toState_pc, fvSymTermOrdEven.res, E.eval],
            ?_, ?_, ?_, ?_, ?_, ?_,
            hregBr.trans (SymState.regsPreserved fvPresTermOrdEven u6b _) (by decide) (by decide),
            fun a => (hmemE a).trans (hmemBr a)⟩
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x24 (by decide)).trans hu6_24
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x25 (by decide)).trans hu6_25
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x26 (by decide)).trans hu6_26
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x14 (by decide)).trans hu6_14
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x15 (by decide)).trans hu6_15
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymTermOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x16 (by decide)).trans hu6_16
        · have hmod1 : idx % 2 = 1 := by omega
          have hu6bpc : u6b.pc = 0x1a44#64 := by
            simp only [hu6b, SymState.toState_pc, fvSymTermOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, hmod1]
            rfl
          have hstO := symRun_sound fvSymTermOrdOdd (fv_code_sub (lo := 112) (len := 3) (by decide)) u6b hu6bpc trivial
          set u7 := fvSymTermOrdOdd.res.st.toState u6b (fvSymTermOrdOdd.res.pc.eval u6b) with hu7
          have hmemO : ∀ a, u7.getMem a = u6b.getMem a := SymState.memEq_of_nil fvMemTermOrdOdd u6b _
          refine ⟨u7, 5, by decide, hstBr.trans hstO,
            by simp only [hu7, SymState.toState_pc, fvSymTermOrdOdd.res, E.eval],
            ?_, ?_, ?_, ?_, ?_, ?_,
            hregBr.trans (SymState.regsPreserved fvPresTermOrdOdd u6b _) (by decide) (by decide),
            fun a => (hmemO a).trans (hmemBr a)⟩
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresTermOrdOdd u6b _ .x14 (by decide)).trans ((hregBr .x14 (by decide)).trans hu6_14)
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresTermOrdOdd u6b _ .x15 (by decide)).trans ((hregBr .x15 (by decide)).trans hu6_15)
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresTermOrdOdd u6b _ .x16 (by decide)).trans ((hregBr .x16 (by decide)).trans hu6_16)
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymTermOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x24 (by decide)).trans hu6_24
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymTermOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x25 (by decide)).trans hu6_25
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymTermOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x26 (by decide)).trans hu6_26
      obtain ⟨u7, kOrd, hkOrd, hstOrd, hu7pc, hu7_14, hu7_15, hu7_16, hu7_28, hu7_29, hu7_30, hregOrd, hmemOrd⟩ := hord
      have hstMrg := symRun_sound fvSymTermMerge (fv_code_sub (lo := 115) (len := 10) (by decide)) u7 hu7pc trivial
      set u8 := fvSymTermMerge.res.st.toState u7 (fvSymTermMerge.res.pc.eval u7) with hu8_def
      have hu8pc : u8.pc = 0x1a78#64 := by simp only [hu8_def, SymState.toState_pc, fvSymTermMerge.res, E.eval]
      have hmemMrg : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil fvMemTermMerge u7 _
      have hreg_6_8 : RegsPreserved [.x5, .x8, .x10, .x11, .x14, .x15, .x16, .x28, .x29, .x30] u6 u8 :=
        hregOrd.trans (SymState.regsPreserved fvPresTermMerge u7 _) (by decide) (by decide)
      have hreg_u7_8 : RegsPreserved [.x5, .x8, .x10, .x11] u7 u8 := SymState.regsPreserved fvPresTermMerge u7 _
      have hu8_4  : u8.getReg .x4  = BitVec.ofNat 64 pos := (hreg_6_8 .x4 (by decide)).trans hu6_4
      have hu8_9  : u8.getReg .x9  = BitVec.ofNat 64 who15 := (hreg_6_8 .x9 (by decide)).trans hu6_9
      have hu8_18 : u8.getReg .x18 = (packCw3 cwT).zeroExtend 64 := (hreg_6_8 .x18 (by decide)).trans hu6_18
      have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 j := (hreg_6_8 .x19 (by decide)).trans hu6_19
      have hu8_23 : u8.getReg .x23 = BitVec.ofNat 64 (path53 / 4) := (hreg_6_8 .x23 (by decide)).trans hu6_23
      have hu8_8 : u8.getReg .x8 = BitVec.ofNat 64 (idx / 2) := by
        simp only [hu8_def, SymState.toState_getReg, fvSymTermMerge.res, RegFile.get, E.eval, BinOp.eval,
          (hregOrd .x8 (by decide)).trans hu6_8]
        simpa using bv_shr_ofNat (by omega) (k := 1)
      have hu8_10 : u8.getReg .x10 = BitVec.ofNat 64 (w0FtsNode S_TERM j who15 (idx / 2)) := by
        simp only [hu8_def, SymState.toState_getReg, fvSymTermMerge.res, RegFile.get, E.eval, BinOp.eval,
          (hregOrd .x8 (by decide)).trans hu6_8, (hregOrd .x9 (by decide)).trans hu6_9, (hregOrd .x19 (by decide)).trans hu6_19]
        have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
        rw [hsh1, bv_shr_ofNat (by omega) (k := 1)]
        have hpre : (0x1004#64 : Word) = (BitVec.ofNat 64 TAG_FTS_NODE) ||| (BitVec.ofNat 64 S_TERM <<< 8) := rfl
        rw [hpre]
        exact w0FtsNode_bv S_TERM j who15 (idx / 2) (by unfold S_TERM; decide) (by omega) hwho15 (by omega)
      have hu8_11 : u8.getReg .x11 = BitVec.ofNat 64 pos := by
        simp only [hu8_def, SymState.toState_getReg, fvSymTermMerge.res, RegFile.get, E.eval,
          (hregOrd .x4 (by decide)).trans hu6_4]
      let lt := if idx % 2 = 0 then curj else sibj
      let rt := if idx % 2 = 0 then sibj else curj
      have hhp := call_hashPair (idx := 125) rfl rfl rfl u8 hu8pc pos S_TERM j who15 (idx / 2) lt rt
        (by unfold w0FtsNode TAG_FTS_NODE S_TERM; omega) hu8_10 hu8_11
        ((hreg_u7_8 .x14 (by decide)).trans hu7_14) ((hreg_u7_8 .x15 (by decide)).trans hu7_15)
        ((hreg_u7_8 .x16 (by decide)).trans hu7_16) ((hreg_u7_8 .x28 (by decide)).trans hu7_28)
        ((hreg_u7_8 .x29 (by decide)).trans hu7_29) ((hreg_u7_8 .x30 (by decide)).trans hu7_30)
      have hst_6_8 : Steps verifyImage u6 (kOrd + 10) (kOrd + 10) u8 := hstOrd.trans hstMrg
      refine ((SimRun.steps_then hst_6_8 hhp).bind
        (ideal₂ := fun ans => pure (chainNodeOf ans))
        (m₂ := 21)
        (P₂ := fun _ _ _ t nxt c =>
          t.pc = (if j = 0 then 0x1a94#64 else 0x1990#64) ∧
          t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (idx / 2) ∧
          t.getReg .x9 = BitVec.ofNat 64 who15 ∧ t.getReg .x18 = (packCw3 cwT).zeroExtend 64 ∧
          t.getReg .x19 = 0#64 ∧ t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
          t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
          RegsPreserved (.x8 :: .x19 :: fvCallClob) u6 t ∧ MemEqOutside ftsWorkRanges u6 t ∧
          c.steps ≤ 21 ∧ c.cycles ≤ 24 ∧ c.blocks = 0 ∧ c.calls = 0) ?_).conseq ?_ ?_
      · rintro u9 ans _ ⟨c', ⟨hu9pc, hm0, hm8, hm16, _, hregs9, hmem9, rfl⟩, -, rfl⟩ _
        have hstPost := symRun_sound fvSymTermPostHp (fv_code_sub (lo := 126) (len := 2) (by decide)) u9
          (by simpa using hu9pc) trivial
        set u10 := fvSymTermPostHp.res.st.toState u9 (fvSymTermPostHp.res.pc.eval u9) with hu10
        have hu10pc : u10.pc = 0x1a84#64 := by simp only [hu10, SymState.toState_pc, fvSymTermPostHp.res, E.eval]
        have hmemPost : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil fvMemTermPostHp u9 _
        obtain ⟨u11, hst128, hu11pc, hu11_14, hu11_15, hu11_16, hregs128, hmem128⟩ :=
          call_houtRed_chain (idx := 128) rfl rfl rfl u10 hu10pc ans
            ((hmemPost _).trans hm0) ((hmemPost _).trans hm8) ((hmemPost _).trans hm16)
            (by simp only [hu10, SymState.toState_getReg, fvSymTermPostHp.res, RegFile.get, E.eval])
            (by simp only [hu10, SymState.toState_getReg, fvSymTermPostHp.res, RegFile.get, E.eval])
        have hstChk := symRun_sound fvSymTermChk (fv_code_sub (lo := 129) (len := 1) (by decide)) u11
          (by simpa using hu11pc) trivial
        set u12 := fvSymTermChk.res.st.toState u11 (fvSymTermChk.res.pc.eval u11) with hu12
        have hmemChk : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil fvMemTermChk u11 _
        have hreg_8_12 : RegsPreserved fvCallClob u8 u12 := by
          have hr1 : RegsPreserved fvCallClob u8 u10 :=
            hregs9.trans (SymState.regsPreserved fvPresTermPostHp u9 _) (by decide) (by decide)
          have hr2 : RegsPreserved fvCallClob u8 u11 :=
            hr1.trans hregs128 (by decide) (by decide)
          exact hr2.trans (SymState.regsPreserved fvPresTermChk u11 _) (by decide) (by decide)
        have hmem_8_12 : MemEqOutside ftsWorkRanges u8 u12 :=
          hmem9.trans (fun a _ => (hmemChk a).trans ((hmem128 a).trans (hmemPost a)))
        have hu12_19 : u12.getReg .x19 = BitVec.ofNat 64 j := (hreg_8_12 .x19 (by decide)).trans hu8_19
        have hu12_14 : u12.getReg .x14 = nodeLo0 (chainNodeOf ans) :=
          ((SymState.regsPreserved fvPresTermChk u11 _ .x14 (by decide)).trans hu11_14)
        have hu12_15 : u12.getReg .x15 = nodeLo1 (chainNodeOf ans) :=
          ((SymState.regsPreserved fvPresTermChk u11 _ .x15 (by decide)).trans hu11_15)
        have hu12_16 : u12.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) :=
          ((SymState.regsPreserved fvPresTermChk u11 _ .x16 (by decide)).trans hu11_16)
        have hu11_19 : u11.getReg .x19 = BitVec.ofNat 64 j :=
          (hregs128 .x19 (by decide)).trans
            ((SymState.regsPreserved fvPresTermPostHp u9 _ .x19 (by decide)).trans
              ((hregs9 .x19 (by decide)).trans hu8_19))
        rcases hj with rfl | rfl
        · have hu12pc : u12.pc = 0x1a94#64 := by
            simp only [hu12, SymState.toState_pc, fvSymTermChk.res, E.eval, CmpOp.eval, hu11_19]
            rfl
          have htail : Steps verifyImage u9 19 22 u12 :=
            Steps.of_eq ((hstPost.trans hst128).trans hstChk) (by decide) (by decide)
          refine (SimRun.of_steps_val (chainNodeOf ans) htail).conseq (by decide) ?_
          rintro u12' _ _ ⟨rfl, rfl, rfl⟩ _
          exact ⟨hu12pc,
            (hreg_8_12 .x4 (by decide)).trans hu8_4,
            (hreg_8_12 .x8 (by decide)).trans hu8_8,
            (hreg_8_12 .x9 (by decide)).trans hu8_9,
            (hreg_8_12 .x18 (by decide)).trans hu8_18,
            hu12_19,
            (hreg_8_12 .x23 (by decide)).trans hu8_23,
            hu12_14, hu12_15, hu12_16,
            hreg_6_8.trans hreg_8_12 (by decide) (by decide),
            fun a ha => (hmem_8_12 a ha).trans ((hmemMrg a).trans (hmemOrd a)),
            by decide, by decide, rfl, rfl⟩
        · have hu12pc : u12.pc = 0x1a8c#64 := by
            simp only [hu12, SymState.toState_pc, fvSymTermChk.res, E.eval, CmpOp.eval, hu11_19]
            rfl
          have hstDec := symRun_sound fvSymTermDec (fv_code_sub (lo := 130) (len := 2) (by decide)) u12 hu12pc trivial
          set u13 := fvSymTermDec.res.st.toState u12 (fvSymTermDec.res.pc.eval u12) with hu13
          have hmemDec : ∀ a, u13.getMem a = u12.getMem a := SymState.memEq_of_nil fvMemTermDec u12 _
          have hregDec : RegsPreserved [.x19] u12 u13 := SymState.regsPreserved fvPresTermDec u12 _
          have hreg_8_13 : RegsPreserved (.x19 :: fvCallClob) u8 u13 :=
            hreg_8_12.trans hregDec (by decide) (by decide)
          have htail : Steps verifyImage u9 21 24 u13 :=
            Steps.of_eq (((hstPost.trans hst128).trans hstChk).trans hstDec) (by decide) (by decide)
          refine (SimRun.of_steps_val (chainNodeOf ans) htail).conseq (by decide) ?_
          rintro u13' _ _ ⟨rfl, rfl, rfl⟩ _
          exact ⟨by simp only [hu13, SymState.toState_pc, fvSymTermDec.res, E.eval]; rfl,
            (hregDec .x4 (by decide)).trans ((hreg_8_12 .x4 (by decide)).trans hu8_4),
            (hregDec .x8 (by decide)).trans ((hreg_8_12 .x8 (by decide)).trans hu8_8),
            (hregDec .x9 (by decide)).trans ((hreg_8_12 .x9 (by decide)).trans hu8_9),
            (hregDec .x18 (by decide)).trans ((hreg_8_12 .x18 (by decide)).trans hu8_18),
            by simp only [hu13, SymState.toState_getReg, fvSymTermDec.res, RegFile.get, E.eval, BinOp.eval, hu12_19]; rfl,
            (hregDec .x23 (by decide)).trans ((hreg_8_12 .x23 (by decide)).trans hu8_23),
            (hregDec .x14 (by decide)).trans hu12_14,
            (hregDec .x15 (by decide)).trans hu12_15,
            (hregDec .x16 (by decide)).trans hu12_16,
            hreg_6_8.trans hreg_8_13 (by decide) (by decide),
            fun a ha => (hmemDec a).trans ((hmem_8_12 a ha).trans ((hmemMrg a).trans (hmemOrd a))),
            by decide, by decide, rfl, rfl⟩
      · omega
      · rintro t nxt _ ⟨u9, ans, cₐ, c_b, ⟨cₐ', ⟨_, _, _, _, _, _, _, rfl⟩, -, rfl⟩, -,
          ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg6t, hmem6t, hstb, hcycb, hblkb, hcalb⟩, -, rfl⟩ _
        refine ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg6t, hmem6t, ?_, ?_, ?_, ?_⟩
        · simp only [ExecCost.add] at *; omega
        · simp only [ExecCost.add] at *; omega
        · simp only [ExecCost.add, hblkb]
        · simp only [ExecCost.add, hcalb]
    · rintro t nxt _ ⟨u6, sibj, cₐ, c_b, ⟨cₐ', ⟨hu6pc, _, _, _, hreg56, hmem56, hsta, hcyca, hblka, hcala⟩, -, rfl⟩, -,
        ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg6t, hmem6t, hstb, hcycb, hblkb, hcalb⟩, -, rfl⟩ _
      have hreg_5_t : RegsPreserved (.x8 :: .x19 :: fvCallClob) u5 t :=
        hreg56.trans hreg6t (by decide) (by decide)
      have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      refine ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16,
        hreg_1_5.trans hreg_5_t (by decide) (by decide),
        hmem_1_5.trans (hmem56.trans hmem6t), ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add, hqcyc] at *; omega
      · simp only [ExecCost.add, hblka, hblkb]; omega
      · simp only [ExecCost.add, hcala, hcalb]; omega
  · rintro t nxt _ ⟨u2, curj, c₁, c₂, ⟨c₁', ⟨_, _, _, _, hreg12, hmem12, hst1', hcyc1', hblk1, hcal1⟩, -, rfl⟩, -,
      ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16, hreg2t, hmem2t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hm_u_t : MemEqOutside ftsWorkRanges u t := hmem_u_1.trans hmem2t
    have hr_u_t : RegsPreserved fvLoopClob u t := hreg_u_1.trans hreg2t (by decide) (by decide)
    refine ⟨hpc, h4, h8, h9, h18, h19, h23, h14, h15, h16,
      roData_of_work hro hm_u_t, ranks_of_work hrk hm_u_t, narr_of_work hna hm_u_t,
      savedFrame_of_work hsp.1 hsf (hr_u_t .x2 (by decide)) hm_u_t,
      hr_u_t, hm_u_t, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add, fvSymTermJ0.res] at *; omega
    · have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      simp only [ExecCost.add, fvSymTermJ0.res, hqcyc] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]; rw [hcap]; omega
    · simp only [ExecCost.add, hcal1, hcal2]; rw [hcap]; omega

private theorem fvTermAndInit_spec (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = VR_PC_fts_ver_all) (hxs2 : s.getReg .x2 = sp)
    (hro : RoDataAt s) (hdig : DigFtsAt s pos path53) (hrk : FtsRanksAt s midRanks termRank)
    (hna : FtsNarrAt s p) :
    let x15 := path53 % 4
    let who15 := (path53 / 4) % W_FULL
    let cwT := decodeTermCw termRank
    let idealTerm : OracleComp HashSpec Node := do
      let gtop ← ftsGuardChainM pos S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
      let cur := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who15 x15 gtop))
      let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
      let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
      let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
      let i0 := x15 / 2
      let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
      let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))
    SimRun verifyImage s idealTerm 1087
      (fun t cur c =>
        t.pc = 0x1a9c#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x20 = 15#64 ∧
        t.getReg .x21 = 7#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 cur ∧
        t.getReg .x15 = nodeLo1 cur ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s t sp ∧
        RegsPreserved fvLoopAllClob s t ∧
        MemEqOutside (ftsMemRanges sp) s t ∧
        c.steps ≤ 1087 ∧
        c.cycles ≤ 4995 ∧
        c.blocks = 29 ∧
        c.calls = 29) := by
  intro x15 who15 cwT idealTerm
  have hcw := decodeTermCw_bounds termRank
  have hsum : cwT 0 + cwT 1 + cwT 2 = 12 := hcw.2.2.2
  have hpos := hdig.1; have hpath := hdig.2.1
  obtain ⟨u, hstPro, hupc, hu4, hu8, hu9, hu10, hu18, hu23, hsfu, hregsu, hmemu⟩ :=
    fvPrologue_steps pos path53 midRanks termRank sp hsp s hpc hxs2 hro hdig hrk
  have hm_u : MemEqOutside (ftsMemRanges sp) s u :=
    memEqOutside_mono (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
      exact ⟨(sp.toNat - 64, sp.toNat), by simp [ftsMemRanges], le_rfl, le_rfl⟩) hmemu
  have hro_u : RoDataAt u := hro.of_memEqOutside hmemu (fun rng hrng => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; exact hsp.2.1)
  have hrk_u : FtsRanksAt u midRanks termRank := by
    have hget : ∀ b < 17, u.getByte (ADDR_RANKS + BitVec.ofNat 64 b) = s.getByte (ADDR_RANKS + BitVec.ofNat 64 b) := by
      intro b hb
      apply hmemu.getByte (fun rng hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ⟨by omega, hsp.2.2⟩)
      intro rng hrng
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
      have h1 : (ADDR_RANKS : Word).toNat = 0x1280 := rfl
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨fun r => (hget r.val (by have := r.isLt; unfold R_MID at *; omega)).trans (hrk.1 r),
      (hget 16 (by decide)).trans hrk.2⟩
  have hna_u : FtsNarrAt u p := by
    have hslot : ∀ idx (hidx : idx < 180) nd, NarrAt s idx nd → NarrAt u idx nd := by
      intro idx hidx nd hnd
      have ha : ∀ off ≤ 16, u.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
        intro off hoff; apply hmemu; intro rng hrng
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
        have hna_toNat : (narrAddr idx + BitVec.ofNat 64 off).toNat = 8192 + 32 * idx + off := by
          rw [narrAddr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h64,
            Nat.mod_eq_of_lt (by omega : 8192 + 32 * idx < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : off < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : 8192 + 32 * idx + off < 18446744073709551616)]
        rw [hna_toNat]; omega
      exact ⟨by simpa only [BitVec.add_zero] using (ha 0 (by decide)).trans (by simpa only [BitVec.add_zero] using hnd.1),
             (ha 8 (by decide)).trans hnd.2.1, (ha 16 (by decide)).trans hnd.2.2⟩
    exact ⟨hslot 4 (by decide) _ hna.1, fun i => hslot (5 + i.val) (by omega) _ (hna.2.1 i),
      fun i => hslot (137 + i.val) (by omega) _ (hna.2.2 i)⟩
  have hleaf := fvTermLeaf_spec pos path53 midRanks termRank p sp s hsp hpos hpath u hupc
    hu4 hu8 hu9 hu10 hu18 hu23 hro_u hrk_u hna_u hsfu
  have hideal : idealTerm = ((do
      let gtop ← ftsGuardChainM pos S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
      pure (chainNodeOf (← HashSpec.query (wireFtsLeaf pos who15 x15 gtop)))) >>= fun cur => do
        let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
        let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
        let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
        let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
        let i0 := x15 / 2
        let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
        let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))) := by
    simp [idealTerm, bind_assoc]
  rw [hideal]
  refine ((SimRun.steps_then hstPro hleaf).bind
    (ideal₂ := fun cur => do
      let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
      let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
      let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
      let i0 := x15 / 2
      let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
      let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0))))
    (m₂ := 650 + 28 * (cwT 1 + cwT 0))
    (P₂ := fun u1 _ _ t cur c =>
      t.pc = 0x1a9c#64 ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x20 = 15#64 ∧ t.getReg .x21 = 7#64 ∧
      t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
      t.getReg .x14 = nodeLo0 cur ∧ t.getReg .x15 = nodeLo1 cur ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) ∧
      RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
      FtsSavedFrame s t sp ∧ RegsPreserved fvLoopClob u1 t ∧ MemEqOutside ftsWorkRanges u1 t ∧
      c.steps ≤ 650 + 28 * (cwT 1 + cwT 0) ∧ c.cycles ≤ 2762 + 160 * (cwT 1 + cwT 0) ∧
      c.blocks = 16 + cwT 1 + cwT 0 ∧ c.calls = 16 + cwT 1 + cwT 0)
    ?_).conseq ?_ ?_
  · rintro u1 cur _ ⟨c₁', ⟨hu1pc, hu1_4, hu1_8, hu1_9, hu1_18, hu1_19, hu1_23, hu1_14, hu1_15, hu1_16,
      hro1, hrk1, hna1, hsf1, _, _, _, _, _, _⟩, -, rfl⟩ _
    have hstep1 := fvTermJ_step pos path53 midRanks termRank p sp s hsp hpos hpath 1 x15 (Or.inr rfl)
      (Nat.mod_lt _ (by decide)) cur u1 hu1pc hu1_4 hu1_8 hu1_9 hu1_18 hu1_19 hu1_23 hu1_14 hu1_15 hu1_16
      hro1 hrk1 hna1 hsf1
    have hstep1_eq : (do
        let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
        let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
        let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
        let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
        let i0 := x15 / 2
        let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
        let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))) =
      ((do
        let curj ← ftsGuardChainM pos S_TERM 1 (path53 / 4 % W_FULL) x15 false 0 (if 1 = 0 then CAPS_TERM_0 else CAPS_TERM_1) cur
        let sibj ← ftsGuardChainM pos S_TERM 1 (path53 / 4 % W_FULL) (x15 ^^^ 1) false
          ((if 1 = 0 then CAPS_TERM_0 else CAPS_TERM_1) - decodeTermCw termRank ⟨1, by omega⟩)
          (decodeTermCw termRank ⟨1, by omega⟩) (if hj1 : 1 = 1 then p.chains ⟨0, by decide⟩ else p.chains ⟨1, by decide⟩)
        let (lt, rt) := if x15 % 2 = 0 then (curj, sibj) else (sibj, curj)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 (path53 / 4 % W_FULL) (x15 / 2) lt rt)))) >>= fun cur' => do
          let i0 := x15 / 2
          let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur'
          let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
          let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
          pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))) := by
      simp only [who15, cwT, if_neg (by decide : ¬((1 : Nat) = 0)), dif_pos (rfl : (1 : Nat) = 1),
        bind_assoc, pure_bind]; rfl
    rw [hstep1_eq]
    have h0fin : ∀ h : 0 < 3, decodeTermCw termRank ⟨0, h⟩ = cwT 0 := fun _ => rfl
    have h1fin : ∀ h : 1 < 3, decodeTermCw termRank ⟨1, h⟩ = cwT 1 := fun _ => rfl
    have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
    refine (hstep1.bind
      (ideal₂ := fun cur' => do
        let i0 := x15 / 2
        let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur'
        let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0))))
      (m₂ := 326 + 28 * cwT 0)
      (P₂ := fun u2 _ _ t cur'' c =>
        t.pc = 0x1a9c#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x20 = 15#64 ∧ t.getReg .x21 = 7#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 4) ∧
        t.getReg .x14 = nodeLo0 cur'' ∧ t.getReg .x15 = nodeLo1 cur'' ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur'') ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s t sp ∧ RegsPreserved fvLoopClob u2 t ∧ MemEqOutside ftsWorkRanges u2 t ∧
        c.steps ≤ 326 + 28 * cwT 0 ∧ c.cycles ≤ 1382 + 160 * cwT 0 ∧
        c.blocks = 8 + cwT 0 ∧ c.calls = 8 + cwT 0)
      ?_).conseq ?_ ?_
    · rintro u2 cur' _ ⟨hu2pc, hu2_4, hu2_8, hu2_9, hu2_18, hu2_19, hu2_23, hu2_14, hu2_15, hu2_16,
        hro2, hrk2, hna2, hsf2, _, _, _, _, _, _⟩ _
      have hstep0 := fvTermJ_step pos path53 midRanks termRank p sp s hsp hpos hpath 0 (x15 / 2) (Or.inl rfl)
        (by have : x15 < 4 := Nat.mod_lt _ (by decide); omega) cur' u2 (by simpa using hu2pc)
        hu2_4 hu2_8 hu2_9 hu2_18 hu2_19 hu2_23 hu2_14 hu2_15 hu2_16 hro2 hrk2 hna2 hsf2
      have h0ne1 : ¬((0 : Nat) = 1) := by decide
      simp only [h0fin, if_pos (rfl : (0 : Nat) = 0), dif_neg h0ne1] at hstep0
      have h_ideal0 : (do
          let curj ← ftsGuardChainM pos S_TERM 0 who15 (x15 / 2) false 0 CAPS_TERM_0 cur'
          let sibj ← ftsGuardChainM pos S_TERM 0 who15 ((x15 / 2) ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
          let (lt, rt) := if (x15 / 2) % 2 = 0 then (curj, sibj) else (sibj, curj)
          pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 ((x15 / 2) / 2) lt rt)))) =
        (do
          let i0 := x15 / 2
          let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur'
          let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
          let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
          pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))) := by
        apply congrArg (Bind.bind _); funext curj
        apply congrArg (Bind.bind _); funext sibj
        have hi0 : (x15 / 2) / 2 = 0 := by have : x15 < 4 := Nat.mod_lt _ (by decide); omega
        dsimp only
        rw [hi0]
      rw [← h_ideal0]
      refine (hstep0.then_steps (fun t _ _ ⟨hpc3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ _ =>
        symRun_sound fvSymMidInit (fv_code_sub (lo := 132) (len := 2) (by decide)) t
          (by simpa using hpc3) trivial)).conseq (by simp only [fvSymMidInit.res]; omega) ?_
      rintro t cur'' _ ⟨u3, _, ⟨hpc3, h3_4, _, _, _, _, h3_23, h3_14, h3_15, h3_16, hro3, hrk3, hna3, hsf3, hreg3, hmem3, hst3, hcyc3, hblk3, hcal3⟩,
        -, rfl, rfl⟩ _
      have hmemInit : ∀ a, (fvSymMidInit.res.st.toState u3 (fvSymMidInit.res.pc.eval u3)).getMem a = u3.getMem a :=
        SymState.memEq_of_nil fvMemMidInit u3 _
      have hregInit : RegsPreserved [.x20, .x21] u3 (fvSymMidInit.res.st.toState u3 (fvSymMidInit.res.pc.eval u3)) :=
        SymState.regsPreserved fvPresMidInit u3 _
      have hm_2_t : MemEqOutside ftsWorkRanges u2 (fvSymMidInit.res.st.toState u3 (fvSymMidInit.res.pc.eval u3)) :=
        hmem3.trans (fun a _ => hmemInit a)
      have hr_2_t : RegsPreserved fvLoopClob u2 (fvSymMidInit.res.st.toState u3 (fvSymMidInit.res.pc.eval u3)) :=
        hreg3.trans hregInit (by decide) (by decide)
      refine ⟨by simp only [SymState.toState_pc, fvSymMidInit.res, E.eval]; rfl,
        (hregInit .x4 (by decide)).trans h3_4,
        by simp only [SymState.toState_getReg, fvSymMidInit.res, RegFile.get, E.eval]; rfl,
        by simp only [SymState.toState_getReg, fvSymMidInit.res, RegFile.get, E.eval]; rfl,
        (hregInit .x23 (by decide)).trans h3_23,
        (hregInit .x14 (by decide)).trans h3_14,
        (hregInit .x15 (by decide)).trans h3_15,
        (hregInit .x16 (by decide)).trans h3_16,
        roData_of_work hro3 (fun a _ => hmemInit a),
        ranks_of_work hrk3 (fun a _ => hmemInit a),
        narr_of_work hna3 (fun a _ => hmemInit a),
        savedFrame_of_work hsp.1 hsf3 (hregInit .x2 (by decide)) (fun a _ => hmemInit a),
        hr_2_t, hm_2_t, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add, fvSymMidInit.res] at *; omega
      · simp only [ExecCost.add, fvSymMidInit.res, hqcyc] at *; omega
      · simp only [ExecCost.add, hblk3]; omega
      · simp only [ExecCost.add, hcal3]; omega
    · simp only [h1fin]; omega
    · rintro t cur'' _ ⟨u2, cur', cₐ, c_b, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg12, hmem12, hst1', hcyc1', hblk1, hcal1⟩, -,
        ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hro', hrk', hna', hsf', hreg2t, hmem2t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
      refine ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hro', hrk', hna', hsf',
        hreg12.trans hreg2t (by decide) (by decide), hmem12.trans hmem2t, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add, h0fin, h1fin] at *; omega
      · simp only [ExecCost.add, h0fin, h1fin, hqcyc] at *; omega
      · simp only [ExecCost.add, hblk1, hblk2, h0fin, h1fin]; omega
      · simp only [ExecCost.add, hcal1, hcal2, h0fin, h1fin]; omega
  · change 27 + (74 + 28 * cwT 2) + (650 + 28 * (cwT 1 + cwT 0)) ≤ 1087; omega
  · rintro t cur _ ⟨u1, cur0, c₁, c₂, ⟨c₁', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg_u_1, hmem_u_1, hst1, hcyc1, hblk1, hcal1⟩, -, rfl⟩, -,
      ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hro', hrk', hna', hsf', hreg1t, hmem1t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hreg_ut : RegsPreserved fvLoopClob u t := hreg_u_1.trans hreg1t (by decide) (by decide)
    have hreg_st : RegsPreserved fvLoopAllClob s t :=
      hregsu.trans hreg_ut (by decide) (by decide)
    have hmem_st : MemEqOutside (ftsMemRanges sp) s t := hm_u.trans (memEqOutside_work_to_fts (hmem_u_1.trans hmem1t))
    have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
    have h2fin : decodeTermCw termRank 2 = cwT 2 := rfl
    refine ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hro', hrk', hna', hsf', hreg_st, hmem_st, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add, h2fin] at *; omega
    · simp only [ExecCost.add, hqcyc, h2fin] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2, h2fin]; omega
    · simp only [ExecCost.add, hcal1, hcal2, h2fin]; omega

/-! ### Stage 5c: `16` Seedless `L = 3` Mid Rows (`s = 15..0`, `j = 2, 1, 0`) -/

private theorem fvMidJ_step (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53)
    (s_row j who chIdx slotBase : Nat) (hs_row : s_row < 16) (hj : j < 3)
    (hwho : who < 512) (hidx : chIdx < 8) (hslot : 7 ≤ slotBase ∧ slotBase ≤ 54)
    (sibSlot cur : Node) (hna_slot : ∀ st, FtsNarrAt st p → NarrAt st slotBase sibSlot)
    (cw : Cw3) (hcw0 : cw 0 ≤ 7) (hcw1 : cw 1 ≤ 7) (hcw2 : cw 2 ≤ 6)
    (u : MachineState) (hpc : u.pc = 0x1ad0#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu8 : u.getReg .x8 = BitVec.ofNat 64 chIdx)
    (hu9 : u.getReg .x9 = BitVec.ofNat 64 who)
    (hu18 : u.getReg .x18 = (packCw3 cw).zeroExtend 64)
    (hu19 : u.getReg .x19 = BitVec.ofNat 64 j)
    (hu20 : u.getReg .x20 = BitVec.ofNat 64 s_row)
    (hu21 : u.getReg .x21 = BitVec.ofNat 64 slotBase)
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))))
    (hu14 : u.getReg .x14 = nodeLo0 cur)
    (hu15 : u.getReg .x15 = nodeLo1 cur)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hro : RoDataAt u) (hrk : FtsRanksAt u midRanks termRank) (hna : FtsNarrAt u p)
    (hsf : FtsSavedFrame s0 u sp) :
    let idealJ : OracleComp HashSpec Node := do
      let curj ← ftsGuardChainM pos s_row j who chIdx false 0 7 cur
      let sibj ← ftsGuardChainM pos s_row j who (chIdx ^^^ 1) false (7 - cw ⟨j, hj⟩) (cw ⟨j, hj⟩) sibSlot
      let (lt, rt) := if chIdx % 2 = 0 then (curj, sibj) else (sibj, curj)
      let ans ← HashSpec.query (wireFtsNode pos s_row j who (chIdx / 2) lt rt)
      pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans)
    SimRun verifyImage u idealJ (329 + 28 * cw ⟨j, hj⟩)
      (fun t nxt c =>
        t.pc = (if j = 0 then (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) else 0x1ad0#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x8 = BitVec.ofNat 64 (chIdx / 2) ∧
        t.getReg .x9 = BitVec.ofNat 64 who ∧
        t.getReg .x18 = (packCw3 cw).zeroExtend 64 ∧
        (0 < j → t.getReg .x19 = BitVec.ofNat 64 (j - 1)) ∧
        (0 < j → t.getReg .x20 = BitVec.ofNat 64 s_row) ∧
        (j = 0 → 0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) ∧
        t.getReg .x14 = nodeLo0 nxt ∧
        t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 329 + 28 * cw ⟨j, hj⟩ ∧
        c.cycles ≤ 1385 + 160 * cw ⟨j, hj⟩ ∧
        c.blocks = 8 + cw ⟨j, hj⟩ ∧
        c.calls = 8 + cw ⟨j, hj⟩) := by
  intro idealJ
  have hcw0' : cw 0 ≤ 12 := by omega
  have hcw1' : cw 1 ≤ 12 := by omega
  have hcw2' : cw 2 ≤ 12 := by omega
  have hcwj : cw ⟨j, hj⟩ ≤ 7 := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
    · exact hcw0
    · exact hcw1
    · exact Nat.le_trans hcw2 (by decide)
  have hpk := packCw3_zeroExtend cw hcw0' hcw1' hcw2'
  -- Block MidJ0 [147..161) -> run_chain active
  have hst0 := symRun_sound fvSymMidJ0 (fv_code_sub (lo := 147) (len := 14) (by decide)) u hpc trivial
  set u1 := fvSymMidJ0.res.st.toState u (fvSymMidJ0.res.pc.eval u) with hu1
  have hu1pc : u1.pc = 0x1b08#64 := by simp only [hu1, SymState.toState_pc, fvSymMidJ0.res, E.eval]
  have hmem0 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil fvMemMidJ0 u _
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard s_row j who chIdx) := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval, BinOp.eval,
      hu8, hu9, hu19, hu20]
    exact w0FtsGuard_bv s_row j who chIdx (by omega) (by omega) hwho hidx
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 pos := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval, hu4]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 0 := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval]
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 7 := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval]
  have hu1_14 : u1.getReg .x14 = nodeLo0 cur := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval, hu14]
  have hu1_15 : u1.getReg .x15 = nodeLo1 cur := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval, hu15]
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval, hu16]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 (if false then 1 else 0) := by
    simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval]; rfl
  have hrc1 := call_runChain (idx := 161) rfl rfl rfl u1 hu1pc pos s_row j who chIdx false 0 7 cur
    (by unfold w0FtsGuard TAG_FTS_GUARD; omega) (by decide)
    hu1_10 hu1_11 hu1_12 hu1_13 hu1_14 hu1_15 hu1_16 hu1_17
  have hreg_u_1 : RegsPreserved (.x27 :: fvCallNoNodeClob) u u1 := SymState.regsPreserved fvPresMidJ0 u _
  have hmem_u_1 : MemEqOutside ftsWorkRanges u u1 := fun a _ => hmem0 a
  refine ((SimRun.steps_then hst0 hrc1).bind
    (ideal₂ := fun curj => do
      let sibj ← ftsGuardChainM pos s_row j who (chIdx ^^^ 1) false (7 - cw ⟨j, hj⟩) (cw ⟨j, hj⟩) sibSlot
      let (lt, rt) := if chIdx % 2 = 0 then (curj, sibj) else (sibj, curj)
      let ans ← HashSpec.query (wireFtsNode pos s_row j who (chIdx / 2) lt rt)
      pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans))
    (m₂ := 106 + 28 * cw ⟨j, hj⟩)
    (P₂ := fun _ _ _ t nxt c =>
      t.pc = (if j = 0 then (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) else 0x1ad0#64) ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (chIdx / 2) ∧
      t.getReg .x9 = BitVec.ofNat 64 who ∧ t.getReg .x18 = (packCw3 cw).zeroExtend 64 ∧
      (0 < j → t.getReg .x19 = BitVec.ofNat 64 (j - 1)) ∧
      (0 < j → t.getReg .x20 = BitVec.ofNat 64 s_row) ∧
      (j = 0 → 0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) ∧
      t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) ∧
      t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
      RegsPreserved (.x8 :: .x19 :: .x20 :: .x21 :: .x24 :: .x25 :: .x26 :: fvCallClob) u1 t ∧ MemEqOutside ftsWorkRanges u1 t ∧
      c.steps ≤ 106 + 28 * cw ⟨j, hj⟩ ∧
      c.cycles ≤ 238 + 160 * cw ⟨j, hj⟩ ∧
      c.blocks = 1 + cw ⟨j, hj⟩ ∧
      c.calls = 1 + cw ⟨j, hj⟩)
    ?_).conseq ?_ ?_
  · rintro u2 curj _ ⟨c₁', ⟨hu2pc, hu2_14, hu2_15, hu2_16, hregs2, hmem2, -, -, _, _⟩, -, rfl⟩ _
    have hreg_u_2 : RegsPreserved (.x27 :: fvCallClob) u u2 := hreg_u_1.trans hregs2 (by decide) (by decide)
    have hmem_u_2 : MemEqOutside ftsWorkRanges u u2 := hmem_u_1.trans hmem2
    have hu2_4  : u2.getReg .x4  = BitVec.ofNat 64 pos := (hreg_u_2 .x4 (by decide)).trans hu4
    have hu2_8  : u2.getReg .x8  = BitVec.ofNat 64 chIdx := (hreg_u_2 .x8 (by decide)).trans hu8
    have hu2_9  : u2.getReg .x9  = BitVec.ofNat 64 who := (hreg_u_2 .x9 (by decide)).trans hu9
    have hu2_18 : u2.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hreg_u_2 .x18 (by decide)).trans hu18
    have hu2_19 : u2.getReg .x19 = BitVec.ofNat 64 j := (hreg_u_2 .x19 (by decide)).trans hu19
    have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 s_row := (hreg_u_2 .x20 (by decide)).trans hu20
    have hu2_21 : u2.getReg .x21 = BitVec.ofNat 64 slotBase := (hreg_u_2 .x21 (by decide)).trans hu21
    have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) :=
      (hreg_u_2 .x23 (by decide)).trans hu23
    have hst1 := symRun_sound fvSymMidJ1 (fv_code_sub (lo := 162) (len := 4) (by decide)) u2
      (by simpa using hu2pc) trivial
    set u3 := fvSymMidJ1.res.st.toState u2 (fvSymMidJ1.res.pc.eval u2) with hu3
    have hu3pc : u3.pc = 0x1b1c#64 := by simp only [hu3, SymState.toState_pc, fvSymMidJ1.res, E.eval]
    have hmem1 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil fvMemMidJ1 u2 _
    have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 slotBase := by
      simp only [hu3, SymState.toState_getReg, fvSymMidJ1.res, RegFile.get, E.eval, hu2_21]
    have hna3 : NarrAt u3 slotBase sibSlot := hna_slot u3 (narr_of_work hna (hmem_u_2.trans (fun a _ => hmem1 a)))
    obtain ⟨u4, hst166, hu4pc, hu4_14, hu4_15, hu4_16, hregs166, hmem166⟩ :=
      call_readNarr (idx := 166) rfl rfl rfl u3 hu3pc slotBase (by omega) sibSlot hna3 hu3_10
    have hreg_2_4 : RegsPreserved (.x24 :: .x25 :: .x26 :: fvCallClob) u2 u4 :=
      (SymState.regsPreserved fvPresMidJ1 u2 _).trans hregs166 (by decide) (by decide)
    have hu4_24 : u4.getReg .x24 = nodeLo0 curj := by
      rw [hregs166 .x24 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymMidJ1.res, RegFile.get, E.eval, hu2_14]
    have hu4_25 : u4.getReg .x25 = nodeLo1 curj := by
      rw [hregs166 .x25 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymMidJ1.res, RegFile.get, E.eval, hu2_15]
    have hu4_26 : u4.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := by
      rw [hregs166 .x26 (by decide)]; simp only [hu3, SymState.toState_getReg, fvSymMidJ1.res, RegFile.get, E.eval, hu2_16]
    have hu4_4  : u4.getReg .x4  = BitVec.ofNat 64 pos := (hreg_2_4 .x4 (by decide)).trans hu2_4
    have hu4_8  : u4.getReg .x8  = BitVec.ofNat 64 chIdx := (hreg_2_4 .x8 (by decide)).trans hu2_8
    have hu4_9  : u4.getReg .x9  = BitVec.ofNat 64 who := (hreg_2_4 .x9 (by decide)).trans hu2_9
    have hu4_18 : u4.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hreg_2_4 .x18 (by decide)).trans hu2_18
    have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 j := (hreg_2_4 .x19 (by decide)).trans hu2_19
    have hu4_20 : u4.getReg .x20 = BitVec.ofNat 64 s_row := (hreg_2_4 .x20 (by decide)).trans hu2_20
    have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 slotBase := (hreg_2_4 .x21 (by decide)).trans hu2_21
    have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) :=
      (hreg_2_4 .x23 (by decide)).trans hu2_23
    have hu4_27 : u4.getReg .x27 = 7#64 := by
      rw [hregs166 .x27 (by decide)]
      have : u3.getReg .x27 = u2.getReg .x27 := SymState.regsPreserved fvPresMidJ1 u2 _ .x27 (by decide)
      rw [this, hregs2 .x27 (by decide)]
      simp only [hu1, SymState.toState_getReg, fvSymMidJ0.res, RegFile.get, E.eval]
    have hst2 := symRun_sound fvSymMidJ2 (fv_code_sub (lo := 167) (len := 17) (by decide)) u4 hu4pc trivial
    set u5 := fvSymMidJ2.res.st.toState u4 (fvSymMidJ2.res.pc.eval u4) with hu5
    have hu5pc : u5.pc = 0x1b64#64 := by simp only [hu5, SymState.toState_pc, fvSymMidJ2.res, E.eval]
    have hmem2' : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil fvMemMidJ2 u4 _
    have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 (cw ⟨j, hj⟩) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_18, hu4_19, hpk]
      exact cw3_byte_extract cw hcw0' hcw1' hcw2' j hj
    have hu5_12 : u5.getReg .x12 = BitVec.ofNat 64 (7 - cw ⟨j, hj⟩) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_27, hu4_18, hu4_19, hpk]
      have hsh3 : ((3#64 : Word).toNat % 64) = 3 := rfl
      rw [hsh3, cw3_byte_extract cw hcw0' hcw1' hcw2' j hj]
      exact bv_ofNat_sub hcwj (by decide)
    have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 (w0FtsGuard s_row j who (chIdx ^^^ 1)) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_8, hu4_9, hu4_19, hu4_20]
      rw [bv_xor_one_ofNat (by omega)]
      exact w0FtsGuard_bv s_row j who (chIdx ^^^ 1) (by omega) (by omega) hwho
        (by have : chIdx ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide); omega)
    have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 pos := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, hu4_4]
    have hu5_14 : u5.getReg .x14 = nodeLo0 sibSlot := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, hu4_14]
    have hu5_15 : u5.getReg .x15 = nodeLo1 sibSlot := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, hu4_15]
    have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sibSlot) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, hu4_16]
    have hu5_17 : u5.getReg .x17 = BitVec.ofNat 64 (if false then 1 else 0) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval]; rfl
    have hrc2 := call_runChain (idx := 184) rfl rfl rfl u5 hu5pc pos s_row j who (chIdx ^^^ 1) false
      (7 - cw ⟨j, hj⟩) (cw ⟨j, hj⟩) sibSlot
      (by unfold w0FtsGuard TAG_FTS_GUARD
          have : chIdx ^^^ 1 < 8 := Nat.xor_lt_two_pow (n := 3) (by omega) (by decide)
          omega)
      (by omega) hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_15 hu5_16 hu5_17
    have hst_2_5 : Steps verifyImage u2 29 29 u5 := Steps.of_eq ((hst1.trans hst166).trans hst2) (by decide) (by decide)
    have hreg_2_5 : RegsPreserved (.x21 :: .x24 :: .x25 :: .x26 :: fvCallClob) u2 u5 :=
      hreg_2_4.trans (SymState.regsPreserved fvPresMidJ2 u4 _) (by decide) (by decide)
    have hmem_2_5 : MemEqOutside ftsWorkRanges u2 u5 := fun a _ => (hmem2' a).trans ((hmem166 a).trans (hmem1 a))
    have hu5_21 : u5.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) := by
      simp only [hu5, SymState.toState_getReg, fvSymMidJ2.res, RegFile.get, E.eval, BinOp.eval, hu4_21]
      exact bv_ofNat_add slotBase 1
    have hreg_1_5 : RegsPreserved (.x21 :: .x24 :: .x25 :: .x26 :: fvCallClob) u1 u5 :=
      hregs2.trans hreg_2_5 (by decide) (by decide)
    have hmem_1_5 : MemEqOutside ftsWorkRanges u1 u5 := hmem2.trans hmem_2_5
    have hu5_24 : u5.getReg .x24 = nodeLo0 curj := (SymState.regsPreserved fvPresMidJ2 u4 _ .x24 (by decide)).trans hu4_24
    have hu5_25 : u5.getReg .x25 = nodeLo1 curj := (SymState.regsPreserved fvPresMidJ2 u4 _ .x25 (by decide)).trans hu4_25
    have hu5_26 : u5.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := (SymState.regsPreserved fvPresMidJ2 u4 _ .x26 (by decide)).trans hu4_26
    have hpair_eq : (fun sibj => (do
        let (lt, rt) := if chIdx % 2 = 0 then (curj, sibj) else (sibj, curj)
        let ans ← HashSpec.query (wireFtsNode pos s_row j who (chIdx / 2) lt rt)
        pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans) : OracleComp HashSpec Node)) =
      (fun sibj => (do
        let lt := if chIdx % 2 = 0 then curj else sibj
        let rt := if chIdx % 2 = 0 then sibj else curj
        let ans ← HashSpec.query (wireFtsNode pos s_row j who (chIdx / 2) lt rt)
        pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans) : OracleComp HashSpec Node)) := by
      funext sibj; split_ifs <;> rfl
    rw [hpair_eq]
    refine ((SimRun.steps_then hst_2_5 hrc2).bind
      (ideal₂ := fun sibj => do
        let lt := if chIdx % 2 = 0 then curj else sibj
        let rt := if chIdx % 2 = 0 then sibj else curj
        let ans ← HashSpec.query (wireFtsNode pos s_row j who (chIdx / 2) lt rt)
        pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans))
      (m₂ := 64)
      (P₂ := fun u6' _ _ t nxt c =>
        t.pc = (if j = 0 then (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) else 0x1ad0#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (chIdx / 2) ∧
        t.getReg .x9 = BitVec.ofNat 64 who ∧ t.getReg .x18 = (packCw3 cw).zeroExtend 64 ∧
        (0 < j → t.getReg .x19 = BitVec.ofNat 64 (j - 1)) ∧
        (0 < j → t.getReg .x20 = BitVec.ofNat 64 s_row) ∧
        (j = 0 → 0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) ∧
        t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RegsPreserved (.x8 :: .x19 :: .x20 :: fvCallClob) u6' t ∧ MemEqOutside ftsWorkRanges u6' t ∧
        c.steps ≤ 64 ∧ c.cycles ≤ 66 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1)
      ?_).conseq ?_ ?_
    · rintro u6 sibj _ ⟨c', ⟨hu6pc, hu6_14, hu6_15, hu6_16, hregs6, hmem6, -, -, _, _⟩, -, rfl⟩ _
      have hreg_2_6 : RegsPreserved (.x21 :: .x24 :: .x25 :: .x26 :: fvCallClob) u2 u6 := hreg_2_5.trans hregs6 (by decide) (by decide)
      have hu6_4  : u6.getReg .x4  = BitVec.ofNat 64 pos := (hreg_2_6 .x4 (by decide)).trans hu2_4
      have hu6_8  : u6.getReg .x8  = BitVec.ofNat 64 chIdx := (hreg_2_6 .x8 (by decide)).trans hu2_8
      have hu6_9  : u6.getReg .x9  = BitVec.ofNat 64 who := (hreg_2_6 .x9 (by decide)).trans hu2_9
      have hu6_18 : u6.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hreg_2_6 .x18 (by decide)).trans hu2_18
      have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 j := (hreg_2_6 .x19 (by decide)).trans hu2_19
      have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 s_row := (hreg_2_6 .x20 (by decide)).trans hu2_20
      have hu6_21 : u6.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) := (hregs6 .x21 (by decide)).trans hu5_21
      have hu6_23 : u6.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) :=
        (hreg_2_6 .x23 (by decide)).trans hu2_23
      have hu6_24 : u6.getReg .x24 = nodeLo0 curj := (hregs6 .x24 (by decide)).trans hu5_24
      have hu6_25 : u6.getReg .x25 = nodeLo1 curj := (hregs6 .x25 (by decide)).trans hu5_25
      have hu6_26 : u6.getReg .x26 = BitVec.ofNat 64 (nodeHiBit curj) := (hregs6 .x26 (by decide)).trans hu5_26
      have hord : ∃ u7 : MachineState, ∃ k, k ≤ 9 ∧
          Steps verifyImage u6 k k u7 ∧ u7.pc = 0x1b98#64 ∧
          u7.getReg .x14 = nodeLo0 (if chIdx % 2 = 0 then curj else sibj) ∧
          u7.getReg .x15 = nodeLo1 (if chIdx % 2 = 0 then curj else sibj) ∧
          u7.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if chIdx % 2 = 0 then curj else sibj)) ∧
          u7.getReg .x28 = nodeLo0 (if chIdx % 2 = 0 then sibj else curj) ∧
          u7.getReg .x29 = nodeLo1 (if chIdx % 2 = 0 then sibj else curj) ∧
          u7.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (if chIdx % 2 = 0 then sibj else curj)) ∧
          RegsPreserved [.x5, .x14, .x15, .x16, .x28, .x29, .x30] u6 u7 ∧ (∀ a, u7.getMem a = u6.getMem a) := by
        have hstBr := symRun_sound fvSymMidOrdBr (fv_code_sub (lo := 185) (len := 2) (by decide)) u6
          (by simpa using hu6pc) trivial
        set u6b := fvSymMidOrdBr.res.st.toState u6 (fvSymMidOrdBr.res.pc.eval u6) with hu6b
        have hmemBr : ∀ a, u6b.getMem a = u6.getMem a := SymState.memEq_of_nil fvMemMidOrdBr u6 _
        have hregBr : RegsPreserved [.x5] u6 u6b := SymState.regsPreserved fvPresMidOrdBr u6 _
        have hbit : (u6.getReg .x8 &&& 1#64) = BitVec.ofNat 64 (chIdx % 2) := by
          rw [hu6_8]; exact bv_and_mask_ofNat (by omega) (k := 1) rfl (by decide)
        by_cases he : chIdx % 2 = 0
        · have hu6bpc : u6b.pc = 0x1b70#64 := by
            simp only [hu6b, SymState.toState_pc, fvSymMidOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, he]
            rfl
          have hstE := symRun_sound fvSymMidOrdEven (fv_code_sub (lo := 187) (len := 7) (by decide)) u6b hu6bpc trivial
          set u7 := fvSymMidOrdEven.res.st.toState u6b (fvSymMidOrdEven.res.pc.eval u6b) with hu7
          have hmemE : ∀ a, u7.getMem a = u6b.getMem a := SymState.memEq_of_nil fvMemMidOrdEven u6b _
          refine ⟨u7, 9, by decide, hstBr.trans hstE,
            by simp only [hu7, SymState.toState_pc, fvSymMidOrdEven.res, E.eval],
            ?_, ?_, ?_, ?_, ?_, ?_,
            hregBr.trans (SymState.regsPreserved fvPresMidOrdEven u6b _) (by decide) (by decide),
            fun a => (hmemE a).trans (hmemBr a)⟩
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x24 (by decide)).trans hu6_24
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x25 (by decide)).trans hu6_25
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x26 (by decide)).trans hu6_26
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x14 (by decide)).trans hu6_14
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x15 (by decide)).trans hu6_15
          · simp only [if_pos he, hu7, SymState.toState_getReg, fvSymMidOrdEven.res, RegFile.get, E.eval]
            exact (hregBr .x16 (by decide)).trans hu6_16
        · have hmod1 : chIdx % 2 = 1 := by omega
          have hu6bpc : u6b.pc = 0x1b8c#64 := by
            simp only [hu6b, SymState.toState_pc, fvSymMidOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, hmod1]
            rfl
          have hstO := symRun_sound fvSymMidOrdOdd (fv_code_sub (lo := 194) (len := 3) (by decide)) u6b hu6bpc trivial
          set u7 := fvSymMidOrdOdd.res.st.toState u6b (fvSymMidOrdOdd.res.pc.eval u6b) with hu7
          have hmemO : ∀ a, u7.getMem a = u6b.getMem a := SymState.memEq_of_nil fvMemMidOrdOdd u6b _
          refine ⟨u7, 5, by decide, hstBr.trans hstO,
            by simp only [hu7, SymState.toState_pc, fvSymMidOrdOdd.res, E.eval],
            ?_, ?_, ?_, ?_, ?_, ?_,
            hregBr.trans (SymState.regsPreserved fvPresMidOrdOdd u6b _) (by decide) (by decide),
            fun a => (hmemO a).trans (hmemBr a)⟩
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresMidOrdOdd u6b _ .x14 (by decide)).trans ((hregBr .x14 (by decide)).trans hu6_14)
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresMidOrdOdd u6b _ .x15 (by decide)).trans ((hregBr .x15 (by decide)).trans hu6_15)
          · simp only [if_neg he]; exact (SymState.regsPreserved fvPresMidOrdOdd u6b _ .x16 (by decide)).trans ((hregBr .x16 (by decide)).trans hu6_16)
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymMidOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x24 (by decide)).trans hu6_24
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymMidOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x25 (by decide)).trans hu6_25
          · simp only [if_neg he, hu7, SymState.toState_getReg, fvSymMidOrdOdd.res, RegFile.get, E.eval]
            exact (hregBr .x26 (by decide)).trans hu6_26
      obtain ⟨u7, kOrd, hkOrd, hstOrd, hu7pc, hu7_14, hu7_15, hu7_16, hu7_28, hu7_29, hu7_30, hregOrd, hmemOrd⟩ := hord
      have hstMrg := symRun_sound fvSymMidMerge (fv_code_sub (lo := 197) (len := 11) (by decide)) u7 hu7pc trivial
      set u8 := fvSymMidMerge.res.st.toState u7 (fvSymMidMerge.res.pc.eval u7) with hu8_def
      have hu8pc : u8.pc = 0x1bc4#64 := by simp only [hu8_def, SymState.toState_pc, fvSymMidMerge.res, E.eval]
      have hmemMrg : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil fvMemMidMerge u7 _
      have hreg_6_8 : RegsPreserved [.x5, .x8, .x10, .x11, .x14, .x15, .x16, .x28, .x29, .x30] u6 u8 :=
        hregOrd.trans (SymState.regsPreserved fvPresMidMerge u7 _) (by decide) (by decide)
      have hreg_u7_8 : RegsPreserved [.x5, .x8, .x10, .x11] u7 u8 := SymState.regsPreserved fvPresMidMerge u7 _
      have hu8_4  : u8.getReg .x4  = BitVec.ofNat 64 pos := (hreg_6_8 .x4 (by decide)).trans hu6_4
      have hu8_9  : u8.getReg .x9  = BitVec.ofNat 64 who := (hreg_6_8 .x9 (by decide)).trans hu6_9
      have hu8_18 : u8.getReg .x18 = (packCw3 cw).zeroExtend 64 := (hreg_6_8 .x18 (by decide)).trans hu6_18
      have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 j := (hreg_6_8 .x19 (by decide)).trans hu6_19
      have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 s_row := (hreg_6_8 .x20 (by decide)).trans hu6_20
      have hu8_21 : u8.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) := (hreg_6_8 .x21 (by decide)).trans hu6_21
      have hu8_23 : u8.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) :=
        (hreg_6_8 .x23 (by decide)).trans hu6_23
      have hu8_8 : u8.getReg .x8 = BitVec.ofNat 64 (chIdx / 2) := by
        simp only [hu8_def, SymState.toState_getReg, fvSymMidMerge.res, RegFile.get, E.eval, BinOp.eval,
          (hregOrd .x8 (by decide)).trans hu6_8]
        simpa using bv_shr_ofNat (by omega) (k := 1)
      have hu8_10 : u8.getReg .x10 = BitVec.ofNat 64 (w0FtsNode s_row j who (chIdx / 2)) := by
        simp only [hu8_def, SymState.toState_getReg, fvSymMidMerge.res, RegFile.get, E.eval, BinOp.eval,
          (hregOrd .x8 (by decide)).trans hu6_8, (hregOrd .x9 (by decide)).trans hu6_9,
          (hregOrd .x19 (by decide)).trans hu6_19, (hregOrd .x20 (by decide)).trans hu6_20]
        have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
        rw [hsh1, bv_shr_ofNat (by omega) (k := 1)]
        exact w0FtsNode_bv s_row j who (chIdx / 2) (by omega) (by omega) hwho (by omega)
      have hu8_11 : u8.getReg .x11 = BitVec.ofNat 64 pos := by
        simp only [hu8_def, SymState.toState_getReg, fvSymMidMerge.res, RegFile.get, E.eval,
          (hregOrd .x4 (by decide)).trans hu6_4]
      let lt := if chIdx % 2 = 0 then curj else sibj
      let rt := if chIdx % 2 = 0 then sibj else curj
      have hhp := call_hashPair (idx := 208) rfl rfl rfl u8 hu8pc pos s_row j who (chIdx / 2) lt rt
        (by unfold w0FtsNode TAG_FTS_NODE; omega) hu8_10 hu8_11
        ((hreg_u7_8 .x14 (by decide)).trans hu7_14) ((hreg_u7_8 .x15 (by decide)).trans hu7_15)
        ((hreg_u7_8 .x16 (by decide)).trans hu7_16) ((hreg_u7_8 .x28 (by decide)).trans hu7_28)
        ((hreg_u7_8 .x29 (by decide)).trans hu7_29) ((hreg_u7_8 .x30 (by decide)).trans hu7_30)
      have hst_6_8 : Steps verifyImage u6 (kOrd + 11) (kOrd + 11) u8 := hstOrd.trans hstMrg
      refine ((SimRun.steps_then hst_6_8 hhp).bind
        (ideal₂ := fun ans => pure (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans))
        (m₂ := 23)
        (P₂ := fun _ _ _ t nxt c =>
          t.pc = (if j = 0 then (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) else 0x1ad0#64) ∧
          t.getReg .x4 = BitVec.ofNat 64 pos ∧ t.getReg .x8 = BitVec.ofNat 64 (chIdx / 2) ∧
          t.getReg .x9 = BitVec.ofNat 64 who ∧ t.getReg .x18 = (packCw3 cw).zeroExtend 64 ∧
          (0 < j → t.getReg .x19 = BitVec.ofNat 64 (j - 1)) ∧
          (0 < j → t.getReg .x20 = BitVec.ofNat 64 s_row) ∧
          (j = 0 → 0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
          t.getReg .x21 = BitVec.ofNat 64 (slotBase + 1) ∧
          t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) ∧
          t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
          RegsPreserved (.x8 :: .x19 :: .x20 :: fvCallClob) u6 t ∧ MemEqOutside ftsWorkRanges u6 t ∧
          c.steps ≤ 23 ∧ c.cycles ≤ 26 ∧ c.blocks = 0 ∧ c.calls = 0) ?_).conseq ?_ ?_
      · rintro u9 ans _ ⟨c', ⟨hu9pc, hm0, hm8, hm16, _, hregs9, hmem9, rfl⟩, -, rfl⟩ _
        have hstPost := symRun_sound fvSymMidPostHp (fv_code_sub (lo := 209) (len := 2) (by decide)) u9
          (by simpa using hu9pc) trivial
        set u10 := fvSymMidPostHp.res.st.toState u9 (fvSymMidPostHp.res.pc.eval u9) with hu10
        have hmemPost : ∀ a, u10.getMem a = u9.getMem a := SymState.memEq_of_nil fvMemMidPostHp u9 _
        have hreg_8_10 : RegsPreserved fvCallNoNodeClob u8 u10 :=
          hregs9.trans (SymState.regsPreserved fvPresMidPostHp u9 _) (by decide) (by decide)
        have hmem_8_10 : MemEqOutside ftsWorkRanges u8 u10 :=
          hmem9.trans (fun a _ => hmemPost a)
        have hu10_11 : u10.getReg .x11 = 134#64 := by
          simp only [hu10, SymState.toState_getReg, fvSymMidPostHp.res, RegFile.get, E.eval]
        have hu10_19 : u10.getReg .x19 = BitVec.ofNat 64 j := (hreg_8_10 .x19 (by decide)).trans hu8_19
        by_cases hj0 : j = 0
        · subst hj0
          have hu10pc : u10.pc = 0x1be0#64 := by
            simp only [hu10, SymState.toState_pc, fvSymMidPostHp.res, E.eval, CmpOp.eval,
              (hregs9 .x19 (by decide)).trans hu8_19]
            rfl
          have hstRBr := symRun_sound fvSymMidRootBr (fv_code_sub (lo := 215) (len := 2) (by decide)) u10 hu10pc trivial
          set u11 := fvSymMidRootBr.res.st.toState u10 (fvSymMidRootBr.res.pc.eval u10) with hu11
          have hmemRBr : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil fvMemMidRootBr u10 _
          have hregRBr : RegsPreserved [.x10] u10 u11 := SymState.regsPreserved fvPresMidRootBr u10 _
          have hu11_11 : u11.getReg .x11 = 134#64 := (hregRBr .x11 (by decide)).trans hu10_11
          have hu11_20 : u11.getReg .x20 = BitVec.ofNat 64 s_row := (hregRBr .x20 (by decide)).trans ((hreg_8_10 .x20 (by decide)).trans hu8_20)
          by_cases hs0 : s_row = 0
          · subst hs0
            have hu11pc : u11.pc = 0x1be8#64 := by
              simp only [hu11, SymState.toState_pc, fvSymMidRootBr.res, E.eval, CmpOp.eval,
                (hreg_8_10 .x20 (by decide)).trans hu8_20]
              rfl
            have hstS0 := symRun_sound fvSymMidRootS0 (fv_code_sub (lo := 217) (len := 1) (by decide)) u11 hu11pc trivial
            set u12 := fvSymMidRootS0.res.st.toState u11 (fvSymMidRootS0.res.pc.eval u11) with hu12
            have hmemS0 : ∀ a, u12.getMem a = u11.getMem a := SymState.memEq_of_nil fvMemMidRootS0 u11 _
            have hregS0 : RegsPreserved [.x10] u11 u12 := SymState.regsPreserved fvPresMidRootS0 u11 _
            have hu12pc : u12.pc = 0x1bec#64 := by simp only [hu12, SymState.toState_pc, fvSymMidRootS0.res, E.eval]
            obtain ⟨u13, hst218, hu13pc, hu13_14, hu13_15, hu13_16, hregs218, hmem218⟩ :=
              call_houtRed_merkle (idx := 218) rfl rfl rfl u12 hu12pc ans
                ((hmemS0 _).trans ((hmemRBr _).trans ((hmemPost _).trans hm0)))
                ((hmemS0 _).trans ((hmemRBr _).trans ((hmemPost _).trans hm8)))
                ((hmemS0 _).trans ((hmemRBr _).trans ((hmemPost _).trans hm16)))
                (by simp only [hu12, SymState.toState_getReg, fvSymMidRootS0.res, RegFile.get, E.eval])
                ((hregS0 .x11 (by decide)).trans hu11_11)
            have hstNext := symRun_sound fvSymRowNext (fv_code_sub (lo := 219) (len := 2) (by decide)) u13
              (by simpa using hu13pc) trivial
            set u14 := fvSymRowNext.res.st.toState u13 (fvSymRowNext.res.pc.eval u13) with hu14_def
            have hmemNext : ∀ a, u14.getMem a = u13.getMem a := SymState.memEq_of_nil fvMemRowNext u13 _
            have hregNext : RegsPreserved [.x20] u13 u14 := SymState.regsPreserved fvPresRowNext u13 _
            have hreg_8_14 : RegsPreserved (.x20 :: fvCallClob) u8 u14 := by
              have hr1 : RegsPreserved fvCallNoNodeClob u8 u11 := hreg_8_10.trans hregRBr (by decide) (by decide)
              have hr2 : RegsPreserved fvCallNoNodeClob u8 u12 := hr1.trans hregS0 (by decide) (by decide)
              have hr3 : RegsPreserved fvCallClob u8 u13 := hr2.trans hregs218 (by decide) (by decide)
              exact hr3.trans hregNext (by decide) (by decide)
            have hu14pc : u14.pc = 0x1bf8#64 := by
              have hu13_20 : u13.getReg .x20 = 0#64 := (hregs218 .x20 (by decide)).trans ((hregS0 .x20 (by decide)).trans hu11_20)
              simp only [hu14_def, SymState.toState_pc, fvSymRowNext.res, E.eval, CmpOp.eval, BinOp.eval, hu13_20]
              rfl
            have htail : Steps verifyImage u9 23 26 u14 :=
              Steps.of_eq ((((hstPost.trans hstRBr).trans hstS0).trans hst218).trans hstNext) (by decide) (by decide)
            have hm_8_14 : MemEqOutside ftsWorkRanges u8 u14 :=
              hmem_8_10.trans (fun a _ => (hmemNext a).trans ((hmem218 a).trans ((hmemS0 a).trans (hmemRBr a))))
            have hreg_u13_14 := hregNext
            have hu14_14 : u14.getReg .x14 = nodeLo0 (merkleNodeOf ans) := (hreg_u13_14 .x14 (by decide)).trans hu13_14
            have hu14_15 : u14.getReg .x15 = nodeLo1 (merkleNodeOf ans) := (hreg_u13_14 .x15 (by decide)).trans hu13_15
            have hu14_16 : u14.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) := (hreg_u13_14 .x16 (by decide)).trans hu13_16
            refine (SimRun.of_steps_val (merkleNodeOf ans) htail).conseq (by decide) ?_
            rintro u14' _ _ ⟨rfl, rfl, rfl⟩ _
            exact ⟨hu14pc,
              (hreg_8_14 .x4 (by decide)).trans hu8_4,
              (hreg_8_14 .x8 (by decide)).trans hu8_8,
              (hreg_8_14 .x9 (by decide)).trans hu8_9,
              (hreg_8_14 .x18 (by decide)).trans hu8_18,
              fun hlt => absurd hlt (by decide),
              fun hlt => absurd hlt (by decide),
              fun _ hgt => absurd hgt (by decide),
              (hreg_8_14 .x21 (by decide)).trans hu8_21,
              (hreg_8_14 .x23 (by decide)).trans hu8_23,
              hu14_14, hu14_15, hu14_16,
              hreg_6_8.trans hreg_8_14 (by decide) (by decide),
              fun a ha => (hm_8_14 a ha).trans ((hmemMrg a).trans (hmemOrd a)),
              by decide, by decide, rfl, rfl⟩
          · have hspos : 1 ≤ s_row := by omega
            have hu11pc : u11.pc = 0x1bec#64 := by
              have hne : (BitVec.ofNat 64 s_row != 0#64) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro heq
                have := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                omega
              simp only [hu11, SymState.toState_pc, fvSymMidRootBr.res, E.eval, CmpOp.eval,
                (hreg_8_10 .x20 (by decide)).trans hu8_20, hne]
              rfl
            obtain ⟨u13, hst218, hu13pc, hu13_14, hu13_15, hu13_16, hregs218, hmem218⟩ :=
              call_houtRed_chain (idx := 218) rfl rfl rfl u11 hu11pc ans
                ((hmemRBr _).trans ((hmemPost _).trans hm0))
                ((hmemRBr _).trans ((hmemPost _).trans hm8))
                ((hmemRBr _).trans ((hmemPost _).trans hm16))
                (by simp only [hu11, SymState.toState_getReg, fvSymMidRootBr.res, RegFile.get, E.eval])
                hu11_11
            have hstNext := symRun_sound fvSymRowNext (fv_code_sub (lo := 219) (len := 2) (by decide)) u13
              (by simpa using hu13pc) trivial
            set u14 := fvSymRowNext.res.st.toState u13 (fvSymRowNext.res.pc.eval u13) with hu14_def
            have hmemNext : ∀ a, u14.getMem a = u13.getMem a := SymState.memEq_of_nil fvMemRowNext u13 _
            have hregNext : RegsPreserved [.x20] u13 u14 := SymState.regsPreserved fvPresRowNext u13 _
            have hreg_8_14 : RegsPreserved (.x20 :: fvCallClob) u8 u14 := by
              have hr1 : RegsPreserved fvCallNoNodeClob u8 u11 := hreg_8_10.trans hregRBr (by decide) (by decide)
              have hr2 : RegsPreserved fvCallClob u8 u13 := hr1.trans hregs218 (by decide) (by decide)
              exact hr2.trans hregNext (by decide) (by decide)
            have hu13_20 : u13.getReg .x20 = BitVec.ofNat 64 s_row := (hregs218 .x20 (by decide)).trans hu11_20
            have hu14pc : u14.pc = 0x1a9c#64 := by
              simp only [hu14_def, SymState.toState_pc, fvSymRowNext.res, E.eval, CmpOp.eval, BinOp.eval, hu13_20,
                bge_zero_sub_one_true hspos hs_row]
              rfl
            have hu14_20 : u14.getReg .x20 = BitVec.ofNat 64 (s_row - 1) := by
              simp only [hu14_def, SymState.toState_getReg, fvSymRowNext.res, RegFile.get, E.eval, BinOp.eval, hu13_20]
              exact bv_ofNat_add_neg1 s_row hspos (by omega)
            have htail : Steps verifyImage u9 22 25 u14 :=
              Steps.of_eq (((hstPost.trans hstRBr).trans hst218).trans hstNext) (by decide) (by decide)
            have hm_8_14 : MemEqOutside ftsWorkRanges u8 u14 :=
              hmem_8_10.trans (fun a _ => (hmemNext a).trans ((hmem218 a).trans (hmemRBr a)))
            have hval_eq : (if 0 = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans) = chainNodeOf ans := by simp [hs0]
            rw [hval_eq]
            refine (SimRun.of_steps_val (chainNodeOf ans) htail).conseq (m' := 23) (by decide) ?_
            rintro u14' _ _ ⟨rfl, rfl, rfl⟩ _
            exact
              ⟨by simpa [hs0] using hu14pc,
               (hreg_8_14 .x4 (by decide)).trans hu8_4,
               (hreg_8_14 .x8 (by decide)).trans hu8_8,
               (hreg_8_14 .x9 (by decide)).trans hu8_9,
               (hreg_8_14 .x18 (by decide)).trans hu8_18,
               fun hlt => absurd hlt (by decide),
               fun hlt => absurd hlt (by decide),
               fun _ _ => hu14_20,
               (hreg_8_14 .x21 (by decide)).trans hu8_21,
               (hreg_8_14 .x23 (by decide)).trans hu8_23,
               (hregNext .x14 (by decide)).trans hu13_14,
               (hregNext .x15 (by decide)).trans hu13_15,
               (hregNext .x16 (by decide)).trans hu13_16,
               hreg_6_8.trans hreg_8_14 (by decide) (by decide),
               fun a ha => (hm_8_14 a ha).trans ((hmemMrg a).trans (hmemOrd a)),
               by decide, by decide, rfl, rfl⟩
        · have hj_pos : 1 ≤ j := by omega
          have hu10pc : u10.pc = 0x1bd0#64 := by
            have hne : (BitVec.ofNat 64 j == 0#64) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro heq
              have := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
              omega
            simp only [hu10, SymState.toState_pc, fvSymMidPostHp.res, E.eval, CmpOp.eval,
              (hregs9 .x19 (by decide)).trans hu8_19, hne]
            rfl
          have hstJP := symRun_sound fvSymMidJPost (fv_code_sub (lo := 211) (len := 1) (by decide)) u10 hu10pc trivial
          set u11 := fvSymMidJPost.res.st.toState u10 (fvSymMidJPost.res.pc.eval u10) with hu11
          have hmemJP : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil fvMemMidJPost u10 _
          have hregJP : RegsPreserved [.x10] u10 u11 := SymState.regsPreserved fvPresMidJPost u10 _
          have hu11pc : u11.pc = 0x1bd4#64 := by simp only [hu11, SymState.toState_pc, fvSymMidJPost.res, E.eval]
          obtain ⟨u12, hst212, hu12pc, hu12_14, hu12_15, hu12_16, hregs212, hmem212⟩ :=
            call_houtRed_chain (idx := 212) rfl rfl rfl u11 hu11pc ans
              ((hmemJP _).trans ((hmemPost _).trans hm0))
              ((hmemJP _).trans ((hmemPost _).trans hm8))
              ((hmemJP _).trans ((hmemPost _).trans hm16))
              (by simp only [hu11, SymState.toState_getReg, fvSymMidJPost.res, RegFile.get, E.eval])
              ((hregJP .x11 (by decide)).trans hu10_11)
          have hstDec := symRun_sound fvSymMidJDec (fv_code_sub (lo := 213) (len := 2) (by decide)) u12
            (by simpa using hu12pc) trivial
          set u13 := fvSymMidJDec.res.st.toState u12 (fvSymMidJDec.res.pc.eval u12) with hu13
          have hmemDec : ∀ a, u13.getMem a = u12.getMem a := SymState.memEq_of_nil fvMemMidJDec u12 _
          have hregDec : RegsPreserved [.x19] u12 u13 := SymState.regsPreserved fvPresMidJDec u12 _
          have hreg_8_13 : RegsPreserved (.x19 :: fvCallClob) u8 u13 := by
            have hr1 : RegsPreserved fvCallNoNodeClob u8 u11 := hreg_8_10.trans hregJP (by decide) (by decide)
            have hr2 : RegsPreserved fvCallClob u8 u12 := hr1.trans hregs212 (by decide) (by decide)
            exact hr2.trans hregDec (by decide) (by decide)
          have hm_8_13 : MemEqOutside ftsWorkRanges u8 u13 :=
            hmem_8_10.trans (fun a _ => (hmemDec a).trans ((hmem212 a).trans (hmemJP a)))
          have hu13_19 : u13.getReg .x19 = BitVec.ofNat 64 (j - 1) := by
            have hu12_19 : u12.getReg .x19 = BitVec.ofNat 64 j :=
              (hregs212 .x19 (by decide)).trans ((hregJP .x19 (by decide)).trans hu10_19)
            simp only [hu13, SymState.toState_getReg, fvSymMidJDec.res, RegFile.get, E.eval, BinOp.eval, hu12_19]
            exact bv_ofNat_add_neg1 j hj_pos (by omega)
          have htail : Steps verifyImage u9 21 24 u13 :=
            Steps.of_eq (((hstPost.trans hstJP).trans hst212).trans hstDec) (by decide) (by decide)
          have hval_eq : (if j = 0 ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans) = chainNodeOf ans := by simp [hj0]
          rw [hval_eq]
          refine (SimRun.of_steps_val (chainNodeOf ans) htail).conseq (m' := 23) (by decide) ?_
          rintro u13' _ _ ⟨rfl, rfl, rfl⟩ _
          exact
            ⟨by simp only [hu13, SymState.toState_pc, fvSymMidJDec.res, E.eval, if_neg hj0],
             (hreg_8_13 .x4 (by decide)).trans hu8_4,
             (hreg_8_13 .x8 (by decide)).trans hu8_8,
             (hreg_8_13 .x9 (by decide)).trans hu8_9,
             (hreg_8_13 .x18 (by decide)).trans hu8_18,
             fun _ => hu13_19,
             fun _ => (hreg_8_13 .x20 (by decide)).trans hu8_20,
             fun h0 => absurd h0 hj0,
             (hreg_8_13 .x21 (by decide)).trans hu8_21,
             (hreg_8_13 .x23 (by decide)).trans hu8_23,
             (hregDec .x14 (by decide)).trans hu12_14,
             (hregDec .x15 (by decide)).trans hu12_15,
             (hregDec .x16 (by decide)).trans hu12_16,
             hreg_6_8.trans hreg_8_13 (by decide) (by decide),
             fun a ha => (hm_8_13 a ha).trans ((hmemMrg a).trans (hmemOrd a)),
             by decide, by decide, rfl, rfl⟩
      · omega
      · rintro t nxt _ ⟨u9, ans, cₐ, c_b, ⟨cₐ', ⟨_, _, _, _, _, _, _, rfl⟩, -, rfl⟩, -,
          ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16, hreg6t, hmem6t, hstb, hcycb, hblkb, hcalb⟩, -, rfl⟩ _
        refine ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16, hreg6t, hmem6t, ?_, ?_, ?_, ?_⟩
        · simp only [ExecCost.add] at *; omega
        · simp only [ExecCost.add] at *; omega
        · simp only [ExecCost.add, hblkb]
        · simp only [ExecCost.add, hcalb]
    · omega
    · rintro t nxt _ ⟨u6, sibj, cₐ, c_b, ⟨cₐ', ⟨hu6pc, _, _, _, hreg56, hmem56, hsta, hcyca, hblka, hcala⟩, -, rfl⟩, -,
        ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16, hreg6t, hmem6t, hstb, hcycb, hblkb, hcalb⟩, -, rfl⟩ _
      have hreg_5_t : RegsPreserved (.x8 :: .x19 :: .x20 :: fvCallClob) u5 t :=
        hreg56.trans hreg6t (by decide) (by decide)
      have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      refine ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16,
        hreg_1_5.trans hreg_5_t (by decide) (by decide),
        hmem_1_5.trans (hmem56.trans hmem6t), ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add, hqcyc] at *; omega
      · simp only [ExecCost.add, hblka, hblkb]; omega
      · simp only [ExecCost.add, hcala, hcalb]; omega
  · simp only [fvSymMidJ0.res]; omega
  · rintro t nxt _ ⟨u2, curj, c₁, c₂, ⟨c₁', ⟨_, _, _, _, hreg12, hmem12, hst1', hcyc1', hblk1, hcal1⟩, -, rfl⟩, -,
      ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16, hreg2t, hmem2t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hm_u_t : MemEqOutside ftsWorkRanges u t := hmem_u_1.trans hmem2t
    have hr_u_t : RegsPreserved fvLoopClob u t := hreg_u_1.trans hreg2t (by decide) (by decide)
    refine ⟨hpc, h4, h8, h9, h18, h19, h20p, h20, h21, h23, h14, h15, h16,
      roData_of_work hro hm_u_t, ranks_of_work hrk hm_u_t, narr_of_work hna hm_u_t,
      savedFrame_of_work hsp.1 hsf (hr_u_t .x2 (by decide)) hm_u_t,
      hr_u_t, hm_u_t, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add, fvSymMidJ0.res] at *; omega
    · have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
      simp only [ExecCost.add, fvSymMidJ0.res, hqcyc] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]; omega
    · simp only [ExecCost.add, hcal1, hcal2]; omega

private theorem fvMidRow_step (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53)
    (s_row : Nat) (hs_row : s_row < 16) (cur : Node)
    (u : MachineState) (hpc : u.pc = 0x1a9c#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu20 : u.getReg .x20 = BitVec.ofNat 64 s_row)
    (hu21 : u.getReg .x21 = BitVec.ofNat 64 (7 + 3 * (15 - s_row)))
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (15 - s_row))))
    (hu14 : u.getReg .x14 = nodeLo0 cur)
    (hu15 : u.getReg .x15 = nodeLo1 cur)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hro : RoDataAt u) (hrk : FtsRanksAt u midRanks termRank) (hna : FtsNarrAt u p)
    (hsf : FtsSavedFrame s0 u sp) :
    let step := 15 - s_row
    let pair := ftsMidStep path53 s_row
    let cw := decodeMidCw (midRanks ⟨s_row, hs_row⟩)
    let cbase := 2 + 3 * step
    let slot (off : Nat) : Node := if h : cbase + off < CHAIN_SLOTS then p.chains ⟨cbase + off, h⟩ else 0
    let idealRow : OracleComp HashSpec Node := do
      let cur2 ← ftsGuardChainM pos s_row 2 pair.2 pair.1 false 0 PHYS_MID_2 cur
      let sib2 ← ftsGuardChainM pos s_row 2 pair.2 (pair.1 ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
      let (l2, r2) := if pair.1 % 2 = 0 then (cur2, sib2) else (sib2, cur2)
      let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 2 pair.2 (pair.1 / 2) l2 r2)))
      let i1 := pair.1 / 2
      let cur1 ← ftsGuardChainM pos s_row 1 pair.2 i1 false 0 PHYS_MID_1 cur
      let sib1 ← ftsGuardChainM pos s_row 1 pair.2 (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
      let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 1 pair.2 (i1 / 2) l1 r1)))
      let i0 := i1 / 2
      let cur0 ← ftsGuardChainM pos s_row 0 pair.2 i0 false 0 PHYS_MID_0 cur
      let sib0 ← ftsGuardChainM pos s_row 0 pair.2 (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 pair.2 0 l0 r0)
      pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0)
    SimRun verifyImage u idealRow 1227
      (fun t nxt c =>
        t.pc = (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        (0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (7 + 3 * (step + 1)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (step + 1))) ∧
        t.getReg .x14 = nodeLo0 nxt ∧
        t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 1227 ∧
        c.cycles ≤ 5451 ∧
        c.blocks = 32 ∧
        c.calls = 32) := by
  intro step pair cw cbase slot idealRow
  have hmstep : pair = (ftsMidStep path53 s_row) := rfl
  let leaf := pair.1
  let who := pair.2
  have hleaf_eq : leaf = (path53 / 2 ^ (2 + 3 * step)) % 8 := rfl
  have hwho_eq : who = ((path53 / 2 ^ (2 + 3 * step)) / 8) % W_FULL := rfl
  have hleaf8 : leaf < 8 := Nat.mod_lt _ (by decide)
  have hwho512 : who < 512 := Nat.mod_lt _ (by decide)
  have hcw := decodeMidCw_bounds (midRanks ⟨s_row, hs_row⟩)
  have hcw0 : cw 0 ≤ 7 := hcw.1
  have hcw1 : cw 1 ≤ 7 := hcw.2.1
  have hcw2 : cw 2 ≤ 6 := hcw.2.2.1
  have hsum : cw 0 + cw 1 + cw 2 = 8 := hcw.2.2.2
  have hcurP_lt : path53 / 2 ^ (2 + 3 * step) < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hpath (by decide))
  -- RowHead0 [134..140)
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = fvSymRowHead0.res.st.toState u (fvSymRowHead0.res.pc.eval u) := ⟨_, rfl⟩
  have hst0 : Steps verifyImage u fvSymRowHead0.res.steps fvSymRowHead0.res.cycles u1 :=
    hu1 ▸ symRun_sound fvSymRowHead0 (fv_code_sub (lo := 134) (len := 6) (by decide)) u hpc trivial
  have hu1pc : u1.pc = 0x1ab4#64 := by simp only [hu1, SymState.toState_pc, fvSymRowHead0.res, E.eval]
  have hmem0 : ∀ a, u1.getMem a = u.getMem a := hu1 ▸ SymState.memEq_of_nil fvMemRowHead0 u (fvSymRowHead0.res.pc.eval u)
  have hreg0 : RegsPreserved [.x5, .x8, .x9, .x23] u u1 := hu1 ▸ SymState.regsPreserved fvPresRowHead0 u (fvSymRowHead0.res.pc.eval u)
  have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 leaf := by
    simp only [hu1, SymState.toState_getReg, fvSymRowHead0.res, RegFile.get, E.eval, BinOp.eval, hu23]
    exact bv_and_mask_ofNat hcurP_lt (k := 3) rfl (by decide)
  have hdiv_step : (path53 / 2 ^ (2 + 3 * step)) / 8 = path53 / 2 ^ (2 + 3 * (16 - s_row)) := by
    have hexp : 2 + 3 * (16 - s_row) = (2 + 3 * step) + 3 := by omega
    have hpow : 2 ^ (2 + 3 * (16 - s_row)) = 2 ^ (2 + 3 * step) * 8 := by rw [hexp, pow_add]; rfl
    rw [Nat.div_div_eq_div_mul, hpow]
  have hu1_23 : u1.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (16 - s_row))) := by
    simp only [hu1, SymState.toState_getReg, fvSymRowHead0.res, RegFile.get, E.eval, BinOp.eval, hu23]
    have hsh3 : ((3#64 : Word).toNat % 64) = 3 := rfl
    rw [bv_shr_ofNat hcurP_lt, hsh3, show (2 : Nat) ^ 3 = 8 from rfl, ← hdiv_step]
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 who := by
    simp only [hu1, SymState.toState_getReg, fvSymRowHead0.res, RegFile.get, E.eval, BinOp.eval, hu23]
    have hsh3 : ((3#64 : Word).toNat % 64) = 3 := rfl
    have hwf : W_FULL = 512 := rfl
    rw [bv_shr_ofNat hcurP_lt, hsh3, show (2 : Nat) ^ 3 = 8 from rfl]
    exact (bv_and_mask_ofNat (lt_of_le_of_lt (Nat.div_le_self _ _) hcurP_lt) (k := 9) rfl (by decide)).trans
      (by change BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * step) / 8 % 512) = BitVec.ofNat 64 who; rw [← hwf, ← hwho_eq])
  have hu1_5 : u1.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 s_row := by
    simp only [hu1, SymState.toState_getReg, fvSymRowHead0.res, RegFile.get, E.eval, BinOp.eval, hu20, ADDR_RANKS]
    exact BitVec.add_comm _ _
  -- Step 140: lbu t0, 0(t0)
  have hf140 : fetch verifyImage u1 = some (.base (.LBU .x5 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_fts 140 0x0002c283#32 rfl u1 (by simpa [VR_PC_fts_ver_all] using hu1pc)]
    rfl
  have hv140 : accessValid (u1.getReg .x5 + signExtend12 0#12) 1 = true := by
    have hse : signExtend12 0#12 = 0#64 := rfl
    rw [hu1_5, hse, BitVec.add_zero]
    apply accessValid_of_nat _ 1
    · have h1 : (ADDR_RANKS : Word).toNat = 0x1280 := rfl
      rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      unfold MEMORY_BYTES; omega
    · omega
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = (u1.setReg .x5 ((u1.getByte (u1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) := ⟨_, rfl⟩
  have hst140 : Steps verifyImage u1 1 1 u2 := hu2 ▸ Steps.of_lbu hf140 hv140
  have hu2pc : u2.pc = 0x1ab8#64 := by rw [hu2]; change u1.pc + 4#64 = 0x1ab8#64; rw [hu1pc]; rfl
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 (midRanks ⟨s_row, hs_row⟩).val := by
    have hse : signExtend12 0#12 = 0#64 := rfl
    have hgb : u1.getByte (u1.getReg .x5 + signExtend12 0#12) = BitVec.ofNat 8 (midRanks ⟨s_row, hs_row⟩).val := by
      rw [hu1_5, hse, BitVec.add_zero, MemEqOutside.getByte (ranges := []) (fun a _ => hmem0 a)
        (by simp) _ (by simp)]
      exact (hrk.1 ⟨s_row, hs_row⟩)
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x5) (by decide), hgb]
    apply BitVec.eq_of_toNat_eq
    have hr := (midRanks ⟨s_row, hs_row⟩).isLt; unfold N_MID at hr
    have h8 : (2 : Nat) ^ 8 = 256 := rfl
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    change ((BitVec.ofNat 8 (midRanks ⟨s_row, hs_row⟩).val).setWidth 64).toNat =
      (BitVec.ofNat 64 (midRanks ⟨s_row, hs_row⟩).val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h8, h64,
      Nat.mod_eq_of_lt (by omega : (midRanks ⟨s_row, hs_row⟩).val < 256),
      Nat.mod_eq_of_lt (by omega : (midRanks ⟨s_row, hs_row⟩).val < 18446744073709551616)]
  -- RowHead1 [141..145)
  obtain ⟨u3, hu3⟩ : ∃ u3, u3 = fvSymRowHead1.res.st.toState u2 (fvSymRowHead1.res.pc.eval u2) := ⟨_, rfl⟩
  have hst1 : Steps verifyImage u2 fvSymRowHead1.res.steps fvSymRowHead1.res.cycles u3 :=
    hu3 ▸ symRun_sound fvSymRowHead1 (fv_code_sub (lo := 141) (len := 4) (by decide)) u2 hu2pc trivial
  have hu3pc : u3.pc = 0x1ac8#64 := by simp only [hu3, SymState.toState_pc, fvSymRowHead1.res, E.eval]
  have hmem1 : ∀ a, u3.getMem a = u2.getMem a := hu3 ▸ SymState.memEq_of_nil fvMemRowHead1 u2 (fvSymRowHead1.res.pc.eval u2)
  have hu3_5 : u3.getReg .x5 = RODATA_BASE + BitVec.ofNat 64 (4 * (midRanks ⟨s_row, hs_row⟩).val) := by
    simp only [hu3, SymState.toState_getReg, fvSymRowHead1.res, RegFile.get, E.eval, BinOp.eval, hu2_5]
    have hr := (midRanks ⟨s_row, hs_row⟩).isLt; unfold N_MID at hr
    rw [show ((2#64 : Word).toNat % 64) = 2 from rfl, bv_ofNat_shl2 (midRanks ⟨s_row, hs_row⟩).val (by omega)]
    exact BitVec.add_comm _ _
  -- Step 145: lwu s2, 0(t0)
  have hf145 : fetch verifyImage u3 = some (.base (.LWU .x18 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_fts 145 0x0002e903#32 rfl u3 (by simpa [VR_PC_fts_ver_all] using hu3pc)]
    rfl
  have hv145 : accessValid (u3.getReg .x5 + signExtend12 0#12) 4 = true := by
    have hse : signExtend12 0#12 = 0#64 := rfl
    rw [hu3_5, hse, BitVec.add_zero]
    have hr := (midRanks ⟨s_row, hs_row⟩).isLt; unfold N_MID at hr
    have hto := roData_addr_toNat (4 * (midRanks ⟨s_row, hs_row⟩).val) (by unfold RODATA_LEN; omega)
    exact accessValid_of_nat _ 4 (by rw [hto]; unfold RODATA_LO MEMORY_BYTES; omega) (by rw [hto]; unfold RODATA_LO; omega)
  obtain ⟨u4, hu4_def⟩ : ∃ u4, u4 = (u3.setReg .x18 ((u3.getWord32 (u3.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u3.pc + 4#64) := ⟨_, rfl⟩
  have hst145 : Steps verifyImage u3 1 1 u4 := hu4_def ▸ Steps.of_lwu hf145 hv145
  have hu4pc : u4.pc = 0x1acc#64 := by rw [hu4_def]; change u3.pc + 4#64 = 0x1acc#64; rw [hu3pc]; rfl
  -- RowHead2 [146..147)
  obtain ⟨u5, hu5⟩ : ∃ u5, u5 = fvSymRowHead2.res.st.toState u4 (fvSymRowHead2.res.pc.eval u4) := ⟨_, rfl⟩
  have hst2 : Steps verifyImage u4 fvSymRowHead2.res.steps fvSymRowHead2.res.cycles u5 :=
    hu5 ▸ symRun_sound fvSymRowHead2 (fv_code_sub (lo := 146) (len := 1) (by decide)) u4 hu4pc trivial
  have hu5pc : u5.pc = 0x1ad0#64 := by simp only [hu5, SymState.toState_pc, fvSymRowHead2.res, E.eval]
  have hmem_u_5 : ∀ a, u5.getMem a = u.getMem a := fun a => by
    rw [hu5, SymState.memEq_of_nil fvMemRowHead2 u4 (fvSymRowHead2.res.pc.eval u4) a, hu4_def,
      MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a, hu2,
      MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0 a]
  have hro5 : RoDataAt u5 := roData_of_work hro (fun a _ => hmem_u_5 a)
  have hrk5 : FtsRanksAt u5 midRanks termRank := ranks_of_work hrk (fun a _ => hmem_u_5 a)
  have hna5 : FtsNarrAt u5 p := narr_of_work hna (fun a _ => hmem_u_5 a)
  have hro3 : RoDataAt u3 := roData_of_work hro (fun a _ => by
    rw [hmem1 a, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0 a])
  have hreg_1_5 : RegsPreserved [.x5, .x6, .x18, .x19] u1 u5 := by
    have h12 : RegsPreserved [.x5, .x6, .x18, .x19] u1 u2 := hu2 ▸
      (setReg_regsPreserved (clob := [.x5, .x6, .x18, .x19]) (by decide) u1 _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    have h23 : RegsPreserved [.x5, .x6, .x18, .x19] u2 u3 :=
      (hu3 ▸ SymState.regsPreserved fvPresRowHead1 u2 (fvSymRowHead1.res.pc.eval u2)).mono (by decide)
    have h34 : RegsPreserved [.x5, .x6, .x18, .x19] u3 u4 := hu4_def ▸
      (setReg_regsPreserved (clob := [.x5, .x6, .x18, .x19]) (by decide) u3 _).trans
        (setPC_regsPreserved [] _ _) (by decide) (by decide)
    have h45 : RegsPreserved [.x5, .x6, .x18, .x19] u4 u5 :=
      (hu5 ▸ SymState.regsPreserved fvPresRowHead2 u4 (fvSymRowHead2.res.pc.eval u4)).mono (by decide)
    have h13 : RegsPreserved [.x5, .x6, .x18, .x19] u1 u3 := h12.trans h23 (by decide) (by decide)
    have h14 : RegsPreserved [.x5, .x6, .x18, .x19] u1 u4 := h13.trans h34 (by decide) (by decide)
    exact h14.trans h45 (by decide) (by decide)
  have hreg_u_5 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x23] u u5 :=
    hreg0.trans hreg_1_5 (by decide) (by decide)
  have hu5_18 : u5.getReg .x18 = (packCw3 cw).zeroExtend 64 := by
    have h45 : u5.getReg .x18 = u4.getReg .x18 :=
      hu5 ▸ SymState.regsPreserved fvPresRowHead2 u4 (fvSymRowHead2.res.pc.eval u4) .x18 (by decide)
    have hse : signExtend12 0#12 = 0#64 := rfl
    rw [h45, hu4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x18) (by decide), hu3_5, hse, BitVec.add_zero]
    have hr := (midRanks ⟨s_row, hs_row⟩).isLt; unfold N_MID at hr
    rw [roData_getWord32 hro3 (4 * (midRanks ⟨s_row, hs_row⟩).val) (by omega) (by unfold RODATA_LEN; omega), roU32_cbMid]
  have hstHead : Steps verifyImage u 13 13 u5 :=
    Steps.of_eq ((((hst0.trans hst140).trans hst1).trans hst145).trans hst2) (by decide) (by decide)
  have hsf5 : FtsSavedFrame s0 u5 sp := savedFrame_of_work hsp.1 hsf (hreg_u_5 .x2 (by decide)) (fun a _ => hmem_u_5 a)
  have hslot_fn : ∀ off : Nat, off < 3 → ∀ st, FtsNarrAt st p → NarrAt st (7 + 3 * step + off) (slot off) := by
    intro off hoff st hst
    have hbd : cbase + off < CHAIN_SLOTS := by unfold CHAIN_SLOTS cbase step; omega
    have hbd' : cbase + off < 50 := by unfold cbase step; omega
    have hidx : (7 + 3 * step + off) = 5 + (cbase + off) := by unfold cbase; omega
    simp only [slot, hbd, ↓reduceDIte]
    rw [hidx]
    exact hst.2.1 ⟨cbase + off, hbd'⟩
  -- Run j = 2, 1, 0
  have hstep2 := fvMidJ_step pos path53 midRanks termRank p sp s0 hsp hpos hpath s_row 2 who leaf (7 + 3 * step) hs_row (by decide)
    hwho512 hleaf8 (by omega) (slot 0) cur (hslot_fn 0 (by decide)) cw hcw0 hcw1 hcw2 u5 hu5pc
    ((hreg_u_5 .x4 (by decide)).trans hu4) ((hreg_1_5 .x8 (by decide)).trans hu1_8) ((hreg_1_5 .x9 (by decide)).trans hu1_9)
    hu5_18 (by simp only [hu5, SymState.toState_getReg, fvSymRowHead2.res, RegFile.get, E.eval])
    ((hreg_u_5 .x20 (by decide)).trans hu20) ((hreg_u_5 .x21 (by decide)).trans hu21) ((hreg_1_5 .x23 (by decide)).trans hu1_23)
    ((hreg_u_5 .x14 (by decide)).trans hu14) ((hreg_u_5 .x15 (by decide)).trans hu15) ((hreg_u_5 .x16 (by decide)).trans hu16)
    hro5 hrk5 hna5 hsf5
  have hidealRow : idealRow = ((do
      let cur2 ← ftsGuardChainM pos s_row 2 pair.2 pair.1 false 0 PHYS_MID_2 cur
      let sib2 ← ftsGuardChainM pos s_row 2 pair.2 (pair.1 ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
      let (l2, r2) := if pair.1 % 2 = 0 then (cur2, sib2) else (sib2, cur2)
      pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 2 pair.2 (pair.1 / 2) l2 r2)))) >>= fun cur' => do
        let i1 := pair.1 / 2
        let cur1 ← ftsGuardChainM pos s_row 1 pair.2 i1 false 0 PHYS_MID_1 cur'
        let sib1 ← ftsGuardChainM pos s_row 1 pair.2 (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
        let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
        let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 1 pair.2 (i1 / 2) l1 r1)))
        let i0 := i1 / 2
        let cur0 ← ftsGuardChainM pos s_row 0 pair.2 i0 false 0 PHYS_MID_0 cur
        let sib0 ← ftsGuardChainM pos s_row 0 pair.2 (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 pair.2 0 l0 r0)
        pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) := by
    simp only [idealRow, bind_assoc, pure_bind]
  have h2fin : ∀ h : 2 < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
  have hstep2' := hstep2
  simp only [leaf, who, h2fin, false_and, ↓reduceIte] at hstep2'
  rw [hidealRow]
  refine ((SimRun.steps_then hstHead hstep2').bind
    (ideal₂ := fun cur' => do
      let i1 := pair.1 / 2
      let cur1 ← ftsGuardChainM pos s_row 1 pair.2 i1 false 0 PHYS_MID_1 cur'
      let sib1 ← ftsGuardChainM pos s_row 1 pair.2 (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
      let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
      let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 1 pair.2 (i1 / 2) l1 r1)))
      let i0 := i1 / 2
      let cur0 ← ftsGuardChainM pos s_row 0 pair.2 i0 false 0 PHYS_MID_0 cur
      let sib0 ← ftsGuardChainM pos s_row 0 pair.2 (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
      let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
      let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 who 0 l0 r0)
      pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0))
    (m₂ := 660 + 28 * (cw 1 + cw 0))
    (P₂ := fun u6 _ _ t nxt c =>
      t.pc = (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧ (0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
      t.getReg .x21 = BitVec.ofNat 64 (7 + 3 * (step + 1)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (step + 1))) ∧
      t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
      RegsPreserved fvLoopClob u6 t ∧ MemEqOutside ftsWorkRanges u6 t ∧
      c.steps ≤ 660 + 28 * (cw 1 + cw 0) ∧ c.cycles ≤ 2772 + 160 * (cw 1 + cw 0) ∧
      c.blocks = 16 + cw 1 + cw 0 ∧ c.calls = 16 + cw 1 + cw 0) ?_).conseq ?_ ?_
  · rintro u6 cur' _ ⟨c₁', ⟨hu6pc, hu6_4, hu6_8, hu6_9, hu6_18, hu6_19, hu6_20, _, hu6_21, hu6_23, hu6_14, hu6_15, hu6_16,
      hro6, hrk6, hna6, hsf6, _, _, _, _, _, _⟩, -, rfl⟩ _
    have h1fin : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
    have hstep1 := fvMidJ_step pos path53 midRanks termRank p sp s0 hsp hpos hpath s_row 1 who (leaf / 2) ((7 + 3 * step) + 1) hs_row (by decide)
      hwho512 (by omega) (by omega) (slot 1) cur' (fun st hst => by simpa [Nat.add_assoc] using hslot_fn 1 (by decide) st hst)
      cw hcw0 hcw1 hcw2 u6 (by simpa using hu6pc) hu6_4 hu6_8 hu6_9 hu6_18 (hu6_19 (by decide))
      (hu6_20 (by decide)) hu6_21 hu6_23 hu6_14 hu6_15 hu6_16 hro6 hrk6 hna6 hsf6
    simp only [h1fin, show ¬((1 : Nat) = 0) by decide, false_and, ↓reduceIte] at hstep1
    have hstep1_goal : (do
        let i1 := pair.1 / 2
        let cur1 ← ftsGuardChainM pos s_row 1 pair.2 i1 false 0 PHYS_MID_1 cur'
        let sib1 ← ftsGuardChainM pos s_row 1 pair.2 (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
        let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
        let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos s_row 1 pair.2 (i1 / 2) l1 r1)))
        let i0 := i1 / 2
        let cur0 ← ftsGuardChainM pos s_row 0 pair.2 i0 false 0 PHYS_MID_0 cur
        let sib0 ← ftsGuardChainM pos s_row 0 pair.2 (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 who 0 l0 r0)
        pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) =
      ((do
        let curj ← ftsGuardChainM pos s_row 1 who (leaf / 2) false 0 7 cur'
        let sibj ← ftsGuardChainM pos s_row 1 who (leaf / 2 ^^^ 1) false (7 - cw 1) (cw 1) (slot 1)
        let (lt, rt) := if leaf / 2 % 2 = 0 then (curj, sibj) else (sibj, curj)
        let ans ← HashSpec.query (wireFtsNode pos s_row 1 who (leaf / 2 / 2) lt rt)
        pure (chainNodeOf ans)) >>= fun cur'' => do
          let i0 := (leaf / 2) / 2
          let cur0 ← ftsGuardChainM pos s_row 0 who i0 false 0 PHYS_MID_0 cur''
          let sib0 ← ftsGuardChainM pos s_row 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
          let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
          let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 who 0 l0 r0)
          pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) := by
      simp only [leaf, who, PHYS_MID_1, bind_assoc, pure_bind]
    rw [hstep1_goal]
    refine (hstep1.bind
      (ideal₂ := fun cur'' => do
        let i0 := (leaf / 2) / 2
        let cur0 ← ftsGuardChainM pos s_row 0 who i0 false 0 PHYS_MID_0 cur''
        let sib0 ← ftsGuardChainM pos s_row 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 who 0 l0 r0)
        pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0))
      (m₂ := 330 + 28 * cw 0)
      (P₂ := fun u7 _ _ t nxt c =>
        t.pc = (if s_row = 0 then 0x1bf8#64 else 0x1a9c#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧ (0 < s_row → t.getReg .x20 = BitVec.ofNat 64 (s_row - 1)) ∧
        t.getReg .x21 = BitVec.ofNat 64 (7 + 3 * (step + 1)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (step + 1))) ∧
        t.getReg .x14 = nodeLo0 nxt ∧ t.getReg .x15 = nodeLo1 nxt ∧ t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RegsPreserved fvLoopClob u7 t ∧ MemEqOutside ftsWorkRanges u7 t ∧
        c.steps ≤ 330 + 28 * cw 0 ∧ c.cycles ≤ 1386 + 160 * cw 0 ∧
        c.blocks = 8 + cw 0 ∧ c.calls = 8 + cw 0) ?_).conseq ?_ ?_
    · rintro u7 cur'' _ ⟨hu7pc, hu7_4, hu7_8, hu7_9, hu7_18, hu7_19, hu7_20, _, hu7_21, hu7_23, hu7_14, hu7_15, hu7_16,
        hro7, hrk7, hna7, hsf7, _, _, _, _, _, _⟩ _
      have h0fin : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
      have hstep0 := fvMidJ_step pos path53 midRanks termRank p sp s0 hsp hpos hpath s_row 0 who ((leaf / 2) / 2) (((7 + 3 * step) + 1) + 1) hs_row (by decide)
        hwho512 (by omega) (by omega) (slot 2) cur'' (fun st hst => by simpa [Nat.add_assoc] using hslot_fn 2 (by decide) st hst)
        cw hcw0 hcw1 hcw2 u7 (by simpa using hu7pc) hu7_4 hu7_8 hu7_9 hu7_18 (hu7_19 (by decide))
        (hu7_20 (by decide)) hu7_21 hu7_23 hu7_14 hu7_15 hu7_16 hro7 hrk7 hna7 hsf7
      have hstep0' := hstep0
      simp only [h0fin] at hstep0'
      have h_ideal0 : (do
          let curj ← ftsGuardChainM pos s_row 0 who ((leaf / 2) / 2) false 0 7 cur''
          let sibj ← ftsGuardChainM pos s_row 0 who (((leaf / 2) / 2) ^^^ 1) false (7 - cw 0) (cw 0) (slot 2)
          let ans ← HashSpec.query (wireFtsNode pos s_row 0 who (((leaf / 2) / 2) / 2)
            (if ((leaf / 2) / 2) % 2 = 0 then (curj, sibj) else (sibj, curj)).1
            (if ((leaf / 2) / 2) % 2 = 0 then (curj, sibj) else (sibj, curj)).2)
          pure (if True ∧ s_row = 0 then merkleNodeOf ans else chainNodeOf ans)) =
        (do
          let i0 := (leaf / 2) / 2
          let cur0 ← ftsGuardChainM pos s_row 0 who i0 false 0 PHYS_MID_0 cur''
          let sib0 ← ftsGuardChainM pos s_row 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
          let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
          let ans0 ← HashSpec.query (wireFtsNode pos s_row 0 who 0 l0 r0)
          pure (if s_row = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) := by
        simp only [PHYS_MID_0]
        apply congrArg (Bind.bind _); funext curj
        apply congrArg (Bind.bind _); funext sibj
        have hi0 : ((leaf / 2) / 2) / 2 = 0 := by omega
        by_cases hmod : ((leaf / 2) / 2) % 2 = 0
        · rw [if_pos hmod, hi0]; apply congrArg (Bind.bind _); funext ans
          by_cases hs0 : s_row = 0 <;> simp only [hs0, and_true, and_false, ↓reduceIte]
        · rw [if_neg hmod, hi0]; apply congrArg (Bind.bind _); funext ans
          by_cases hs0 : s_row = 0 <;> simp only [hs0, and_true, and_false, ↓reduceIte]
      rw [← h_ideal0]
      refine hstep0'.conseq (m' := 330 + 28 * cw 0) (by omega) ?_
      rintro t nxt _ ⟨hpc, h4, _, _, _, _, _, h20, h21, h23, h14, h15, h16, _, _, _, _, hreg7t, hmem7t, hst0', hcyc0', hblk0', hcal0'⟩ _
      refine ⟨hpc, h4, h20 trivial, ?_, ?_, h14, h15, h16, hreg7t, hmem7t, by omega, by omega, hblk0', hcal0'⟩
      · simpa [show ((7 + 3 * step + 1) + 1) + 1 = 7 + 3 * (step + 1) by omega] using h21
      · simpa [show 16 - s_row = step + 1 by omega] using h23
    · omega
    · rintro t nxt _ ⟨u7, cur'', cₐ, c_b, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg67, hmem67, hsta, hcyca, hblka, hcala⟩, -,
        ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hreg7t, hmem7t, hstb, hcycb, hblkb, hcalb⟩, -, rfl⟩ _
      refine ⟨hpc, h4, h20, h21, h23, h14, h15, h16,
        hreg67.trans hreg7t (by decide) (by decide), hmem67.trans hmem7t, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add, hblka, hblkb]; omega
      · simp only [ExecCost.add, hcala, hcalb]; omega
  · omega
  · rintro t nxt _ ⟨u6, cur', c₁, c₂, ⟨c₁', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hreg56, hmem56, hst1, hcyc1, hblk1, hcal1⟩, -, rfl⟩, -,
      ⟨hpc, h4, h20, h21, h23, h14, h15, h16, hreg6t, hmem6t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hm_ut : MemEqOutside ftsWorkRanges u t :=
      MemEqOutside.trans (fun a _ => hmem_u_5 a) (hmem56.trans hmem6t)
    have hr_ut : RegsPreserved fvLoopClob u t := by
      have hr5t : RegsPreserved fvLoopClob u5 t := hreg56.trans hreg6t (by decide) (by decide)
      exact hreg_u_5.trans hr5t (by decide) (by decide)
    refine ⟨hpc, h4, h20, h21, h23, h14, h15, h16,
      roData_of_work hro hm_ut, ranks_of_work hrk hm_ut, narr_of_work hna hm_ut,
      savedFrame_of_work hsp.1 hsf (hr_ut .x2 (by decide)) hm_ut, hr_ut, hm_ut, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]; omega
    · simp only [ExecCost.add, hcal1, hcal2]; omega

private theorem fvMidRows_spec (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hpath : path53 < 2 ^ 53) :
    ∀ rem (_hrem : rem ≤ R_MID) (cur : Node) (u : MachineState),
      u.pc = (if rem = 0 then 0x1bf8#64 else 0x1a9c#64) →
      u.getReg .x4 = BitVec.ofNat 64 pos →
      (0 < rem → u.getReg .x20 = BitVec.ofNat 64 (rem - 1)) →
      u.getReg .x21 = BitVec.ofNat 64 (7 + 3 * (R_MID - rem)) →
      u.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ (2 + 3 * (R_MID - rem))) →
      u.getReg .x14 = nodeLo0 cur →
      u.getReg .x15 = nodeLo1 cur →
      u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) →
      RoDataAt u → FtsRanksAt u midRanks termRank → FtsNarrAt u p →
      FtsSavedFrame s0 u sp →
      SimRun verifyImage u (ftsVerifyMidLocal pos path53 midRanks p rem cur) (1227 * rem)
        (fun t nxt c =>
          t.pc = 0x1bf8#64 ∧
          t.getReg .x4 = BitVec.ofNat 64 pos ∧
          t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ 50) ∧
          t.getReg .x14 = nodeLo0 nxt ∧
          t.getReg .x15 = nodeLo1 nxt ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
          RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
          FtsSavedFrame s0 t sp ∧
          RegsPreserved fvLoopClob u t ∧
          MemEqOutside ftsWorkRanges u t ∧
          c.steps ≤ 1227 * rem ∧
          c.cycles ≤ 5451 * rem ∧
          c.blocks = 32 * rem ∧
          c.calls = 32 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ cur u hpc hu4 _ _ hu23 hu14 hu15 hu16 hro hrk hna hsf
    simp only [ftsVerifyMidLocal]
    refine (SimRun.of_steps_val cur (Steps.refl u)).conseq (by omega) ?_
    rintro t nxt c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa using hpc, hu4, ?_, hu14, hu15, hu16, hro, hrk, hna, hsf,
      RegsPreserved.refl _ _, MemEqOutside.refl _ _, by decide, by decide, by decide, by decide⟩
    simpa [R_MID] using hu23
  | succ rem ih =>
    intro hrem cur u hpc hu4 hu20 hu21 hu23 hu14 hu15 hu16 hro hrk hna hsf
    have hs_row : rem < R_MID := by omega
    have hstep := fvMidRow_step pos path53 midRanks termRank p sp s0 hsp hpos hpath rem hs_row cur u
      (by simpa using hpc) hu4 (by simpa using hu20 (Nat.zero_lt_succ _))
      (by simpa [show 15 - rem = R_MID - (rem + 1) by unfold R_MID at *; omega] using hu21)
      (by simpa [show 15 - rem = R_MID - (rem + 1) by unfold R_MID at *; omega] using hu23)
      hu14 hu15 hu16 hro hrk hna hsf
    have hcomp : ftsVerifyMidLocal pos path53 midRanks p (rem + 1) cur =
        ((do
          let (leaf, who) := ftsMidStep path53 rem
          let cw := decodeMidCw (midRanks ⟨rem, hs_row⟩)
          let cbase := 2 + 3 * (15 - rem)
          let slot (off : Nat) : Node := if h : cbase + off < CHAIN_SLOTS then p.chains ⟨cbase + off, h⟩ else 0
          let cur2 ← ftsGuardChainM pos rem 2 who leaf false 0 PHYS_MID_2 cur
          let sib2 ← ftsGuardChainM pos rem 2 who (leaf ^^^ 1) false (PHYS_MID_2 - cw 2) (cw 2) (slot 0)
          let (l2, r2) := if leaf % 2 = 0 then (cur2, sib2) else (sib2, cur2)
          let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos rem 2 who (leaf / 2) l2 r2)))
          let i1 := leaf / 2
          let cur1 ← ftsGuardChainM pos rem 1 who i1 false 0 PHYS_MID_1 cur
          let sib1 ← ftsGuardChainM pos rem 1 who (i1 ^^^ 1) false (PHYS_MID_1 - cw 1) (cw 1) (slot 1)
          let (l1, r1) := if i1 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
          let cur ← pure (chainNodeOf (← HashSpec.query (wireFtsNode pos rem 1 who (i1 / 2) l1 r1)))
          let i0 := i1 / 2
          let cur0 ← ftsGuardChainM pos rem 0 who i0 false 0 PHYS_MID_0 cur
          let sib0 ← ftsGuardChainM pos rem 0 who (i0 ^^^ 1) false (PHYS_MID_0 - cw 0) (cw 0) (slot 2)
          let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
          let ans0 ← HashSpec.query (wireFtsNode pos rem 0 who 0 l0 r0)
          pure (if rem = 0 then merkleNodeOf ans0 else chainNodeOf ans0)) >>=
          fun nxt => ftsVerifyMidLocal pos path53 midRanks p rem nxt) := by
      simp [ftsVerifyMidLocal, hs_row, bind_assoc]
    rw [hcomp]
    refine (hstep.bind
      (ideal₂ := fun nxt => ftsVerifyMidLocal pos path53 midRanks p rem nxt)
      (m₂ := 1227 * rem)
      (P₂ := fun u1 nxt _ t final c =>
        t.pc = 0x1bf8#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x23 = BitVec.ofNat 64 (path53 / 2 ^ 50) ∧
        t.getReg .x14 = nodeLo0 final ∧
        t.getReg .x15 = nodeLo1 final ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit final) ∧
        RoDataAt t ∧ FtsRanksAt t midRanks termRank ∧ FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u1 t ∧
        MemEqOutside ftsWorkRanges u1 t ∧
        c.steps ≤ 1227 * rem ∧
        c.cycles ≤ 5451 * rem ∧
        c.blocks = 32 * rem ∧
        c.calls = 32 * rem) ?_).conseq ?_ ?_
    · rintro u1 nxt _ ⟨hpc1, h4_1, h20_1, h21_1, h23_1, h14_1, h15_1, h16_1,
        hro1, hrk1, hna1, hsf1, _, _, _, _, _, _⟩ _
      exact ih (by omega) nxt u1 hpc1 h4_1 h20_1
        (by simpa [show 15 - rem + 1 = R_MID - rem by unfold R_MID at *; omega] using h21_1)
        (by simpa [show 15 - rem + 1 = R_MID - rem by unfold R_MID at *; omega] using h23_1)
        h14_1 h15_1 h16_1 hro1 hrk1 hna1 hsf1
    · rw [Nat.mul_succ]; omega
    · rintro t final _ ⟨u1, nxt, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, -,
        ⟨hpc, h4, h23, h14, h15, h16, hro', hrk', hna', hsf', hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
      refine ⟨hpc, h4, h23, h14, h15, h16, hro', hrk', hna', hsf',
        hreg1.trans hreg2 (by decide) (by decide), hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; rw [Nat.mul_succ]; omega
      · simp only [ExecCost.add] at *; rw [Nat.mul_succ]; omega
      · simp only [ExecCost.add, hblk1, hblk2]; rw [Nat.mul_succ]; omega
      · simp only [ExecCost.add, hcal1, hcal2]; rw [Nat.mul_succ]; omega

/-! ### Stage 5d: Upper `u = 3` Merkle Layers (`k = 0, 1, 2`) & Epilogue -/

private theorem w0FtsNode_upper_bv (k pidx : Nat) (hk : k < 4) (hpidx : pidx < 8) :
    ((0x1104#64 : Word) ||| (BitVec.ofNat 64 k <<< 13)) ||| (BitVec.ofNat 64 pidx <<< 36) =
      BitVec.ofNat 64 (w0FtsNode S_UPPER k 0 pidx) := by
  have hpre : (0x1104#64 : Word) = BitVec.ofNat 64 TAG_FTS_NODE ||| (BitVec.ofNat 64 S_UPPER <<< 8) := rfl
  have h0 : BitVec.ofNat 64 0 <<< 24 = (0#64 : Word) := rfl
  have h := w0FtsNode_bv S_UPPER k 0 pidx (by unfold S_UPPER; decide) (by omega) (by decide) hpidx
  rw [← hpre, h0] at h
  simpa only [BitVec.or_zero] using h

private theorem fvUpperK_step (pos : Nat) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37)
    (k uIdx : Nat) (hk : k = 0 ∨ k = 1) (huIdx : uIdx < 8) (cur : Node)
    (u : MachineState) (hpc : u.pc = 0x1bfc#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu19 : u.getReg .x19 = BitVec.ofNat 64 k)
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 uIdx)
    (hu14 : u.getReg .x14 = nodeLo0 cur)
    (hu15 : u.getReg .x15 = nodeLo1 cur)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hna : FtsNarrAt u p) (hsf : FtsSavedFrame s0 u sp) :
    let sib := p.merkle ⟨k, by unfold MERKLE_SLOTS; omega⟩
    let (lt, rt) := if uIdx % 2 = 0 then (cur, sib) else (sib, cur)
    let idealU : OracleComp HashSpec Node := do
      let ans ← HashSpec.query (wireFtsNode pos S_UPPER k 0 (uIdx / 2) lt rt)
      pure (merkleNodeOf ans)
    SimRun verifyImage u idealU 71
      (fun t nxt c =>
        t.pc = (if k = 0 then 0x1bfc#64 else 0x1c7c#64) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x23 = BitVec.ofNat 64 (uIdx / 2) ∧
        t.getReg .x14 = nodeLo0 nxt ∧
        t.getReg .x15 = nodeLo1 nxt ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        FtsNarrAt t p ∧
        FtsSavedFrame s0 t sp ∧
        RegsPreserved fvLoopClob u t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 71 ∧
        c.cycles ≤ 73 + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 ∧
        c.calls = 1) := by
  intro sib
  -- U0 [222..226) -> read_narr(137 + k)
  have hst0 := symRun_sound fvSymU0 (fv_code_sub (lo := 222) (len := 4) (by decide)) u hpc trivial
  set u1 := fvSymU0.res.st.toState u (fvSymU0.res.pc.eval u) with hu1
  have hu1pc : u1.pc = 0x1c0c#64 := by simp only [hu1, SymState.toState_pc, fvSymU0.res, E.eval]
  have hmem0 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil fvMemU0 u _
  have hreg0 : RegsPreserved [.x10, .x24, .x25, .x26] u u1 := SymState.regsPreserved fvPresU0 u _
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (137 + k) := by
    simp only [hu1, SymState.toState_getReg, fvSymU0.res, RegFile.get, E.eval, BinOp.eval, hu19]
    rw [BitVec.add_comm]
    exact bv_ofNat_add 137 k
  have hna1 : NarrAt u1 (137 + k) sib := by
    have ha : ∀ a, u1.getMem a = u.getMem a := hmem0
    have hna' := narr_of_work hna (fun a _ => ha a)
    exact hna'.2.2 ⟨k, by omega⟩
  obtain ⟨u2, hst226, hu2pc, hu2_14, hu2_15, hu2_16, hregs226, hmem226⟩ :=
    call_readNarr (idx := 226) rfl rfl rfl u1 hu1pc (137 + k) (by omega) sib hna1 hu1_10
  have hreg_u_2 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x24, .x25, .x26] u u2 :=
    hreg0.trans hregs226 (by decide) (by decide)
  have hu2_4  : u2.getReg .x4  = BitVec.ofNat 64 pos := (hreg_u_2 .x4 (by decide)).trans hu4
  have hu2_19 : u2.getReg .x19 = BitVec.ofNat 64 k := (hreg_u_2 .x19 (by decide)).trans hu19
  have hu2_23 : u2.getReg .x23 = BitVec.ofNat 64 uIdx := (hreg_u_2 .x23 (by decide)).trans hu23
  have hu2_24 : u2.getReg .x24 = nodeLo0 cur := by
    rw [hregs226 .x24 (by decide)]
    simp only [hu1, SymState.toState_getReg, fvSymU0.res, RegFile.get, E.eval, hu14]
  have hu2_25 : u2.getReg .x25 = nodeLo1 cur := by
    rw [hregs226 .x25 (by decide)]
    simp only [hu1, SymState.toState_getReg, fvSymU0.res, RegFile.get, E.eval, hu15]
  have hu2_26 : u2.getReg .x26 = BitVec.ofNat 64 (nodeHiBit cur) := by
    rw [hregs226 .x26 (by decide)]
    simp only [hu1, SymState.toState_getReg, fvSymU0.res, RegFile.get, E.eval, hu16]
  -- Order (cur, sib) -> (lt, rt)
  have hord : ∃ u3 : MachineState, ∃ kOrd, kOrd ≤ 9 ∧
      Steps verifyImage u2 kOrd kOrd u3 ∧ u3.pc = 0x1c40#64 ∧
      u3.getReg .x14 = nodeLo0 (if uIdx % 2 = 0 then cur else sib) ∧
      u3.getReg .x15 = nodeLo1 (if uIdx % 2 = 0 then cur else sib) ∧
      u3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if uIdx % 2 = 0 then cur else sib)) ∧
      u3.getReg .x28 = nodeLo0 (if uIdx % 2 = 0 then sib else cur) ∧
      u3.getReg .x29 = nodeLo1 (if uIdx % 2 = 0 then sib else cur) ∧
      u3.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (if uIdx % 2 = 0 then sib else cur)) ∧
      RegsPreserved [.x5, .x14, .x15, .x16, .x28, .x29, .x30] u2 u3 ∧ (∀ a, u3.getMem a = u2.getMem a) := by
    have hstBr := symRun_sound fvSymUOrdBr (fv_code_sub (lo := 227) (len := 2) (by decide)) u2
      (by simpa using hu2pc) trivial
    set u2b := fvSymUOrdBr.res.st.toState u2 (fvSymUOrdBr.res.pc.eval u2) with hu2b
    have hmemBr : ∀ a, u2b.getMem a = u2.getMem a := SymState.memEq_of_nil fvMemUOrdBr u2 _
    have hregBr : RegsPreserved [.x5] u2 u2b := SymState.regsPreserved fvPresUOrdBr u2 _
    have hbit : (u2.getReg .x23 &&& 1#64) = BitVec.ofNat 64 (uIdx % 2) := by
      rw [hu2_23]; exact bv_and_mask_ofNat (by omega) (k := 1) rfl (by decide)
    by_cases he : uIdx % 2 = 0
    · have hu2bpc : u2b.pc = 0x1c18#64 := by
        simp only [hu2b, SymState.toState_pc, fvSymUOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, he]
        rfl
      have hstE := symRun_sound fvSymUOrdEven (fv_code_sub (lo := 229) (len := 7) (by decide)) u2b hu2bpc trivial
      set u3 := fvSymUOrdEven.res.st.toState u2b (fvSymUOrdEven.res.pc.eval u2b) with hu3
      have hmemE : ∀ a, u3.getMem a = u2b.getMem a := SymState.memEq_of_nil fvMemUOrdEven u2b _
      refine ⟨u3, 9, by decide, hstBr.trans hstE,
        by simp only [hu3, SymState.toState_pc, fvSymUOrdEven.res, E.eval],
        ?_, ?_, ?_, ?_, ?_, ?_,
        hregBr.trans (SymState.regsPreserved fvPresUOrdEven u2b _) (by decide) (by decide),
        fun a => (hmemE a).trans (hmemBr a)⟩
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x24 (by decide)).trans hu2_24
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x25 (by decide)).trans hu2_25
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x26 (by decide)).trans hu2_26
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x14 (by decide)).trans hu2_14
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x15 (by decide)).trans hu2_15
      · simp only [if_pos he, hu3, SymState.toState_getReg, fvSymUOrdEven.res, RegFile.get, E.eval]
        exact (hregBr .x16 (by decide)).trans hu2_16
    · have hmod1 : uIdx % 2 = 1 := by omega
      have hu2bpc : u2b.pc = 0x1c34#64 := by
        simp only [hu2b, SymState.toState_pc, fvSymUOrdBr.res, E.eval, CmpOp.eval, BinOp.eval, hbit, hmod1]
        rfl
      have hstO := symRun_sound fvSymUOrdOdd (fv_code_sub (lo := 236) (len := 3) (by decide)) u2b hu2bpc trivial
      set u3 := fvSymUOrdOdd.res.st.toState u2b (fvSymUOrdOdd.res.pc.eval u2b) with hu3
      have hmemO : ∀ a, u3.getMem a = u2b.getMem a := SymState.memEq_of_nil fvMemUOrdOdd u2b _
      refine ⟨u3, 5, by decide, hstBr.trans hstO,
        by simp only [hu3, SymState.toState_pc, fvSymUOrdOdd.res, E.eval],
        ?_, ?_, ?_, ?_, ?_, ?_,
        hregBr.trans (SymState.regsPreserved fvPresUOrdOdd u2b _) (by decide) (by decide),
        fun a => (hmemO a).trans (hmemBr a)⟩
      · simp only [if_neg he]; exact (SymState.regsPreserved fvPresUOrdOdd u2b _ .x14 (by decide)).trans ((hregBr .x14 (by decide)).trans hu2_14)
      · simp only [if_neg he]; exact (SymState.regsPreserved fvPresUOrdOdd u2b _ .x15 (by decide)).trans ((hregBr .x15 (by decide)).trans hu2_15)
      · simp only [if_neg he]; exact (SymState.regsPreserved fvPresUOrdOdd u2b _ .x16 (by decide)).trans ((hregBr .x16 (by decide)).trans hu2_16)
      · simp only [if_neg he, hu3, SymState.toState_getReg, fvSymUOrdOdd.res, RegFile.get, E.eval]
        exact (hregBr .x24 (by decide)).trans hu2_24
      · simp only [if_neg he, hu3, SymState.toState_getReg, fvSymUOrdOdd.res, RegFile.get, E.eval]
        exact (hregBr .x25 (by decide)).trans hu2_25
      · simp only [if_neg he, hu3, SymState.toState_getReg, fvSymUOrdOdd.res, RegFile.get, E.eval]
        exact (hregBr .x26 (by decide)).trans hu2_26
  obtain ⟨u3, kOrd, hkOrd, hstOrd, hu3pc, hu3_14, hu3_15, hu3_16, hu3_28, hu3_29, hu3_30, hregOrd, hmemOrd⟩ := hord
  have hstMrg := symRun_sound fvSymUMerge (fv_code_sub (lo := 239) (len := 8) (by decide)) u3 hu3pc trivial
  set u4 := fvSymUMerge.res.st.toState u3 (fvSymUMerge.res.pc.eval u3) with hu4_def
  have hu4pc : u4.pc = 0x1c60#64 := by simp only [hu4_def, SymState.toState_pc, fvSymUMerge.res, E.eval]
  have hmemMrg : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil fvMemUMerge u3 _
  have hreg_u3_4 : RegsPreserved [.x5, .x10, .x11, .x23] u3 u4 := SymState.regsPreserved fvPresUMerge u3 _
  have hreg_2_4 : RegsPreserved [.x5, .x10, .x11, .x14, .x15, .x16, .x23, .x28, .x29, .x30] u2 u4 :=
    hregOrd.trans hreg_u3_4 (by decide) (by decide)
  have hu4_4  : u4.getReg .x4  = BitVec.ofNat 64 pos := (hreg_2_4 .x4 (by decide)).trans hu2_4
  have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 k := (hreg_2_4 .x19 (by decide)).trans hu2_19
  have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 (uIdx / 2) := by
    simp only [hu4_def, SymState.toState_getReg, fvSymUMerge.res, RegFile.get, E.eval, BinOp.eval,
      (hregOrd .x23 (by decide)).trans hu2_23]
    simpa using bv_shr_ofNat (by omega) (k := 1)
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (w0FtsNode S_UPPER k 0 (uIdx / 2)) := by
    simp only [hu4_def, SymState.toState_getReg, fvSymUMerge.res, RegFile.get, E.eval, BinOp.eval,
      (hregOrd .x19 (by decide)).trans hu2_19, (hregOrd .x23 (by decide)).trans hu2_23]
    have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
    rw [hsh1, bv_shr_ofNat (by omega) (k := 1)]
    exact w0FtsNode_upper_bv k (uIdx / 2) (by omega) (by omega)
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 pos := by
    simp only [hu4_def, SymState.toState_getReg, fvSymUMerge.res, RegFile.get, E.eval,
      (hregOrd .x4 (by decide)).trans hu2_4]
  let lt := if uIdx % 2 = 0 then cur else sib
  let rt := if uIdx % 2 = 0 then sib else cur
  have hhp := call_hashPair (idx := 247) rfl rfl rfl u4 hu4pc pos S_UPPER k 0 (uIdx / 2) lt rt
    (by unfold w0FtsNode TAG_FTS_NODE S_UPPER; omega) hu4_10 hu4_11
    ((hreg_u3_4 .x14 (by decide)).trans hu3_14) ((hreg_u3_4 .x15 (by decide)).trans hu3_15)
    ((hreg_u3_4 .x16 (by decide)).trans hu3_16) ((hreg_u3_4 .x28 (by decide)).trans hu3_28)
    ((hreg_u3_4 .x29 (by decide)).trans hu3_29) ((hreg_u3_4 .x30 (by decide)).trans hu3_30)
  have hst_u_4 : Steps verifyImage u (kOrd + 20) (kOrd + 20) u4 :=
    Steps.of_eq (((hst0.trans hst226).trans hstOrd).trans hstMrg)
      (by simp [fvSymU0.res, fvSymUMerge.res]; omega) (by simp [fvSymU0.res, fvSymUMerge.res]; omega)
  have hreg_u_4 : RegsPreserved (.x23 :: .x24 :: .x25 :: .x26 :: fvCallClob) u u4 :=
    hreg_u_2.trans hreg_2_4 (by decide) (by decide)
  have hmem_u_4 : ∀ a, u4.getMem a = u.getMem a := fun a =>
    (hmemMrg a).trans ((hmemOrd a).trans ((hmem226 a).trans (hmem0 a)))
  have hpair_eq : (if uIdx % 2 = 0 then (cur, sib) else (sib, cur)) = (lt, rt) := by
    by_cases h : uIdx % 2 = 0 <;> simp [lt, rt, h]
  rw [hpair_eq]
  refine ((SimRun.steps_then hst_u_4 hhp).bind
    (ideal₂ := fun ans => pure (merkleNodeOf ans))
    (m₂ := 21)
    (P₂ := fun u5 _ _ t nxt c =>
      t.pc = (if k = 0 then 0x1bfc#64 else 0x1c7c#64) ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧
      t.getReg .x19 = BitVec.ofNat 64 (k + 1) ∧
      t.getReg .x23 = BitVec.ofNat 64 (uIdx / 2) ∧
      t.getReg .x14 = nodeLo0 nxt ∧
      t.getReg .x15 = nodeLo1 nxt ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
      RegsPreserved (.x19 :: fvCallClob) u5 t ∧ MemEqOutside ftsWorkRanges u5 t ∧
      c.steps ≤ 21 ∧ c.cycles ≤ 24 ∧ c.blocks = 0 ∧ c.calls = 0) ?_).conseq ?_ ?_
  · rintro u5 ans _ ⟨c₁', ⟨hu5pc, hm0, hm8, hm16, _, hregs5, hmem5, rfl⟩, -, rfl⟩ _
    have hstPost := symRun_sound fvSymUPostHp (fv_code_sub (lo := 248) (len := 2) (by decide)) u5
      (by simpa using hu5pc) trivial
    set u6 := fvSymUPostHp.res.st.toState u5 (fvSymUPostHp.res.pc.eval u5) with hu6
    have hu6pc : u6.pc = 0x1c6c#64 := by simp only [hu6, SymState.toState_pc, fvSymUPostHp.res, E.eval]
    have hmemPost : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil fvMemUPostHp u5 _
    obtain ⟨u7, hst250, hu7pc, hu7_14, hu7_15, hu7_16, hregs250, hmem250⟩ :=
      call_houtRed_merkle (idx := 250) rfl rfl rfl u6 hu6pc ans
        ((hmemPost _).trans hm0) ((hmemPost _).trans hm8) ((hmemPost _).trans hm16)
        (by simp only [hu6, SymState.toState_getReg, fvSymUPostHp.res, RegFile.get, E.eval])
        (by simp only [hu6, SymState.toState_getReg, fvSymUPostHp.res, RegFile.get, E.eval])
    have hstNext := symRun_sound fvSymUNext (fv_code_sub (lo := 251) (len := 3) (by decide)) u7
      (by simpa using hu7pc) trivial
    set u8 := fvSymUNext.res.st.toState u7 (fvSymUNext.res.pc.eval u7) with hu8
    have hmemNext : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil fvMemUNext u7 _
    have hregPost : RegsPreserved [.x10, .x11] u5 u6 := SymState.regsPreserved fvPresUPostHp u5 _
    have hregNext : RegsPreserved [.x5, .x19] u7 u8 := SymState.regsPreserved fvPresUNext u7 _
    have hreg_4_8 : RegsPreserved (.x19 :: fvCallClob) u4 u8 := by
      have hr1 : RegsPreserved fvCallClob u4 u6 := hregs5.trans hregPost (by decide) (by decide)
      have hr2 : RegsPreserved fvCallClob u4 u7 := hr1.trans hregs250 (by decide) (by decide)
      exact hr2.trans hregNext (by decide) (by decide)
    have hreg_5_8 : RegsPreserved (.x19 :: fvCallClob) u5 u8 := by
      have hr1 : RegsPreserved fvCallClob u5 u7 := hregPost.trans hregs250 (by decide) (by decide)
      exact hr1.trans hregNext (by decide) (by decide)
    have hm_5_8 : MemEqOutside ftsWorkRanges u5 u8 := fun a _ =>
      (hmemNext a).trans ((hmem250 a).trans (hmemPost a))
    have hu7_19 : u7.getReg .x19 = BitVec.ofNat 64 k :=
      (hregs250 .x19 (by decide)).trans ((hregPost .x19 (by decide)).trans ((hregs5 .x19 (by decide)).trans hu4_19))
    have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 (k + 1) := by
      simp only [hu8, SymState.toState_getReg, fvSymUNext.res, RegFile.get, E.eval, BinOp.eval, hu7_19]
      exact bv_ofNat_add k 1
    have hu8pc : u8.pc = (if k = 0 then 0x1bfc#64 else 0x1c7c#64) := by
      simp only [hu8, SymState.toState_pc, fvSymUNext.res, E.eval, CmpOp.eval, BinOp.eval, hu7_19]
      rcases hk with rfl | rfl <;> rfl
    have htail : Steps verifyImage u5 21 24 u8 :=
      Steps.of_eq ((hstPost.trans hst250).trans hstNext) (by decide) (by decide)
    refine (SimRun.of_steps_val (merkleNodeOf ans) htail).conseq (by decide) ?_
    rintro u8' _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨hu8pc,
      (hreg_4_8 .x4 (by decide)).trans hu4_4,
      hu8_19,
      (hreg_4_8 .x23 (by decide)).trans hu4_23,
      (hregNext .x14 (by decide)).trans hu7_14,
      (hregNext .x15 (by decide)).trans hu7_15,
      (hregNext .x16 (by decide)).trans hu7_16,
      hreg_5_8, hm_5_8, by decide, by decide, rfl, rfl⟩
  · omega
  · rintro t nxt _ ⟨u5, ans, c₁, c₂, ⟨c₁', ⟨_, _, _, _, _, hreg45, hmem45, rfl⟩, -, rfl⟩, -,
      ⟨hpc, h4, h19, h23, h14, h15, h16, hreg5t, hmem5t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hm_ut : MemEqOutside ftsWorkRanges u t :=
      MemEqOutside.trans (fun a _ => hmem_u_4 a) (hmem45.trans hmem5t)
    have hreg_4_t : RegsPreserved fvLoopClob u4 t := hreg45.trans hreg5t (by decide) (by decide)
    have hr_ut : RegsPreserved fvLoopClob u t :=
      hreg_u_4.trans hreg_4_t (by decide) (by decide)
    refine ⟨hpc, h4, h19, h23, h14, h15, h16,
      narr_of_work hna hm_ut,
      savedFrame_of_work hsp.1 hsf (hr_ut .x2 (by decide)) hm_ut,
      hr_ut, hm_ut, ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, hblk2]
    · simp only [ExecCost.add, hcal2]

private theorem fvUpperAndEpi_spec (pos u0 : Nat) (p : ParsedSig) (sp : Word) (s0 : MachineState)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (hpos : pos < 2 ^ 37) (hu0 : u0 < 8) (cur : Node)
    (u : MachineState) (hpc : u.pc = 0x1bf8#64)
    (hu4 : u.getReg .x4 = BitVec.ofNat 64 pos)
    (hu23 : u.getReg .x23 = BitVec.ofNat 64 u0)
    (hu14 : u.getReg .x14 = nodeLo0 cur)
    (hu15 : u.getReg .x15 = nodeLo1 cur)
    (hu16 : u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur))
    (hna : FtsNarrAt u p) (hsf : FtsSavedFrame s0 u sp)
    (hs3eq : u.getReg .x3 = s0.getReg .x3) (hs22eq : u.getReg .x22 = s0.getReg .x22)
    (hxs2 : s0.getReg .x2 = sp) :
    let idealTop : OracleComp HashSpec (Node × Node) := do
      let s0m := p.merkle ⟨0, by decide⟩
      let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0m) else (s0m, cur)
      let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
      let s1m := p.merkle ⟨1, by decide⟩
      let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur, s1m) else (s1m, cur)
      let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
      let s2m := p.merkle ⟨2, by decide⟩
      pure (if (u0 / 4) % 2 = 0 then (cur, s2m) else (s2m, cur))
    SimRun verifyImage u idealTop 182
      (fun t res c =>
        t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        ChildAt t res.1 res.2 ∧
        RegsPreserved ftsVerClob s0 t ∧
        MemEqOutside ftsWorkRanges u t ∧
        c.steps ≤ 182 ∧
        c.cycles ≤ 186 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 ∧
        c.calls = 2) := by
  have hstInit := symRun_sound fvSymUInit (fv_code_sub (lo := 221) (len := 1) (by decide)) u hpc trivial
  set u1 := fvSymUInit.res.st.toState u (fvSymUInit.res.pc.eval u) with hu1
  have hu1pc : u1.pc = 0x1bfc#64 := by simp only [hu1, SymState.toState_pc, fvSymUInit.res, E.eval]
  have hmemInit : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil fvMemUInit u _
  have hregInit : RegsPreserved [.x19] u u1 := SymState.regsPreserved fvPresUInit u _
  have hstep0 := fvUpperK_step pos p sp s0 hsp hpos 0 u0 (Or.inl rfl) hu0 cur u1 hu1pc
    ((hregInit .x4 (by decide)).trans hu4)
    (by simp only [hu1, SymState.toState_getReg, fvSymUInit.res, RegFile.get, E.eval])
    ((hregInit .x23 (by decide)).trans hu23)
    ((hregInit .x14 (by decide)).trans hu14)
    ((hregInit .x15 (by decide)).trans hu15)
    ((hregInit .x16 (by decide)).trans hu16)
    (narr_of_work hna (fun a _ => hmemInit a))
    (savedFrame_of_work hsp.1 hsf (hregInit .x2 (by decide)) (fun a _ => hmemInit a))
  refine ((SimRun.steps_then hstInit hstep0).bind
    (ideal₂ := fun cur1 => do
      let s1m := p.merkle ⟨1, by decide⟩
      let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur1, s1m) else (s1m, cur1)
      let cur2 := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
      let s2m := p.merkle ⟨2, by decide⟩
      pure (if (u0 / 4) % 2 = 0 then (cur2, s2m) else (s2m, cur2)))
    (m₂ := 110)
    (P₂ := fun u2 _ _ t res c =>
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧
      ChildAt t res.1 res.2 ∧
      (∀ r ∉ ftsVerClob, r ≠ .x3 → r ≠ .x22 → t.getReg r = s0.getReg r) ∧
      t.getReg .x3 = u2.getReg .x3 ∧ t.getReg .x22 = u2.getReg .x22 ∧
      MemEqOutside ftsWorkRanges u2 t ∧
      c.steps ≤ 110 ∧
      c.cycles ≤ 112 + ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 1 ∧
      c.calls = 1) ?_).conseq ?_ ?_
  · rintro u2 cur1 _ ⟨c₁', ⟨hu2pc, hu2_4, hu2_19, hu2_23, hu2_14, hu2_15, hu2_16, hna2, hsf2, _, _, _, _, _, _⟩, -, rfl⟩ _
    have hstep1 := fvUpperK_step pos p sp s0 hsp hpos 1 (u0 / 2) (Or.inr rfl) (by omega) cur1 u2
      (by simpa using hu2pc) hu2_4 hu2_19 hu2_23 hu2_14 hu2_15 hu2_16 hna2 hsf2
    have hdiv4 : (u0 / 2) / 2 = u0 / 4 := Nat.div_div_eq_div_mul _ _ _
    rw [hdiv4] at hstep1
    refine (hstep1.bind
      (ideal₂ := fun cur2 => pure (if (u0 / 4) % 2 = 0 then (cur2, p.merkle ⟨2, by decide⟩) else (p.merkle ⟨2, by decide⟩, cur2)))
      (m₂ := 39)
      (P₂ := fun u3 cur2 _ t res c =>
        t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        ChildAt t res.1 res.2 ∧
        (∀ r ∉ ftsVerClob, r ≠ .x3 → r ≠ .x22 → t.getReg r = s0.getReg r) ∧
        t.getReg .x3 = u3.getReg .x3 ∧ t.getReg .x22 = u3.getReg .x22 ∧
        MemEqOutside ftsWorkRanges u3 t ∧
        c = ⟨39, 39, 0, 0⟩) ?_).conseq ?_ ?_
    · rintro u3 cur2 _ ⟨hu3pc, hu3_4, _, hu3_23, hu3_14, hu3_15, hu3_16, hna3, hsf3, _, _, _, _, _, _⟩ _
      have hu3pc' : u3.pc = 0x1c7c#64 := by simpa using hu3pc
      have hu3_23' : u3.getReg .x23 = BitVec.ofNat 64 (u0 / 4) := by simpa [hdiv4] using hu3_23
      have hstF0 := symRun_sound fvSymFinal0 (fv_code_sub (lo := 254) (len := 4) (by decide)) u3 hu3pc' trivial
      set u4 := fvSymFinal0.res.st.toState u3 (fvSymFinal0.res.pc.eval u3) with hu4_def
      have hu4pc : u4.pc = 0x1c8c#64 := by simp only [hu4_def, SymState.toState_pc, fvSymFinal0.res, E.eval]
      have hmemF0 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil fvMemFinal0 u3 _
      have hregF0 : RegsPreserved [.x10, .x24, .x25, .x26] u3 u4 := SymState.regsPreserved fvPresFinal0 u3 _
      have hna4 : NarrAt u4 139 (p.merkle ⟨2, by decide⟩) :=
        (narr_of_work hna3 (fun a _ => hmemF0 a)).2.2 ⟨2, by decide⟩
      obtain ⟨u5, hst258, hu5pc, hu5_14, hu5_15, hu5_16, hregs258, hmem258⟩ :=
        call_readNarr (idx := 258) rfl rfl rfl u4 hu4pc 139 (by decide) (p.merkle ⟨2, by decide⟩) hna4
          (by simp only [hu4_def, SymState.toState_getReg, fvSymFinal0.res, RegFile.get, E.eval])
      have hstF1 := symRun_sound fvSymFinal1 (fv_code_sub (lo := 259) (len := 7) (by decide)) u5
        (by simpa using hu5pc) trivial
      set u6 := fvSymFinal1.res.st.toState u5 (fvSymFinal1.res.pc.eval u5) with hu6_def
      have hu6pc : u6.pc = 0x1cac#64 := by simp only [hu6_def, SymState.toState_pc, fvSymFinal1.res, E.eval]
      have hmemF1 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil fvMemFinal1 u5 _
      have hregF1 : RegsPreserved [.x10, .x14, .x15, .x16, .x28, .x29, .x30] u5 u6 := SymState.regsPreserved fvPresFinal1 u5 _
      have hreg_3_5 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x24, .x25, .x26] u3 u5 :=
        hregF0.trans hregs258 (by decide) (by decide)
      have hu5_23 : u5.getReg .x23 = BitVec.ofNat 64 (u0 / 4) := (hreg_3_5 .x23 (by decide)).trans hu3_23'
      let isRight := decide ((u0 / 4) % 2 ≠ 0)
      have hu6_10 : u6.getReg .x10 = if isRight then 1#64 else 0#64 := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval, BinOp.eval, hu5_23]
        have hdiv : u0 / 4 = 0 ∨ u0 / 4 = 1 := by omega
        rcases hdiv with h | h <;> simp [isRight, h]
      have hu6_14 : u6.getReg .x14 = nodeLo0 cur2 := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval]
        rw [hregs258 .x24 (by decide)]
        simp only [hu4_def, SymState.toState_getReg, fvSymFinal0.res, RegFile.get, E.eval, hu3_14]
      have hu6_15 : u6.getReg .x15 = nodeLo1 cur2 := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval]
        rw [hregs258 .x25 (by decide)]
        simp only [hu4_def, SymState.toState_getReg, fvSymFinal0.res, RegFile.get, E.eval, hu3_15]
      have hu6_16 : u6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur2) := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval]
        rw [hregs258 .x26 (by decide)]
        simp only [hu4_def, SymState.toState_getReg, fvSymFinal0.res, RegFile.get, E.eval, hu3_16]
      have hu6_28 : u6.getReg .x28 = nodeLo0 (p.merkle ⟨2, by decide⟩) := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval, hu5_14]
      have hu6_29 : u6.getReg .x29 = nodeLo1 (p.merkle ⟨2, by decide⟩) := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval, hu5_15]
      have hu6_30 : u6.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (p.merkle ⟨2, by decide⟩)) := by
        simp only [hu6_def, SymState.toState_getReg, fvSymFinal1.res, RegFile.get, E.eval, hu5_16]
      obtain ⟨u7, hst266, hu7pc, hch7, hregs266, hmem266⟩ :=
        call_storeChild (idx := 266) rfl rfl rfl u6 hu6pc cur2 (p.merkle ⟨2, by decide⟩) isRight
          hu6_10 hu6_14 hu6_15 hu6_16 hu6_28 hu6_29 hu6_30
      have hreg_3_7 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x24, .x25, .x26, .x28, .x29, .x30] u3 u7 := by
        have hr1 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x24, .x25, .x26, .x28, .x29, .x30] u3 u6 :=
          hreg_3_5.trans hregF1 (by decide) (by decide)
        exact hr1.trans hregs266 (by decide) (by decide)
      have hm_3_7 : MemEqOutside ftsWorkRanges u3 u7 :=
        MemEqOutside.trans (fun a _ => (hmemF1 a).trans ((hmem258 a).trans (hmemF0 a))) hmem266
      have hsf7 : FtsSavedFrame s0 u7 sp := savedFrame_of_work hsp.1 hsf3 (hreg_3_7 .x2 (by decide)) hm_3_7
      have hoblEpi : fvSymEpi.res.obligs u7 := by
        have sp_val : ∀ off : Word, off.toNat ≤ 48 → off.toNat % 8 = 0 →
            accessValid ((sp + 0xffffffffffffffc0#64) + off) 8 = true := by
          intro off hoff _
          apply accessValid_of_nat _ 8
          · have hsp1 := hsp.1; have hsp2 := hsp.2.1
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_add, h64, sp_add_neg_toNat sp 0xffffffffffffffc0#64 (by omega) (by decide) (by decide),
              show (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 from rfl,
              Nat.mod_eq_of_lt (by unfold RODATA_LO at *; omega)]
            unfold RODATA_LO MEMORY_BYTES at *; omega
          · have hsp1 := hsp.1; have hsp3 := hsp.2.2
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            rw [BitVec.toNat_add, h64, sp_add_neg_toNat sp 0xffffffffffffffc0#64 (by omega) (by decide) (by decide),
              show (0xffffffffffffffc0#64 : Word).toNat = 18446744073709551552 from rfl,
              Nat.mod_eq_of_lt (b := 18446744073709551616) (by have := hsp.2.1; unfold RODATA_LO at *; omega)]
            omega
        simp only [Result.obligs, fvSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsf7.1]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact sp_val _ (by decide) (by decide)
      obtain ⟨u8, hu8_def⟩ : ∃ u8, u8 = fvSymEpi.res.st.toState u7 (fvSymEpi.res.pc.eval u7) := ⟨_, rfl⟩
      have hstEpi : Steps verifyImage u7 fvSymEpi.res.steps fvSymEpi.res.cycles u8 :=
        hu8_def ▸ symRun_sound fvSymEpi (fv_code_sub (lo := 267) (len := 8) (by decide)) u7
          (by simpa using hu7pc) hoblEpi
      have hu8pc : u8.pc = 0x1cd0#64 := by simp only [hu8_def, SymState.toState_pc, fvSymEpi.res, E.eval]
      have hmemEpi : ∀ a, u8.getMem a = u7.getMem a := hu8_def ▸ SymState.memEq_of_nil fvMemEpi u7 (fvSymEpi.res.pc.eval u7)
      have hregEpi : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21] u7 u8 :=
        hu8_def ▸ SymState.regsPreserved fvPresEpi u7 (fvSymEpi.res.pc.eval u7)
      obtain ⟨u9, hu9_def⟩ : ∃ u9, u9 = u8.setPC (u8.getReg .x1 &&& ~~~1#64) := ⟨_, rfl⟩
      have hstRet : Steps verifyImage u8 1 1 u9 :=
        hu9_def ▸ Steps.of_ret codeAt_fts 275 rfl u8 (by simpa [VR_PC_fts_ver_all] using hu8pc)
      have htot : Steps verifyImage u3 39 39 u9 :=
        Steps.of_eq ((((hstF0.trans hst258).trans hstF1).trans hst266).trans hstEpi |>.trans hstRet)
          (by decide) (by decide)
      have hu8_1 : u8.getReg .x1 = s0.getReg .x1 := by
        simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]
        simpa only [BitVec.add_zero] using hsf7.2.1
      have hch_res : ChildAt u9
          (if (u0 / 4) % 2 = 0 then (cur2, p.merkle ⟨2, by decide⟩) else (p.merkle ⟨2, by decide⟩, cur2)).1
          (if (u0 / 4) % 2 = 0 then (cur2, p.merkle ⟨2, by decide⟩) else (p.merkle ⟨2, by decide⟩, cur2)).2 := by
        have hch' : ChildAt u8 (if isRight then p.merkle ⟨2, by decide⟩ else cur2) (if isRight then cur2 else p.merkle ⟨2, by decide⟩) :=
          ⟨⟨(hmemEpi _).trans hch7.1.1, (hmemEpi _).trans hch7.1.2.1, (hmemEpi _).trans hch7.1.2.2⟩,
           ⟨(hmemEpi _).trans hch7.2.1, (hmemEpi _).trans hch7.2.2.1, (hmemEpi _).trans hch7.2.2.2⟩⟩
        have hch9 : ChildAt u9 (if isRight then p.merkle ⟨2, by decide⟩ else cur2) (if isRight then cur2 else p.merkle ⟨2, by decide⟩) :=
          ⟨⟨by simp [hu9_def]; exact hch'.1.1, by simp [hu9_def]; exact hch'.1.2.1, by simp [hu9_def]; exact hch'.1.2.2⟩,
           ⟨by simp [hu9_def]; exact hch'.2.1, by simp [hu9_def]; exact hch'.2.2.1, by simp [hu9_def]; exact hch'.2.2.2⟩⟩
        by_cases h : (u0 / 4) % 2 = 0 <;> simp [isRight, h] at hch9 ⊢ <;> exact hch9
      have hsaved_rest : ∀ r ∉ ftsVerClob, r ≠ .x3 → r ≠ .x22 → u9.getReg r = s0.getReg r := by
        intro r hr h3 h22
        rw [hu9_def, MachineState.getReg_setPC]
        cases r with
        | x0 => rfl
        | x1 => exact hu8_1
        | x2 =>
          simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, BinOp.eval, hsf7.1]
          rw [BitVec.add_assoc]
          have hzero : (0xffffffffffffffc0#64 + 0x40#64 : Word) = 0#64 := rfl
          rw [hzero, BitVec.add_zero]
          exact hxs2.symm
        | x8  => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.1
        | x9  => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.2.1
        | x18 => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.2.2.1
        | x19 => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.2.2.2.1
        | x20 => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.2.2.2.2.1
        | x21 => simp only [hu8_def, SymState.toState_getReg, fvSymEpi.res, RegFile.get, E.eval, Addr.eval, hsf7.1]; exact hsf7.2.2.2.2.2.2.2
        | x3 => exact absurd rfl h3
        | x22 => exact absurd rfl h22
        | _ => exact absurd (by decide) hr
      have hm_3_9 : MemEqOutside ftsWorkRanges u3 u9 :=
        hm_3_7.trans (fun a _ => by simp only [hu9_def, MachineState.getMem_setPC]; exact hmemEpi a)
      refine (SimRun.of_steps_val _ htot).conseq (by decide) ?_
      rintro u9' _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨by rw [hu9_def]; change u8.getReg .x1 &&& ~~~1#64 = _; rw [hu8_1],
        by rw [hu9_def, MachineState.getReg_setPC, hregEpi .x4 (by decide), hreg_3_7 .x4 (by decide), hu3_4],
        hch_res, hsaved_rest,
        by rw [hu9_def, MachineState.getReg_setPC, hregEpi .x3 (by decide), hreg_3_7 .x3 (by decide)],
        by rw [hu9_def, MachineState.getReg_setPC, hregEpi .x22 (by decide), hreg_3_7 .x22 (by decide)],
        hm_3_9, rfl⟩
    · omega
    · rintro t res _ ⟨u3, cur2, cₐ, c_b, ⟨_, _, _, _, _, _, _, _, _, hreg23, hmem23, hst1', hcyc1', hblk1', hcal1'⟩, -,
        ⟨hpc, hx4, hch, hrest, h3, h22, hmem3t, rfl⟩, -, rfl⟩ _
      refine ⟨hpc, hx4, hch, hrest, h3.trans (hreg23 .x3 (by decide)), h22.trans (hreg23 .x22 (by decide)),
        hmem23.trans hmem3t, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add] at *; omega
      · simp only [ExecCost.add, hblk1']
      · simp only [ExecCost.add, hcal1']
  · simp only [fvSymUInit.res]; omega
  · rintro t res _ ⟨u2, cur1, c₁, c₂, ⟨c₁', ⟨_, _, _, _, _, _, _, _, _, hreg12, hmem12, hst1, hcyc1, hblk1, hcal1⟩, -, rfl⟩, -,
      ⟨hpc, hx4, hch, hrest, h3, h22, hmem2t, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    have hm_ut : MemEqOutside ftsWorkRanges u t :=
      MemEqOutside.trans (fun a _ => hmemInit a) (hmem12.trans hmem2t)
    have hreg_u_2 : RegsPreserved fvLoopClob u u2 := hregInit.trans hreg12 (by decide) (by decide)
    have hqcyc : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
    refine ⟨hpc, hx4, hch, ?_, hm_ut, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases h3r : r = .x3
      · subst h3r; exact h3.trans ((hreg_u_2 .x3 (by decide)).trans hs3eq)
      · by_cases h22r : r = .x22
        · subst h22r; exact h22.trans ((hreg_u_2 .x22 (by decide)).trans hs22eq)
        · exact hrest r hr h3r h22r
    · simp only [ExecCost.add, fvSymUInit.res] at *; omega
    · simp only [ExecCost.add, fvSymUInit.res, hqcyc] at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]
    · simp only [ExecCost.add, hcal1, hcal2]

/-! ============================================================================
    6. Top-Level `fts_ver_all` Exact Refinement Theorem (`543` Blocks)
    ============================================================================ -/

theorem ftsVerAll_spec (pos path53 : Nat) (midRanks : Fin R_MID → Fin N_MID)
    (termRank : Fin N_TERM) (p : ParsedSig) (sp : Word)
    (hsp : 0x10000 + 64 ≤ sp.toNat ∧ sp.toNat ≤ RODATA_LO ∧ sp.toNat % 8 = 0)
    (s : MachineState) (hpc : s.pc = VR_PC_fts_ver_all) (hxs2 : s.getReg .x2 = sp)
    (hro : RoDataAt s) (hdig : DigFtsAt s pos path53)
    (hrk : FtsRanksAt s midRanks termRank) (hna : FtsNarrAt s p) :
    SimRun verifyImage s (ftsVerifyLocal pos path53 midRanks termRank p) 20901
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        ChildAt t res.1 res.2 ∧
        RegsPreserved ftsVerClob s t ∧
        MemEqOutside (ftsMemRanges sp) s t ∧
        c.steps ≤ 20901 ∧
        c.cycles ≤ 135000 ∧
        c.blocks = FTS_VERIFY_BLOCKS ∧
        c.calls = FTS_VERIFY_BLOCKS) := by
  have hpos := hdig.1; have hpath := hdig.2.1
  have hterm := fvTermAndInit_spec pos path53 midRanks termRank p sp hsp s hpc hxs2 hro hdig hrk hna
  have hspec_eq : ftsVerifyLocal pos path53 midRanks termRank p =
      ((do
        let x15 := path53 % 4
        let who15 := (path53 / 4) % W_FULL
        let cwT := decodeTermCw termRank
        let gtop ← ftsGuardChainM pos S_TERM 2 who15 x15 true (CAPS_TERM_2 - cwT 2) (cwT 2) (p.step1 ⟨4, by decide⟩)
        let cur := chainNodeOf (← HashSpec.query (wireFtsLeaf pos who15 x15 gtop))
        let cur1 ← ftsGuardChainM pos S_TERM 1 who15 x15 false 0 CAPS_TERM_1 cur
        let sib1 ← ftsGuardChainM pos S_TERM 1 who15 (x15 ^^^ 1) false (CAPS_TERM_1 - cwT 1) (cwT 1) (p.chains ⟨0, by decide⟩)
        let (l1, r1) := if x15 % 2 = 0 then (cur1, sib1) else (sib1, cur1)
        let cur := chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 1 who15 (x15 / 2) l1 r1))
        let i0 := x15 / 2
        let cur0 ← ftsGuardChainM pos S_TERM 0 who15 i0 false 0 CAPS_TERM_0 cur
        let sib0 ← ftsGuardChainM pos S_TERM 0 who15 (i0 ^^^ 1) false (CAPS_TERM_0 - cwT 0) (cwT 0) (p.chains ⟨1, by decide⟩)
        let (l0, r0) := if i0 % 2 = 0 then (cur0, sib0) else (sib0, cur0)
        pure (chainNodeOf (← HashSpec.query (wireFtsNode pos S_TERM 0 who15 0 l0 r0)))) >>= fun cur => do
          let cur ← ftsVerifyMidLocal pos path53 midRanks p R_MID cur
          let u0 := path53 / 2 ^ 50
          let s0m := p.merkle ⟨0, by decide⟩
          let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0m) else (s0m, cur)
          let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
          let s1m := p.merkle ⟨1, by decide⟩
          let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur, s1m) else (s1m, cur)
          let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
          let s2m := p.merkle ⟨2, by decide⟩
          pure (if (u0 / 4) % 2 = 0 then (cur, s2m) else (s2m, cur))) := by
    simp [ftsVerifyLocal, bind_assoc]
  rw [hspec_eq]
  refine (hterm.bind
    (ideal₂ := fun cur => do
      let cur ← ftsVerifyMidLocal pos path53 midRanks p R_MID cur
      let u0 := path53 / 2 ^ 50
      let s0m := p.merkle ⟨0, by decide⟩
      let (ul0, ur0) := if u0 % 2 = 0 then (cur, s0m) else (s0m, cur)
      let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
      let s1m := p.merkle ⟨1, by decide⟩
      let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur, s1m) else (s1m, cur)
      let cur := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
      let s2m := p.merkle ⟨2, by decide⟩
      pure (if (u0 / 4) % 2 = 0 then (cur, s2m) else (s2m, cur)))
    (m₂ := 19814)
    (P₂ := fun u _ _ t res c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x4 = BitVec.ofNat 64 pos ∧
      ChildAt t res.1 res.2 ∧
      RegsPreserved ftsVerClob s t ∧
      MemEqOutside ftsWorkRanges u t ∧
      c.steps ≤ 19814 ∧
      c.cycles ≤ 87402 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 514 ∧
      c.calls = 514) ?_).conseq ?_ ?_
  · rintro u cur _ ⟨hupc, hu4, hu20, hu21, hu23, hu14, hu15, hu16,
      hro_u, hrk_u, hna_u, hsf_u, hreg_s_u, hmem_s_u, _, _, _, _⟩ _
    have hmid := fvMidRows_spec pos path53 midRanks termRank p sp s hsp hpos hpath R_MID (le_refl _) cur u
      (by simpa [R_MID] using hupc) hu4
      (fun _ => by simpa [R_MID] using hu20)
      (by simpa [R_MID] using hu21)
      (by simpa [R_MID] using hu23)
      hu14 hu15 hu16 hro_u hrk_u hna_u hsf_u
    refine (hmid.bind
      (ideal₂ := fun cur' => do
        let u0 := path53 / 2 ^ 50
        let s0m := p.merkle ⟨0, by decide⟩
        let (ul0, ur0) := if u0 % 2 = 0 then (cur', s0m) else (s0m, cur')
        let cur'' := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 0 0 (u0 / 2) ul0 ur0))
        let s1m := p.merkle ⟨1, by decide⟩
        let (ul1, ur1) := if (u0 / 2) % 2 = 0 then (cur'', s1m) else (s1m, cur'')
        let cur''' := merkleNodeOf (← HashSpec.query (wireFtsNode pos S_UPPER 1 0 (u0 / 4) ul1 ur1))
        let s2m := p.merkle ⟨2, by decide⟩
        pure (if (u0 / 4) % 2 = 0 then (cur''', s2m) else (s2m, cur''')))
      (m₂ := 182)
      (P₂ := fun u' _ _ t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        ChildAt t res.1 res.2 ∧
        RegsPreserved ftsVerClob s t ∧
        MemEqOutside ftsWorkRanges u' t ∧
        c.steps ≤ 182 ∧
        c.cycles ≤ 186 + 2 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 ∧
        c.calls = 2) ?_).conseq ?_ ?_
    · rintro u' cur' _ ⟨hu'pc, hu'4, hu'23, hu'14, hu'15, hu'16, _, _, hna', hsf', hreg_u_u', _, _, _, _, _⟩ _
      have hu0_lt : path53 / 2 ^ 50 < 8 := by omega
      exact fvUpperAndEpi_spec pos (path53 / 2 ^ 50) p sp s hsp hpos hu0_lt cur' u' hu'pc
        hu'4 hu'23 hu'14 hu'15 hu'16 hna' hsf'
        ((hreg_u_u' .x3 (by decide)).trans (hreg_s_u .x3 (by decide)))
        ((hreg_u_u' .x22 (by decide)).trans (hreg_s_u .x22 (by decide)))
        hxs2
    · unfold R_MID; omega
    · rintro t res _ ⟨u', cur', cₐ, c_b, ⟨_, _, _, _, _, _, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, -,
        ⟨hpc, hx4, hch, hreg_st, hmem2, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
      refine ⟨hpc, hx4, hch, hreg_st, hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      · simp only [ExecCost.add] at *; unfold R_MID at *; omega
      · simp only [ExecCost.add] at *; unfold R_MID at *; omega
      · simp only [ExecCost.add, hblk1, hblk2]; unfold R_MID at *; omega
      · simp only [ExecCost.add, hcal1, hcal2]; unfold R_MID at *; omega
  · omega
  · rintro t res _ ⟨u, cur, c₁, c₂, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hmem1, hst1, hcyc1, hblk1, hcal1⟩, -,
      ⟨hpc, hx4, hch, hreg_st, hmem2, hst2, hcyc2, hblk2, hcal2⟩, -, rfl⟩ _
    refine ⟨hpc, hx4, hch, hreg_st, hmem1.trans (memEqOutside_work_to_fts hmem2), ?_, ?_, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add] at *; unfold ORACLE_QUERY_RISCV_CYCLES at *; omega
    · simp only [ExecCost.add, hblk1, hblk2]; unfold FTS_VERIFY_BLOCKS; omega
    · simp only [ExecCost.add, hcal1, hcal2]; unfold FTS_VERIFY_BLOCKS; omega

end ShrincsGolfCandidate.Cubic3S.Machine.FtsVerify



