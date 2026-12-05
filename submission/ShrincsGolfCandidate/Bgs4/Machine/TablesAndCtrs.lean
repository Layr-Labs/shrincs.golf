import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.Machine.Base

/-!
# Wave 9B Tier 1B `init_tables` (`TablesAndCtrs.lean`)

`initTables_spec`: `init_tables` (`173` insns, shared between `signImage` and `verifyImage`, `173` steps, `173` cycles)
writes `ADDR_CCAP[0..6] = [3, 4, 5, 6, 7, 7, 8]` and the per-layer `HT_PARAMS[l]` (stride `128 B`):
`+0 h`, `+8 L`, `+16 w`, `+24 V`, `+32 N_lo`, `+40 N_hi`, `+48 N_top40 = N_hi >> 8`,
`+56 KH_T = WOTS_HIT_K * htCarryT l`, `+64 htMaxCtr l`, `+72 OB_l = 13 + htOthBase l`,
`+80 N_l = htN l`, `+88 htCarrySqRadix l`, `+96 htCarryMaxQ l`, `+104 AB_l = 141 + htAuthBase l`,
`+112 htCarryT l`, `+120 htCarryRawBits l - 64`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### `init_tables` (`13` insns): copy the `528`-byte image tail to `ADDR_CCAP` / `ADDR_HT_PARAMS` -/

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`). -/
def CCapTableAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- `ADDR_HT_PARAMS[l]` (`stride = 128 B`, `l = 0..3`) holds all `16` layer parameters. -/
def HtParamsTableAt (s : MachineState) : Prop :=
  ∀ l < 4,
    let b := ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)
    s.getMem b = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (b + 8#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (b + 16#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (b + 24#64) = BitVec.ofNat 64 (htV l) ∧
    s.getMem (b + 32#64) = BitVec.ofNat 64 (N_HTX l) ∧
    s.getMem (b + 40#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    s.getMem (b + 48#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    s.getMem (b + 56#64) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    s.getMem (b + 64#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (b + 72#64) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    s.getMem (b + 80#64) = BitVec.ofNat 64 (htN l) ∧
    s.getMem (b + 88#64) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    s.getMem (b + 96#64) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    s.getMem (b + 104#64) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    s.getMem (b + 112#64) = BitVec.ofNat 64 (htCarryT l) ∧
    s.getMem (b + 120#64) = BitVec.ofNat 64 (htCarryRawBits l - 64)

/-- Registers clobbered by `init_tables`. -/
def initTablesClob : List Reg := [.x5, .x6, .x7, .x28]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

/-- The image dwords hold the right constants (`j = 0` is the `ADDR_CCAP` dword, `1 + 16 l + k` field `k`
    of layer `l`). -/
private theorem htInit_vals : ∀ l < 4,
    htInitDword (16*l+1) = BitVec.ofNat 64 (htHeight l) ∧
    htInitDword (16*l+2) = BitVec.ofNat 64 (htL l) ∧
    htInitDword (16*l+3) = BitVec.ofNat 64 (htW l) ∧
    htInitDword (16*l+4) = BitVec.ofNat 64 (htV l) ∧
    htInitDword (16*l+5) = BitVec.ofNat 64 (N_HTX l) ∧
    htInitDword (16*l+6) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    htInitDword (16*l+7) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    htInitDword (16*l+8) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    htInitDword (16*l+9) = BitVec.ofNat 64 (htMaxCtr l) ∧
    htInitDword (16*l+10) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    htInitDword (16*l+11) = BitVec.ofNat 64 (htN l) ∧
    htInitDword (16*l+12) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    htInitDword (16*l+13) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    htInitDword (16*l+14) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    htInitDword (16*l+15) = BitVec.ofNat 64 (htCarryT l) ∧
    htInitDword (16*l+16) = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
  decide +kernel

private theorem ccap_vals : ∀ j < 7, extractByte (htInitDword 0) j = BitVec.ofNat 8 (bgsCap j) := by
  decide +kernel

/-- Dword `j` of the image tail (`SEL_BASE + 1808 + 8 j`) is `htInitDword j`. -/
private theorem htInit_load {s : MachineState} (tab : SelTableAt s) (j : Nat) (hj : j < 66) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 (1808 + 8 * j)) = htInitDword j := by
  have hal : (SEL_BASE + BitVec.ofNat 64 1808).toNat % 8 = 0 := by
    rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega
  have h := getMem_of_getByte (n := 528) s (SEL_BASE + BitVec.ofNat 64 1808)
    (BitVec.ofNat (8 * 528) htInitPacked) hal (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega)
    ?_ j (by omega)
  · rw [BitVec.add_assoc, bv_ofNat_add] at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [htInitDword, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 64
    · have h' : 64 * j + b < 8 * 528 := by omega
      simp only [hb, decide_true, Bool.true_and, h']
    · simp [hb]
  · intro i hi
    rw [BitVec.add_assoc, bv_ofNat_add, tab (1808 + i) (by omega), selData_ht i hi]
    apply BitVec.eq_of_toNat_eq
    simp only [htInitByte, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 8
    · have h' : 8 * i + b < 8 * 528 := by omega
      simp only [hb, decide_true, Bool.true_and, h']
    · simp [hb]

private theorem itLen : initTablesCode.length = 13 := rfl

private def itOff (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

private def itFrag (i n : Nat) : List (BitVec 32) := (initTablesCode.drop i).take n

shrincs_block itSymPre := symRun {} (itFrag 0 7) 0x1000#64 8
shrincs_block itSymBody := symRun {} (itFrag 7 5) 0x1000#64 6

private theorem itAddr (i : Nat) (hi : i < 64) : (BitVec.ofNat 64 (0x2c00 + 8 * i)).toNat = 0x2c00 + 8 * i := by
  rw [BitVec.toNat_ofNat]; omega

/-- The copy loop `[7..12)`, `k` iterations left after `i` done. -/
private theorem it_loop {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) :
    ∀ (k i : Nat) (s : MachineState), 0 < k → i + k = 64 →
      s.pc = itOff base 7 →
      s.getReg .x5 = SEL_BASE + BitVec.ofNat 64 (1808 + 8 * i) →
      s.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 8 * i) →
      s.getReg .x28 = 0x2e00#64 →
      SelTableAt s →
      ∃ t : MachineState,
        Steps image s (5 * k) (5 * k) t ∧
        t.pc = itOff base 12 ∧
        (∀ j, i ≤ j → j < 64 → t.getMem (BitVec.ofNat 64 (0x2c00 + 8 * j)) = htInitDword (j + 1)) ∧
        RegsPreserved [.x5, .x6, .x7] s t ∧
        (∀ a : Word, (a.toNat < 0x2c00 + 8 * i ∨ 0x2e00 ≤ a.toNat) → t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero => intro i s hk; omega
  | succ k ih =>
    intro i s _ hik hpc hx5 hx7 hx28 htab
    have hsub : CodeAt image (itOff base 7) (itFrag 7 5) := CodeAt.sub hcode 7 5 (by rw [itLen]; omega)
    have hld : accessValid (SEL_BASE + BitVec.ofNat 64 (1808 + 8 * i) + 8#64) 8 = true := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      apply accessValid_of_nat
      · rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO MEMORY_BYTES; omega
      · rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega
    have hst : accessValid (BitVec.ofNat 64 (0x2c00 + 8 * i) + 0#64) 8 = true := by
      rw [BitVec.add_zero]
      apply accessValid_of_nat
      · rw [itAddr i (by omega)]; unfold MEMORY_BYTES; omega
      · rw [itAddr i (by omega)]; omega
    have hobl : itSymBody.res.obligs s := by
      simp only [Result.obligs, itSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, hx7]
      exact ⟨hst, hld⟩
    have st1 := symRun_reloc itSymBody rfl hsub s hpc hobl
    set s1 := itSymBody.res.st.toState s (itSymBody.res.pc.eval s + (itOff base 7 - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (st := itSymBody.res.st) rfl s _
    have h5 : s1.getReg .x5 = SEL_BASE + BitVec.ofNat 64 (1808 + 8 * (i + 1)) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx5]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 1808 + 8 * i + 8 = 1808 + 8 * (i + 1) by omega]
    have h7 : s1.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 8 * (i + 1)) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 0x2c00 + 8 * i + 8 = 0x2c00 + 8 * (i + 1) by omega]
    have h28 : s1.getReg .x28 = 0x2e00#64 := (hregs1 .x28 (by decide)).trans hx28
    have hmem1 : ∀ a, s1.getMem a =
        if a = BitVec.ofNat 64 (0x2c00 + 8 * i) then htInitDword (i + 1) else s.getMem a := by
      intro a
      simp only [s1, SymState.toState_getMem, itSymBody.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx5,
        BitVec.add_zero]
      split
      · rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
          show 1808 + 8 * i + 8 = 1808 + 8 * (i + 1) by omega, htInit_load htab (i + 1) (by omega)]
      · rfl
    have hframe1 : ∀ a : Word, (a.toNat < 0x2c00 + 8 * i ∨ 0x2c00 + 8 * (i + 1) ≤ a.toNat) →
        s1.getMem a = s.getMem a := by
      intro a ha
      rw [hmem1 a, if_neg]
      intro h; rw [h, itAddr i (by omega)] at ha; omega
    have htab1 : SelTableAt s1 := htab.of_getMem_eq fun a ha => hframe1 a (Or.inr (by unfold SEL_LO at ha; omega))
    have hw1 : s1.getMem (BitVec.ofNat 64 (0x2c00 + 8 * i)) = htInitDword (i + 1) := by
      rw [hmem1, if_pos rfl]
    have hne : (BitVec.ofNat 64 (0x2c00 + 8 * i) + 8#64 != 0x2e00#64) = decide (0 < k) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat] at this
        simp at this; omega
      · simp only [hk0, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]; simp; omega
    have hpc1 : s1.pc = if 0 < k then itOff base 7 else itOff base 12 := by
      simp only [s1, SymState.toState_pc, itSymBody.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx28, hne]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, ↓reduceIte]
        exact bv_reloc_pc base _ 0#64 |>.trans (by simp [itOff])
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine (bv_reloc_pc base _ 0x14#64).trans ?_
        simp only [itOff, bv_ofNat_add]
    by_cases hk0 : 0 < k
    · rw [if_pos hk0] at hpc1
      obtain ⟨t, hstT, hpcT, hwT, hregsT, hfrT⟩ := ih (i + 1) s1 hk0 (by omega) hpc1 h5 h7 h28 htab1
      refine ⟨t, Steps.of_eq (st1.trans hstT) (by simp [itSymBody.res]; omega) (by simp [itSymBody.res]; omega),
        hpcT, ?_, hregs1.trans hregsT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hij hj
        by_cases hji : j = i
        · subst hji
          rw [hfrT _ (Or.inl (by rw [itAddr j hj]; omega)), hw1]
        · exact hwT j (by omega) hj
      · intro a ha
        rw [hfrT a (by omega), hframe1 a (by omega)]
    · rw [if_neg hk0] at hpc1
      have hk : k = 0 := by omega
      subst hk
      have hi : i = 63 := by omega
      subst hi
      refine ⟨s1, Steps.of_eq st1 rfl rfl, hpc1, ?_, hregs1, fun a ha => hframe1 a (by omega)⟩
      intro j hij hj
      have : j = 63 := by omega
      subst this; exact hw1

set_option maxRecDepth 100000 in
/-- **`init_tables` specification** (shared between `sign` and `verify`): copies the `528`-byte tail of the
    data segment (`SEL_BASE + 1808`, `sp = SEL_BASE`) to `ADDR_CCAP` (one dword) and
    `ADDR_HT_PARAMS[0..512)` (`64` dwords) in `328` steps / `328` cycles; clobbers `t0..t3`. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) (hsp : s.getReg .x2 = SEL_BASE) (htab : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 328 328 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsub : CodeAt image base (itFrag 0 7) := by
    simpa [itFrag] using CodeAt.sub hcode 0 7 (by rw [itLen]; omega)
  have hld : accessValid (SEL_BASE + 1808#64) 8 = true := by
    apply accessValid_of_nat
    · rw [show (1808#64 : Word) = BitVec.ofNat 64 1808 from rfl, sel_addr_toNat _ (by omega)]
      unfold SEL_LO MEMORY_BYTES; omega
    · rw [show (1808#64 : Word) = BitVec.ofNat 64 1808 from rfl, sel_addr_toNat _ (by omega)]
      unfold SEL_LO; omega
  have hobl : itSymPre.res.obligs s := by
    simp only [Result.obligs, itSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact hld
  have st0 := symRun_reloc itSymPre rfl hsub s hpc hobl
  set s0 := itSymPre.res.st.toState s (itSymPre.res.pc.eval s + (base - 0x1000#64))
  have hregs0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved (st := itSymPre.res.st) rfl s _
  have hpc0 : s0.pc = itOff base 7 := by
    simp only [s0, SymState.toState_pc, itSymPre.res, E.eval]
    have := bv_reloc_pc base 0#64 28#64
    simp only [BitVec.add_zero, BitVec.zero_add] at this
    exact this
  have h5 : s0.getReg .x5 = SEL_BASE + BitVec.ofNat 64 (1808 + 8 * 0) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have h7 : s0.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 8 * 0) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have h28 : s0.getReg .x28 = 0x2e00#64 := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have hmem0 : ∀ a, s0.getMem a = if a = ADDR_CCAP then htInitDword 0 else s.getMem a := by
    intro a
    simp only [s0, SymState.toState_getMem, itSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp]
    split
    · rename_i h
      rw [if_pos (by rw [h]; rfl)]
      have := htInit_load htab 0 (by omega)
      simpa using this
    · rename_i h
      rw [if_neg (by intro h'; exact h (by rw [h']; rfl))]
  have htab0 : SelTableAt s0 := htab.of_getMem_eq fun a ha => by
    rw [hmem0, if_neg]; intro h; rw [h] at ha; unfold SEL_LO at ha; revert ha; decide
  obtain ⟨s1, st1, hpc1, hw1, hregs1, hfr1⟩ := it_loop hcode 64 0 s0 (by omega) rfl hpc0 h5 h7 h28 htab0
  have hret_code : initTablesCode[12]? = some 0x00008067#32 := rfl
  have st2 := Steps.of_ret hcode 12 hret_code s1 hpc1
  set t := s1.setPC (s1.getReg .x1 &&& ~~~1#64)
  have hregs1' : RegsPreserved initTablesClob s s1 :=
    hregs0.trans hregs1 (fun _ h => h) (fun r h => by simp [initTablesClob] at h ⊢; tauto)
  have hmemT : ∀ a, t.getMem a = s1.getMem a := fun a => MachineState.getMem_setPC
  refine ⟨t, Steps.of_eq ((st0.trans st1).trans st2) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.getReg .x1 &&& ~~~1#64 = _; rw [hregs1' .x1 (by decide)]
  · intro j hj
    unfold MachineState.getByte
    have hal : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hbo : byteOffset (ADDR_CCAP + BitVec.ofNat 64 j) = j := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hal, hbo, hmemT, hfr1 _ (Or.inl (by decide)), hmem0, if_pos rfl]
    exact ccap_vals j hj
  · intro l hl
    have hA : ∀ m < 16, ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * m) =
        BitVec.ofNat 64 (0x2c00 + 8 * (16 * l + m)) := by
      intro m hm
      rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
    have hv : ∀ m < 16, t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * m)) =
        htInitDword (16 * l + m + 1) := by
      intro m hm
      rw [hA m hm, hmemT, hw1 _ (by omega) (by omega)]
    have h0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = htInitDword (16 * l + 1) := by
      have := hv 0 (by omega); simpa using this
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := htInit_vals l hl
    exact ⟨h0.trans v0, (hv 1 (by omega)).trans v1, (hv 2 (by omega)).trans v2, (hv 3 (by omega)).trans v3,
      (hv 4 (by omega)).trans v4, (hv 5 (by omega)).trans v5, (hv 6 (by omega)).trans v6,
      (hv 7 (by omega)).trans v7, (hv 8 (by omega)).trans v8, (hv 9 (by omega)).trans v9,
      (hv 10 (by omega)).trans v10, (hv 11 (by omega)).trans v11, (hv 12 (by omega)).trans v12,
      (hv 13 (by omega)).trans v13, (hv 14 (by omega)).trans v14, (hv 15 (by omega)).trans v15⟩
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregs1' r hr
  · intro a ha
    have h1 : a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat := ha (0x1320, 0x1328) (by simp [initTablesMem])
    have h2 : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    rw [hmemT, hfr1 a (by omega), hmem0, if_neg]
    intro h; rw [h] at h1; revert h1; decide


/-! ### `Nat.testBit` helpers (shared with `CodebookHelpers` / `SigMem`) -/

theorem testBit_add_mul_two_pow {a b k i : Nat} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  rw [← nat_lor_eq_add_of_shift ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : i < k
  · rw [if_pos hik, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [if_neg hik, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_or]

theorem testBit_of_lt_two_pow {x k i : Nat} (hx : x < 2 ^ k) (hi : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

end ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
