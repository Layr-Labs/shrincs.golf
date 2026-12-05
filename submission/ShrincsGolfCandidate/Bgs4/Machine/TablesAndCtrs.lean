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

/-! ### `init_tables` (`31` insns): copy the `352`-byte image tail to `ADDR_CCAP` / `ADDR_HT_PARAMS` -/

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
def initTablesClob : List Reg := [.x5, .x6, .x7, .x28, .x29]

/-- Memory ranges modified by `init_tables`: `ADDR_CCAP[0..8)` and `ADDR_HT_PARAMS[0..512)`. -/
def initTablesMem : List (Nat × Nat) := [(0x1320, 0x1328), (0x2c00, 0x2e00)]

/-- Index of the image dword that ends up in field `k` of layer `l`: layers `1` / `3` take fields
    `0, 8, 9, 10, 13` from the patch dwords `33..37` / `38..42`, everything else comes from the base image of
    layer `0` (dwords `1..16`) or `2` (dwords `17..32`). -/
def htIdx (l k : Nat) : Nat :=
  if l % 2 = 1 ∧ (k = 0 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 13) then
    33 + 5 * (l / 2) + (if k = 0 then 0 else if k = 13 then 4 else k - 7)
  else 1 + 16 * (l / 2) + k

private theorem htInit_vals : ∀ l < 4,
    htInitDword (htIdx l 0) = BitVec.ofNat 64 (htHeight l) ∧
    htInitDword (htIdx l 1) = BitVec.ofNat 64 (htL l) ∧
    htInitDword (htIdx l 2) = BitVec.ofNat 64 (htW l) ∧
    htInitDword (htIdx l 3) = BitVec.ofNat 64 (htV l) ∧
    htInitDword (htIdx l 4) = BitVec.ofNat 64 (N_HTX l) ∧
    htInitDword (htIdx l 5) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    htInitDword (htIdx l 6) = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    htInitDword (htIdx l 7) = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    htInitDword (htIdx l 8) = BitVec.ofNat 64 (htMaxCtr l) ∧
    htInitDword (htIdx l 9) = BitVec.ofNat 64 (13 + htOthBase l) ∧
    htInitDword (htIdx l 10) = BitVec.ofNat 64 (htN l) ∧
    htInitDword (htIdx l 11) = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    htInitDword (htIdx l 12) = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    htInitDword (htIdx l 13) = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    htInitDword (htIdx l 14) = BitVec.ofNat 64 (htCarryT l) ∧
    htInitDword (htIdx l 15) = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
  decide +kernel

private theorem ccap_vals : ∀ j < 7, extractByte (htInitDword 43) j = BitVec.ofNat 8 (bgsCap j) := by
  decide +kernel

/-- Image dword `j`: `SEL_BASE + 1808 + 8 j`. -/
private abbrev srcA (j : Nat) : Word := SEL_BASE + BitVec.ofNat 64 (1808 + 8 * j)

/-- Dword `j` of the image tail is `htInitDword j`. -/
private theorem htInit_load {s : MachineState} (tab : SelTableAt s) (j : Nat) (hj : j < 44) :
    s.getMem (srcA j) = htInitDword j := by
  have hal : (SEL_BASE + BitVec.ofNat 64 1808).toNat % 8 = 0 := by
    rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega
  have h := getMem_of_getByte (n := 352) s (SEL_BASE + BitVec.ofNat 64 1808)
    (BitVec.ofNat (8 * 352) htInitPacked) hal (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega)
    ?_ j (by omega)
  · rw [BitVec.add_assoc, bv_ofNat_add] at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [htInitDword, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 64
    · have h' : 64 * j + b < 8 * 352 := by omega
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
    · have h' : 8 * i + b < 8 * 352 := by omega
      simp only [hb, decide_true, Bool.true_and, h']
    · simp [hb]

private theorem srcA_toNat (j : Nat) (hj : j < 44) : (srcA j).toNat = SEL_LO + 1808 + 8 * j := by
  rw [sel_addr_toNat _ (by omega)]; omega

private theorem srcA_add (j o : Nat) : srcA j + BitVec.ofNat 64 (8 * o) = srcA (j + o) := by
  simp only [srcA, BitVec.add_assoc, bv_ofNat_add]; congr 2; omega

private theorem srcA_valid (j : Nat) (hj : j < 44) : accessValid (srcA j) 8 = true := by
  apply accessValid_of_nat
  · rw [srcA_toNat j hj]; unfold SEL_LO MEMORY_BYTES; omega
  · rw [srcA_toNat j hj]; unfold SEL_LO; omega

private theorem tab_toNat (n : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; omega

private theorem tab_valid (n : Nat) (h1 : n + 8 ≤ 0x3000) (h2 : n % 8 = 0) :
    accessValid (BitVec.ofNat 64 n) 8 = true := by
  apply accessValid_of_nat
  · rw [tab_toNat n (by omega)]; unfold MEMORY_BYTES; omega
  · rw [tab_toNat n (by omega)]; omega

private theorem ofNat_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e; have := congrArg BitVec.toNat e; rw [tab_toNat a ha, tab_toNat b hb] at this; exact h this

private theorem srcA_ne (j n : Nat) (hj : j < 44) (hn : n < 0x3000) : srcA j ≠ BitVec.ofNat 64 n := by
  intro e; have := congrArg BitVec.toNat e; rw [srcA_toNat j hj, tab_toNat n (by omega)] at this
  unfold SEL_LO at this; omega

private theorem selNe {a : Word} (ha : SEL_LO ≤ a.toNat) (n : Nat) (hn : n < 0x3000) : a ≠ BitVec.ofNat 64 n := by
  intro e; rw [e, tab_toNat n (by omega)] at ha; unfold SEL_LO at ha; omega

private theorem toNatNe {a : Word} (n : Nat) (hn : n < 2 ^ 64) (h : a.toNat ≠ n) : a ≠ BitVec.ofNat 64 n := by
  intro e; rw [e, tab_toNat n hn] at h; exact h rfl

private theorem w8 : (8#64 : Word) = BitVec.ofNat 64 (8 * 1) := rfl

private theorem itLen : initTablesCode.length = 31 := rfl

private def itOff (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

private def itFrag (i n : Nat) : List (BitVec 32) := (initTablesCode.drop i).take n

shrincs_block itSymPre := symRun {} (itFrag 0 7) 0x1000#64 8
shrincs_block itSymBody := symRun {} (itFrag 7 7) 0x1000#64 8
shrincs_block itSymHalf := symRun {} (itFrag 14 2) 0x1000#64 3
shrincs_block itSymRew := symRun {} (itFrag 16 1) 0x1000#64 2
shrincs_block itSymPatch := symRun { noAlias := true } (itFrag 17 13) 0x1000#64 14

private theorem itSub {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i n : Nat) (h : i + n ≤ 31) : CodeAt image (itOff base i) (itFrag i n) :=
  CodeAt.sub hcode i n (by rw [itLen]; omega)

private theorem itReloc (base : Word) (i : Nat) (d : Word) :
    (0x1000#64 + d) + (itOff base i - 0x1000#64) = base + (BitVec.ofNat 64 (4 * i) + d) :=
  bv_reloc_pc base _ d

private theorem and127 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, tab_toNat n hn, show (127#64 : Word).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, tab_toNat _ (by omega)]

/-- The dual-store loop `[7..14)`: `k` iterations left after `i` done (source dwords `m0 + 1 + j`, destinations
    `B + 8 j` and `B + 128 + 8 j`). -/
private theorem it_inner {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (m0 B : Nat) (hB : B % 128 = 0) (hB1 : 0x2c00 ≤ B)
    (hB2 : B + 256 ≤ 0x2e00) (hm : m0 + 16 ≤ 42) :
    ∀ (k i : Nat) (s : MachineState), 0 < k → i + k = 16 →
      s.pc = itOff base 7 →
      s.getReg .x5 = srcA (m0 + i) →
      s.getReg .x7 = BitVec.ofNat 64 (B + 8 * i) →
      SelTableAt s →
      ∃ t : MachineState,
        Steps image s (7 * k) (7 * k) t ∧
        t.pc = itOff base 14 ∧
        t.getReg .x5 = srcA (m0 + 16) ∧
        t.getReg .x7 = BitVec.ofNat 64 (B + 128) ∧
        (∀ j, i ≤ j → j < 16 → t.getMem (BitVec.ofNat 64 (B + 8 * j)) = htInitDword (m0 + j + 1) ∧
          t.getMem (BitVec.ofNat 64 (B + 128 + 8 * j)) = htInitDword (m0 + j + 1)) ∧
        RegsPreserved [.x5, .x6, .x7, .x29] s t ∧
        (∀ a : Word, (a.toNat < B + 8 * i ∨ B + 256 ≤ a.toNat ∨ (B + 128 ≤ a.toNat ∧ a.toNat < B + 128 + 8 * i)) →
          t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero => intro i s hk; omega
  | succ k ih =>
    intro i s _ hik hpc hx5 hx7 htab
    have hsub := itSub hcode 7 7 (by omega)
    have hobl : itSymBody.res.obligs s := by
      simp only [Result.obligs, itSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, hx7]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add]
        exact tab_valid _ (by omega) (by omega)
      · rw [BitVec.add_zero]; exact tab_valid _ (by omega) (by omega)
      · rw [w8, srcA_add]; exact srcA_valid _ (by omega)
    have st1 := symRun_reloc itSymBody rfl hsub s hpc hobl
    set s1 := itSymBody.res.st.toState s (itSymBody.res.pc.eval s + (itOff base 7 - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7, .x29] s s1 := SymState.regsPreserved (st := itSymBody.res.st) rfl s _
    have h5 : s1.getReg .x5 = srcA (m0 + (i + 1)) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx5]
      rw [w8, srcA_add, Nat.add_assoc]
    have h7 : s1.getReg .x7 = BitVec.ofNat 64 (B + 8 * (i + 1)) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [w8, bv_ofNat_add]; congr 1
    have hv : s.getMem (srcA (m0 + i) + 8#64) = htInitDword (m0 + i + 1) := by
      rw [w8, srcA_add]; exact htInit_load htab _ (by omega)
    have hmem1 : ∀ a, s1.getMem a =
        if a = BitVec.ofNat 64 (B + 128 + 8 * i) then htInitDword (m0 + i + 1)
        else if a = BitVec.ofNat 64 (B + 8 * i) then htInitDword (m0 + i + 1) else s.getMem a := by
      intro a
      simp only [s1, SymState.toState_getMem, itSymBody.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx5,
        BitVec.add_zero, hv]
      rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add,
        show B + 8 * i + 128 = B + 128 + 8 * i by omega]
    have hframe1 : ∀ a : Word, a ≠ BitVec.ofNat 64 (B + 128 + 8 * i) → a ≠ BitVec.ofNat 64 (B + 8 * i) →
        s1.getMem a = s.getMem a := by
      intro a h1 h2; rw [hmem1, if_neg h1, if_neg h2]
    have htab1 : SelTableAt s1 := htab.of_getMem_eq fun a ha => hframe1 a
      (by intro e; rw [e, tab_toNat _ (by omega)] at ha; unfold SEL_LO at ha; omega)
      (by intro e; rw [e, tab_toNat _ (by omega)] at ha; unfold SEL_LO at ha; omega)
    have hne : (BitVec.ofNat 64 (B + 8 * i) + 8#64 &&& 127#64 != 0#64) = decide (0 < k) := by
      rw [w8, bv_ofNat_add, and127 _ (by omega)]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        rw [tab_toNat _ (by omega)] at this; simp at this; omega
      · simp only [hk0, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [tab_toNat _ (by omega)]; simp; omega
    have hpc1 : s1.pc = if 0 < k then itOff base 7 else itOff base 14 := by
      simp only [s1, SymState.toState_pc, itSymBody.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hne]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, ↓reduceIte]
        exact (itReloc base 7 0#64).trans (by simp [itOff])
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine (itReloc base 7 0x1c#64).trans ?_
        simp only [itOff, bv_ofNat_add]
    have hw1a : s1.getMem (BitVec.ofNat 64 (B + 8 * i)) = htInitDword (m0 + i + 1) := by
      rw [hmem1, if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
    have hw1b : s1.getMem (BitVec.ofNat 64 (B + 128 + 8 * i)) = htInitDword (m0 + i + 1) := by
      rw [hmem1, if_pos rfl]
    by_cases hk0 : 0 < k
    · rw [if_pos hk0] at hpc1
      obtain ⟨t, hstT, hpcT, h5T, h7T, hwT, hregsT, hfrT⟩ := ih (i + 1) s1 hk0 (by omega) hpc1 h5 h7 htab1
      refine ⟨t, Steps.of_eq (st1.trans hstT) (by simp [itSymBody.res]; omega) (by simp [itSymBody.res]; omega),
        hpcT, h5T, h7T, ?_, hregs1.trans hregsT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hij hj
        by_cases hji : j = i
        · subst hji
          exact ⟨by rw [hfrT _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), hw1a],
            by rw [hfrT _ (Or.inr (Or.inr ⟨by rw [tab_toNat _ (by omega)]; omega, by rw [tab_toNat _ (by omega)]; omega⟩)), hw1b]⟩
        · exact hwT j (by omega) hj
      · intro a ha
        rw [hfrT a (by omega)]
        apply hframe1 a
        · intro e; rw [e, tab_toNat _ (by omega)] at ha; omega
        · intro e; rw [e, tab_toNat _ (by omega)] at ha; omega
    · rw [if_neg hk0] at hpc1
      have hk : k = 0 := by omega
      subst hk
      have hi : i = 15 := by omega
      subst hi
      refine ⟨s1, Steps.of_eq st1 rfl rfl, hpc1, by rw [h5], by rw [h7], ?_, hregs1, ?_⟩
      · intro j hij hj
        have : j = 15 := by omega
        subst this; exact ⟨hw1a, hw1b⟩
      · intro a ha
        apply hframe1 a
        · intro e; rw [e, tab_toNat _ (by omega)] at ha; omega
        · intro e; rw [e, tab_toNat _ (by omega)] at ha; omega

/-- The patch block `[17..30)`: five fields of the layer at `C` from image dwords `m + 1 .. m + 5`. -/
private theorem it_patch {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (m C : Nat) (hm : m + 6 ≤ 44) (hC : 0x2c00 ≤ C)
    (hC2 : C + 112 ≤ 0x2e00) (hC8 : C % 8 = 0) (s : MachineState)
    (hpc : s.pc = itOff base 17) (hx5 : s.getReg .x5 = srcA m) (hx7 : s.getReg .x7 = BitVec.ofNat 64 C)
    (hx28 : s.getReg .x28 = 0x2e00#64) (htab : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = (if C + 256 < 0x2e00 then itOff base 17 else itOff base 30) ∧
      t.getReg .x5 = srcA (m + 5) ∧
      t.getReg .x7 = BitVec.ofNat 64 (C + 256) ∧
      t.getMem (BitVec.ofNat 64 C) = htInitDword (m + 1) ∧
      t.getMem (BitVec.ofNat 64 (C + 64)) = htInitDword (m + 2) ∧
      t.getMem (BitVec.ofNat 64 (C + 72)) = htInitDword (m + 3) ∧
      t.getMem (BitVec.ofNat 64 (C + 80)) = htInitDword (m + 4) ∧
      t.getMem (BitVec.ofNat 64 (C + 104)) = htInitDword (m + 5) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 C → a ≠ BitVec.ofNat 64 (C + 64) → a ≠ BitVec.ofNat 64 (C + 72) →
        a ≠ BitVec.ofNat 64 (C + 80) → a ≠ BitVec.ofNat 64 (C + 104) → t.getMem a = s.getMem a) := by
  have hsub := itSub hcode 17 13 (by omega)
  have e8 : ∀ o : Nat, srcA m + BitVec.ofNat 64 (8 * o) = srcA (m + o) := fun o => srcA_add m o
  have eC : ∀ o : Nat, BitVec.ofNat 64 C + BitVec.ofNat 64 o = BitVec.ofNat 64 (C + o) := fun o => bv_ofNat_add _ _
  have r8 : (8#64 : Word) = BitVec.ofNat 64 (8 * 1) := rfl
  have r16 : (16#64 : Word) = BitVec.ofNat 64 (8 * 2) := rfl
  have r24 : (24#64 : Word) = BitVec.ofNat 64 (8 * 3) := rfl
  have r32 : (32#64 : Word) = BitVec.ofNat 64 (8 * 4) := rfl
  have r40 : (40#64 : Word) = BitVec.ofNat 64 (8 * 5) := rfl
  have q64 : (64#64 : Word) = BitVec.ofNat 64 64 := rfl
  have q72 : (72#64 : Word) = BitVec.ofNat 64 72 := rfl
  have q80 : (80#64 : Word) = BitVec.ofNat 64 80 := rfl
  have q104 : (104#64 : Word) = BitVec.ofNat 64 104 := rfl
  have q0 : (0#64 : Word) = BitVec.ofNat 64 0 := rfl
  have q256 : (256#64 : Word) = BitVec.ofNat 64 256 := rfl
  have hobl : itSymPatch.res.obligs s := by
    simp only [Result.obligs, itSymPatch.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, hx7,
      r8, r16, r24, r32, r40, q64, q72, q80, q104, q0, e8, eC]
    refine ⟨tab_valid _ (by omega) (by omega), ?_, ?_, ?_, ?_, srcA_valid _ (by omega), tab_valid _ (by omega) (by omega),
      ?_, ?_, ?_, srcA_valid _ (by omega), tab_valid _ (by omega) (by omega),
      ?_, ?_, srcA_valid _ (by omega), tab_valid _ (by omega) (by omega),
      ?_, srcA_valid _ (by omega), tab_valid _ (by omega) (by omega), srcA_valid _ (by omega)⟩ <;>
    exact srcA_ne _ _ (by omega) (by omega)
  have st1 := symRun_reloc itSymPatch rfl hsub s hpc hobl
  set t := itSymPatch.res.st.toState s (itSymPatch.res.pc.eval s + (itOff base 17 - 0x1000#64))
  have hregs : RegsPreserved [.x5, .x6, .x7] s t := SymState.regsPreserved (st := itSymPatch.res.st) rfl s _
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (C + 104) then s.getMem (srcA (m + 5)) else
      if a = BitVec.ofNat 64 (C + 80) then s.getMem (srcA (m + 4)) else
      if a = BitVec.ofNat 64 (C + 72) then s.getMem (srcA (m + 3)) else
      if a = BitVec.ofNat 64 (C + 64) then s.getMem (srcA (m + 2)) else
      if a = BitVec.ofNat 64 (C + 0) then s.getMem (srcA (m + 1)) else s.getMem a := by
    intro a
    simp only [t, SymState.toState_getMem, itSymPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx5,
      r8, r16, r24, r32, r40, q64, q72, q80, q104, q0, e8, eC]
  have hl : ∀ o, 1 ≤ o → o ≤ 5 → s.getMem (srcA (m + o)) = htInitDword (m + o) :=
    fun o _ _ => htInit_load htab _ (by omega)
  refine ⟨t, Steps.of_eq st1 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hregs, ?_⟩
  · simp only [t, SymState.toState_pc, itSymPatch.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx28, q256, eC]
    have hlt : BitVec.ult (BitVec.ofNat 64 (C + 256)) 0x2e00#64 = decide (C + 256 < 0x2e00) := by
      rw [BitVec.ult, tab_toNat _ (by omega)]; rfl
    rw [hlt]
    by_cases hc : C + 256 < 0x2e00
    · simp only [hc, decide_true, ↓reduceIte]
      exact (itReloc base 17 0#64).trans (by simp [itOff])
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine (itReloc base 17 0x34#64).trans ?_
      simp only [itOff, bv_ofNat_add]
  · simp only [t, SymState.toState_getReg, itSymPatch.res, RegFile.get, E.eval, BinOp.eval, hx5, r40, e8]
  · simp only [t, SymState.toState_getReg, itSymPatch.res, RegFile.get, E.eval, BinOp.eval, hx7, q256, eC]
  · rw [hmem, if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)),
      if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)),
      if_pos (by rw [Nat.add_zero]), hl 1 (by omega) (by omega)]
  · rw [hmem, if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)),
      if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_pos rfl, hl 2 (by omega) (by omega)]
  · rw [hmem, if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)),
      if_pos rfl, hl 3 (by omega) (by omega)]
  · rw [hmem, if_neg (ofNat_ne _ _ (by omega) (by omega) (by omega)), if_pos rfl, hl 4 (by omega) (by omega)]
  · rw [hmem, if_pos rfl, hl 5 (by omega) (by omega)]
  · intro a h0 h64 h72 h80 h104
    rw [hmem, if_neg h104, if_neg h80, if_neg h72, if_neg h64, if_neg (by rw [Nat.add_zero]; exact h0)]

/-- Two straight-line pieces: `[14..16)` (next half / exit) and `[16]` (rewind to layer 1). -/
private theorem it_half {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (B : Nat) (hB : B + 256 ≤ 0x2e00) (s : MachineState)
    (hpc : s.pc = itOff base 14) (hx7 : s.getReg .x7 = BitVec.ofNat 64 (B + 128))
    (hx28 : s.getReg .x28 = 0x2e00#64) :
    ∃ t : MachineState, Steps image s 2 2 t ∧
      t.pc = (if B + 256 = 0x2e00 then itOff base 16 else itOff base 7) ∧
      t.getReg .x7 = BitVec.ofNat 64 (B + 256) ∧ RegsPreserved [.x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have st1 := symRun_reloc itSymHalf rfl (itSub hcode 14 2 (by omega)) s hpc trivial
  set t := itSymHalf.res.st.toState s (itSymHalf.res.pc.eval s + (itOff base 14 - 0x1000#64))
  have h7 : t.getReg .x7 = BitVec.ofNat 64 (B + 256) := by
    simp only [t, SymState.toState_getReg, itSymHalf.res, RegFile.get, E.eval, BinOp.eval, hx7]
    rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add]
  refine ⟨t, Steps.of_eq st1 rfl rfl, ?_, h7, SymState.regsPreserved (st := itSymHalf.res.st) rfl s _,
    SymState.memEq_of_nil (st := itSymHalf.res.st) rfl s _⟩
  simp only [t, SymState.toState_pc, itSymHalf.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx28]
  rw [show (128#64 : Word) = BitVec.ofNat 64 128 from rfl, bv_ofNat_add, show B + 128 + 128 = B + 256 by omega]
  by_cases hc : B + 256 = 0x2e00
  · rw [hc]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine (itReloc base 14 8#64).trans ?_
    simp only [itOff, bv_ofNat_add]
  · have hne : (BitVec.ofNat 64 (B + 256) != 0x2e00#64) = true := by
      rw [bne_iff_ne]; exact ofNat_ne _ _ (by omega) (by omega) hc
    simp only [hne, hc, ↓reduceIte]
    refine (itReloc base 14 0xffffffffffffffe4#64).trans ?_
    simp only [itOff]
    exact congrArg (base + ·) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **`init_tables` specification** (shared between `sign` and `verify`): copies the `352`-byte tail of the
    data segment (`SEL_BASE + 1808`, `sp = SEL_BASE`) to `ADDR_CCAP` (one dword) and `ADDR_HT_PARAMS[0..512)`
    (layers `0`/`2` stored twice, then five fields of layers `1`/`3` patched) in `263` steps / `263` cycles. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) (hsp : s.getReg .x2 = SEL_BASE) (htab : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 263 263 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsub : CodeAt image base (itFrag 0 7) := by
    simpa [itOff] using itSub hcode 0 7 (by omega)
  have hobl : itSymPre.res.obligs s := by
    simp only [Result.obligs, itSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact srcA_valid 43 (by omega)
  have st0 := symRun_reloc itSymPre rfl hsub s hpc hobl
  set s0 := itSymPre.res.st.toState s (itSymPre.res.pc.eval s + (base - 0x1000#64))
  have hregs0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved (st := itSymPre.res.st) rfl s _
  have hpc0 : s0.pc = itOff base 7 := by
    simp only [s0, SymState.toState_pc, itSymPre.res, E.eval]
    have := bv_reloc_pc base 0#64 28#64
    simp only [BitVec.add_zero, BitVec.zero_add] at this
    exact this
  have h5 : s0.getReg .x5 = srcA (0 + 0) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have h7 : s0.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 8 * 0) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have h28 : s0.getReg .x28 = 0x2e00#64 := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have hmem0 : ∀ a, s0.getMem a = if a = ADDR_CCAP then htInitDword 43 else s.getMem a := by
    intro a
    simp only [s0, SymState.toState_getMem, itSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp]
    split
    · rename_i h
      rw [if_pos (by rw [h]; rfl)]
      exact htInit_load htab 43 (by omega)
    · rename_i h
      rw [if_neg (by intro h'; exact h (by rw [h']; rfl))]
  have htab0 : SelTableAt s0 := htab.of_getMem_eq fun a ha => by
    rw [hmem0, if_neg]; intro h; rw [h] at ha; revert ha; unfold SEL_LO; decide
  -- first half: layers 0 / 1 from dwords 1..16
  obtain ⟨s1, st1, hpc1, h5_1, h7_1, hw1, hr1, hf1⟩ :=
    it_inner hcode 0 0x2c00 (by decide) (by decide) (by decide) (by decide) 16 0 s0 (by omega) rfl hpc0 h5 h7 htab0
  have h28_1 : s1.getReg .x28 = 0x2e00#64 := (hr1 .x28 (by decide)).trans h28
  obtain ⟨s2, st2, hpc2, h7_2, hr2, hm2⟩ := it_half hcode 0x2c00 (by decide) s1 hpc1 h7_1 h28_1
  rw [if_neg (by decide)] at hpc2
  have htab1 : SelTableAt s1 := htab0.of_getMem_eq fun a ha => hf1 a (Or.inr (Or.inl (by unfold SEL_LO at ha; omega)))
  have htab2 : SelTableAt s2 := htab1.of_getMem_eq fun a _ => hm2 a
  -- second half: layers 2 / 3 from dwords 17..32
  obtain ⟨s3, st3, hpc3, h5_3, h7_3, hw3, hr3, hf3⟩ :=
    it_inner hcode 16 0x2d00 (by decide) (by decide) (by decide) (by decide) 16 0 s2 (by omega) rfl hpc2
      ((hr2 .x5 (by decide)).trans h5_1) h7_2 htab2
  have h28_3 : s3.getReg .x28 = 0x2e00#64 :=
    (hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans h28_1)
  obtain ⟨s4, st4, hpc4, h7_4, hr4, hm4⟩ := it_half hcode 0x2d00 (by decide) s3 hpc3 h7_3 h28_3
  rw [if_pos (by decide)] at hpc4
  have htab3 : SelTableAt s3 := htab2.of_getMem_eq fun a ha => hf3 a (Or.inr (Or.inl (by unfold SEL_LO at ha; omega)))
  have htab4 : SelTableAt s4 := htab3.of_getMem_eq fun a _ => hm4 a
  -- rewind `t2` to layer 1
  have st5 := symRun_reloc itSymRew rfl (itSub hcode 16 1 (by omega)) s4 hpc4 trivial
  set s5 := itSymRew.res.st.toState s4 (itSymRew.res.pc.eval s4 + (itOff base 16 - 0x1000#64))
  have hpc5 : s5.pc = itOff base 17 := by
    simp only [s5, SymState.toState_pc, itSymRew.res, E.eval]
    refine (itReloc base 16 4#64).trans ?_
    simp only [itOff, bv_ofNat_add]
  have hr5 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (st := itSymRew.res.st) rfl s4 _
  have hm5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil (st := itSymRew.res.st) rfl s4 _
  have h7_5 : s5.getReg .x7 = BitVec.ofNat 64 0x2c80 := by
    simp only [s5, SymState.toState_getReg, itSymRew.res, RegFile.get, E.eval, BinOp.eval, h7_4]; rfl
  have h5_5 : s5.getReg .x5 = srcA 32 :=
    (hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans h5_3)
  have h28_5 : s5.getReg .x28 = 0x2e00#64 :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans h28_3)
  have htab5 : SelTableAt s5 := htab4.of_getMem_eq fun a _ => hm5 a
  -- patch layer 1 (dwords 33..37), then layer 3 (dwords 38..42)
  obtain ⟨s6, st6, hpc6, h5_6, h7_6, p10, p164, p172, p180, p1104, hr6, hf6⟩ :=
    it_patch hcode 32 0x2c80 (by omega) (by omega) (by omega) (by omega) s5 hpc5 h5_5 h7_5 h28_5 htab5
  rw [if_pos (by decide)] at hpc6
  have htab6 : SelTableAt s6 := htab5.of_getMem_eq fun a ha => hf6 a
    (selNe ha _ (by omega)) (selNe ha _ (by omega)) (selNe ha _ (by omega))
    (selNe ha _ (by omega)) (selNe ha _ (by omega))
  obtain ⟨s7, st7, hpc7, h5_7, h7_7, p30, p364, p372, p380, p3104, hr7, hf7⟩ :=
    it_patch hcode 37 0x2d80 (by omega) (by omega) (by omega) (by omega) s6 hpc6 h5_6 h7_6
      ((hr6 .x28 (by decide)).trans h28_5) htab6
  rw [if_neg (by decide)] at hpc7
  have hret_code : initTablesCode[30]? = some 0x00008067#32 := rfl
  have st8 := Steps.of_ret hcode 30 hret_code s7 hpc7
  set t := s7.setPC (s7.getReg .x1 &&& ~~~1#64)
  have hregsT : RegsPreserved initTablesClob s s7 := by
    have c1 : ∀ r ∈ [Reg.x5, .x6, .x7, .x29], r ∈ initTablesClob := by decide
    have c2 : ∀ r ∈ [Reg.x7], r ∈ initTablesClob := by decide
    have c3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ initTablesClob := by decide
    have cc : ∀ r ∈ initTablesClob, r ∈ initTablesClob := fun _ h => h
    exact ((((((hregs0.trans hr1 cc c1).trans hr2 cc c2).trans hr3 cc c1).trans hr4 cc c2).trans hr5 cc c2).trans
      hr6 cc c3).trans hr7 cc c3
  have hmemT : ∀ a, t.getMem a = s7.getMem a := fun a => MachineState.getMem_setPC
  -- a generic frame for addresses below `0x2c80` / outside the patched slots
  have hout : ∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) → t.getMem a = s0.getMem a := by
    intro a ha
    rw [hmemT, hf7 a (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega))
      (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega)),
      hf6 a (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega))
      (toNatNe _ (by omega) (by omega)) (toNatNe _ (by omega) (by omega)),
      hm5, hm4, hf3 a (by omega), hm2, hf1 a (by omega)]
  refine ⟨t, Steps.of_eq ((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6).trans st7).trans st8)
    (by simp [itSymPre.res, itSymRew.res]) (by simp [itSymPre.res, itSymRew.res]), ?_, ?_, ?_, ?_, ?_⟩
  · change s7.getReg .x1 &&& ~~~1#64 = _; rw [hregsT .x1 (by decide)]
  · intro j hj
    unfold MachineState.getByte
    have hal : alignToDword (ADDR_CCAP + BitVec.ofNat 64 j) = ADDR_CCAP := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hbo : byteOffset (ADDR_CCAP + BitVec.ofNat 64 j) = j := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hal, hbo, hout _ (Or.inl (by decide)), hmem0, if_pos rfl]
    exact ccap_vals j hj
  · -- per-layer slot values
    have hpat : ∀ m, ¬ (m = 0 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 13) → m < 16 → ∀ C : Nat,
        C + 8 * m ≠ C ∧ C + 8 * m ≠ C + 64 ∧ C + 8 * m ≠ C + 72 ∧ C + 8 * m ≠ C + 80 ∧ C + 8 * m ≠ C + 104 := by
      intro m hm _ C; omega
    have v0 : ∀ m < 16, t.getMem (BitVec.ofNat 64 (0x2c00 + 8 * m)) = htInitDword (htIdx 0 m) := by
      intro m hm
      rw [hmemT, hf7 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)),
        hf6 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)),
        hm5, hm4, hf3 _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), hm2, (hw1 m (by omega) hm).1]
      congr 1; unfold htIdx; split <;> omega
    have v2 : ∀ m < 16, t.getMem (BitVec.ofNat 64 (0x2d00 + 8 * m)) = htInitDword (htIdx 2 m) := by
      intro m hm
      rw [hmemT, hf7 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)),
        hf6 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)),
        hm5, hm4, (hw3 m (by omega) hm).1]
      congr 1; unfold htIdx; split <;> omega
    have v1 : ∀ m < 16, t.getMem (BitVec.ofNat 64 (0x2c80 + 8 * m)) = htInitDword (htIdx 1 m) := by
      intro m hm
      rw [hmemT, hf7 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
        (ofNat_ne _ _ (by omega) (by omega) (by omega))]
      by_cases hp : m = 0 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 13
      · rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact p10
        · exact p164
        · exact p172
        · exact p180
        · exact p1104
      · obtain ⟨n0, n64, n72, n80, n104⟩ := hpat m hp hm 0x2c80
        rw [hf6 _ (ofNat_ne _ _ (by omega) (by omega) n0) (ofNat_ne _ _ (by omega) (by omega) n64)
          (ofNat_ne _ _ (by omega) (by omega) n72) (ofNat_ne _ _ (by omega) (by omega) n80)
          (ofNat_ne _ _ (by omega) (by omega) n104),
          hm5, hm4, hf3 _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), hm2]
        have := (hw1 m (by omega) hm).2
        rw [show 0x2c00 + 128 + 8 * m = 0x2c80 + 8 * m by omega] at this
        rw [this]; congr 1; unfold htIdx; rw [if_neg (by omega)]; omega
    have v3 : ∀ m < 16, t.getMem (BitVec.ofNat 64 (0x2d80 + 8 * m)) = htInitDword (htIdx 3 m) := by
      intro m hm
      rw [hmemT]
      by_cases hp : m = 0 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 13
      · rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact p30
        · exact p364
        · exact p372
        · exact p380
        · exact p3104
      · obtain ⟨n0, n64, n72, n80, n104⟩ := hpat m hp hm 0x2d80
        rw [hf7 _ (ofNat_ne _ _ (by omega) (by omega) n0) (ofNat_ne _ _ (by omega) (by omega) n64)
          (ofNat_ne _ _ (by omega) (by omega) n72) (ofNat_ne _ _ (by omega) (by omega) n80)
          (ofNat_ne _ _ (by omega) (by omega) n104),
          hf6 _ (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
          (ofNat_ne _ _ (by omega) (by omega) (by omega)) (ofNat_ne _ _ (by omega) (by omega) (by omega))
          (ofNat_ne _ _ (by omega) (by omega) (by omega)),
          hm5, hm4]
        have := (hw3 m (by omega) hm).2
        rw [show 0x2d00 + 128 + 8 * m = 0x2d80 + 8 * m by omega] at this
        rw [this]; congr 1; unfold htIdx; rw [if_neg (by omega)]; omega
    have hv : ∀ l < 4, ∀ m < 16, t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * m)) =
        htInitDword (htIdx l m) := by
      intro l hl m hm
      rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [show 0x2c00 + 128 * 0 + 8 * m = 0x2c00 + 8 * m by omega]; exact v0 m hm
      · rw [show 0x2c00 + 128 * 1 + 8 * m = 0x2c80 + 8 * m by omega]; exact v1 m hm
      · rw [show 0x2c00 + 128 * 2 + 8 * m = 0x2d00 + 8 * m by omega]; exact v2 m hm
      · rw [show 0x2c00 + 128 * 3 + 8 * m = 0x2d80 + 8 * m by omega]; exact v3 m hm
    intro l hl
    have h0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = htInitDword (htIdx l 0) := by
      have := hv l hl 0 (by omega); simpa using this
    obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15⟩ := htInit_vals l hl
    exact ⟨h0.trans u0, (hv l hl 1 (by omega)).trans u1, (hv l hl 2 (by omega)).trans u2,
      (hv l hl 3 (by omega)).trans u3, (hv l hl 4 (by omega)).trans u4, (hv l hl 5 (by omega)).trans u5,
      (hv l hl 6 (by omega)).trans u6, (hv l hl 7 (by omega)).trans u7, (hv l hl 8 (by omega)).trans u8,
      (hv l hl 9 (by omega)).trans u9, (hv l hl 10 (by omega)).trans u10, (hv l hl 11 (by omega)).trans u11,
      (hv l hl 12 (by omega)).trans u12, (hv l hl 13 (by omega)).trans u13, (hv l hl 14 (by omega)).trans u14,
      (hv l hl 15 (by omega)).trans u15⟩
  · intro r hr; dsimp only [t]; rw [MachineState.getReg_setPC]; exact hregsT r hr
  · intro a ha
    have h1 : a.toNat < 0x1320 ∨ 0x1328 ≤ a.toNat := ha (0x1320, 0x1328) (by simp [initTablesMem])
    have h2 : a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat := ha (0x2c00, 0x2e00) (by simp [initTablesMem])
    rw [hout a h2, hmem0, if_neg]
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
