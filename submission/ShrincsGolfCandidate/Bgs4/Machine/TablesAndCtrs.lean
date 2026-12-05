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

/-! ### `init_tables` (`43` insns): expand the `224`-byte image tail to `ADDR_CCAP` / `ADDR_HT_PARAMS` -/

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

/-- `lw` of the low / high half of image dword `j`. -/
private abbrev wLo (j : Nat) : Word := UnOp.eval (UnOp.ld LoadKind.w 0) (htInitDword j)
private abbrev wHi (j : Nat) : Word := UnOp.eval (UnOp.ld LoadKind.w 4) (htInitDword j)

/-- The value `init_tables` leaves in field `k` of layer `l` (`h = l / 2`): fields `4, 5` are the `N_HTX` dwords
    `17 + 5 h`, `18 + 5 h`, field `6` is `(18 + 5 h) >>> 8`; layer `2 h + 1` takes fields `0, 8, 9, 10, 13` from
    the 32-bit halves of dwords `19..21 + 5 h`; all other fields are the 32-bit halves of dwords `1 + 8 h + k / 2`. -/
def htVal (l k : Nat) : Word :=
  if k = 4 then htInitDword (17 + 5 * (l / 2))
  else if k = 5 then htInitDword (18 + 5 * (l / 2))
  else if k = 6 then BinOp.eval .srl (htInitDword (18 + 5 * (l / 2))) 8#64
  else if l % 2 = 1 ∧ k = 0 then wLo (19 + 5 * (l / 2))
  else if l % 2 = 1 ∧ k = 8 then wHi (19 + 5 * (l / 2))
  else if l % 2 = 1 ∧ k = 9 then wLo (20 + 5 * (l / 2))
  else if l % 2 = 1 ∧ k = 10 then wHi (20 + 5 * (l / 2))
  else if l % 2 = 1 ∧ k = 13 then wLo (21 + 5 * (l / 2))
  else if k % 2 = 0 then wLo (1 + 8 * (l / 2) + k / 2) else wHi (1 + 8 * (l / 2) + k / 2)

private theorem htInit_vals : ∀ l < 4,
    htVal l 0 = BitVec.ofNat 64 (htHeight l) ∧
    htVal l 1 = BitVec.ofNat 64 (htL l) ∧
    htVal l 2 = BitVec.ofNat 64 (htW l) ∧
    htVal l 3 = BitVec.ofNat 64 (htV l) ∧
    htVal l 4 = BitVec.ofNat 64 (N_HTX l) ∧
    htVal l 5 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    htVal l 6 = BitVec.ofNat 64 (N_HTX l / 2 ^ 72) ∧
    htVal l 7 = BitVec.ofNat 64 (WOTS_HIT_K * htCarryT l) ∧
    htVal l 8 = BitVec.ofNat 64 (htMaxCtr l) ∧
    htVal l 9 = BitVec.ofNat 64 (13 + htOthBase l) ∧
    htVal l 10 = BitVec.ofNat 64 (htN l) ∧
    htVal l 11 = BitVec.ofNat 64 (htCarrySqRadix l) ∧
    htVal l 12 = BitVec.ofNat 64 (htCarryMaxQ l) ∧
    htVal l 13 = BitVec.ofNat 64 (141 + htAuthBase l) ∧
    htVal l 14 = BitVec.ofNat 64 (htCarryT l) ∧
    htVal l 15 = BitVec.ofNat 64 (htCarryRawBits l - 64) := by
  decide +kernel

private theorem ccap_vals : ∀ j < 7, extractByte (htInitDword 27) j = BitVec.ofNat 8 (bgsCap j) := by
  decide +kernel

/-- Byte `o` of the data segment. -/
private abbrev selA (o : Nat) : Word := SEL_BASE + BitVec.ofNat 64 o

private theorem selA_toNat (o : Nat) (ho : o < 2032) : (selA o).toNat = SEL_LO + o := sel_addr_toNat o ho

private theorem selA_add (o d : Nat) : selA o + BitVec.ofNat 64 d = selA (o + d) := by
  simp only [selA, BitVec.add_assoc, bv_ofNat_add]

private theorem selA_valid (o w : Nat) (h : o + w ≤ 2032) (hw : o % w = 0) (hw8 : w = 4 ∨ w = 8) :
    accessValid (selA o) w = true := by
  apply accessValid_of_nat
  · rw [selA_toNat o (by omega)]; unfold SEL_LO MEMORY_BYTES; omega
  · rw [selA_toNat o (by omega)]; unfold SEL_LO; rcases hw8 with rfl | rfl <;> omega

/-- Dword `j` of the image tail is `htInitDword j`. -/
private theorem htInit_load {s : MachineState} (tab : SelTableAt s) (j : Nat) (hj : j < 28) :
    s.getMem (selA (1808 + 8 * j)) = htInitDword j := by
  have hal : (SEL_BASE + BitVec.ofNat 64 1808).toNat % 8 = 0 := by
    rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega
  have h := getMem_of_getByte (n := 224) s (SEL_BASE + BitVec.ofNat 64 1808)
    (BitVec.ofNat (8 * 224) htInitPacked) hal (by rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega)
    ?_ j (by omega)
  · rw [BitVec.add_assoc, bv_ofNat_add] at h
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [htInitDword, BitVec.extractLsb', BitVec.toNat_ofNat]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < 64
    · have h' : 64 * j + b < 8 * 224 := by omega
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
    · have h' : 8 * i + b < 8 * 224 := by omega
      simp only [hb, decide_true, Bool.true_and, h']
    · simp [hb]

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

private theorem selA_ne (o n : Nat) (ho : o < 2032) (hn : n < 0x3000) : selA o ≠ BitVec.ofNat 64 n := by
  intro e; have := congrArg BitVec.toNat e; rw [selA_toNat o ho, tab_toNat n (by omega)] at this
  unfold SEL_LO at this; omega

private theorem selNe {a : Word} (ha : SEL_LO ≤ a.toNat) (n : Nat) (hn : n < 0x3000) : a ≠ BitVec.ofNat 64 n := by
  intro e; rw [e, tab_toNat n (by omega)] at ha; unfold SEL_LO at ha; omega

private theorem toNatNe {a : Word} (n : Nat) (hn : n < 2 ^ 64) (h : a.toNat ≠ n) : a ≠ BitVec.ofNat 64 n := by
  intro e; rw [e, tab_toNat n hn] at h; exact h rfl

private theorem ofNat_negOff (n d : Nat) (hd : d ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ 64 - d) = BitVec.ofNat 64 (n - d) := bv_ofNat_add_neg_nat hd hn

private theorem itLen : initTablesCode.length = 43 := rfl

private def itOff (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

private def itFrag (i n : Nat) : List (BitVec 32) := (initTablesCode.drop i).take n

shrincs_block itSymPre := symRun {} (itFrag 0 7) 0x1000#64 8
shrincs_block itSymBody := symRun { noAlias := true } (itFrag 7 10) 0x1000#64 11
shrincs_block itSymHalf := symRun {} (itFrag 17 2) 0x1000#64 3
shrincs_block itSymRew := symRun {} (itFrag 19 1) 0x1000#64 2
shrincs_block itSymPatch := symRun { noAlias := true } (itFrag 20 22) 0x1000#64 23

private theorem itSub {image : Image} {base : Word} (hcode : CodeAt image base initTablesCode)
    (i n : Nat) (h : i + n ≤ 43) : CodeAt image (itOff base i) (itFrag i n) :=
  CodeAt.sub hcode i n (by rw [itLen]; omega)

private theorem itReloc (base : Word) (i : Nat) (d : Word) :
    (0x1000#64 + d) + (itOff base i - 0x1000#64) = base + (BitVec.ofNat 64 (4 * i) + d) :=
  bv_reloc_pc base _ d

private theorem and127 (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 127#64 = BitVec.ofNat 64 (n % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, tab_toNat n hn, show (127#64 : Word).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, tab_toNat _ (by omega)]

private theorem lit (n : Nat) : (BitVec.ofNat 64 n : Word) = BitVec.ofNat 64 n := rfl

/-- The unrolled dual-store loop `[7..17)`: `k` iterations left after `i` done (source dword `m0 + 1 + j` gives
    fields `2 j`, `2 j + 1` of the layer at `B` and of the one at `B + 128`). -/
private theorem it_inner {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (m0 B : Nat) (hB : B % 128 = 0) (hB1 : 0x2c00 ≤ B)
    (hB2 : B + 256 ≤ 0x2e00) (hm : m0 + 8 ≤ 16) :
    ∀ (k i : Nat) (s : MachineState), 0 < k → i + k = 8 →
      s.pc = itOff base 7 →
      s.getReg .x5 = selA (1808 + 8 * (m0 + i)) →
      s.getReg .x7 = BitVec.ofNat 64 (B + 16 * i) →
      SelTableAt s →
      ∃ t : MachineState,
        Steps image s (10 * k) (10 * k) t ∧
        t.pc = itOff base 17 ∧
        t.getReg .x5 = selA (1808 + 8 * (m0 + 8)) ∧
        t.getReg .x7 = BitVec.ofNat 64 (B + 128) ∧
        (∀ j, i ≤ j → j < 8 →
          t.getMem (BitVec.ofNat 64 (B + 16 * j)) = wLo (m0 + j + 1) ∧
          t.getMem (BitVec.ofNat 64 (B + 16 * j + 8)) = wHi (m0 + j + 1) ∧
          t.getMem (BitVec.ofNat 64 (B + 128 + 16 * j)) = wLo (m0 + j + 1) ∧
          t.getMem (BitVec.ofNat 64 (B + 128 + 16 * j + 8)) = wHi (m0 + j + 1)) ∧
        RegsPreserved [.x5, .x6, .x7, .x29] s t ∧
        (∀ a : Word, (a.toNat < B + 16 * i ∨ B + 256 ≤ a.toNat ∨
            (B + 128 ≤ a.toNat ∧ a.toNat < B + 128 + 16 * i)) → t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero => intro i s hk; omega
  | succ k ih =>
    intro i s _ hik hpc hx5 hx7 htab
    have hsub := itSub hcode 7 10 (by omega)
    have e8 : selA (1808 + 8 * (m0 + i)) + 8#64 = selA (1808 + 8 * (m0 + i + 1)) := by
      rw [lit 8, selA_add]; congr 1
    have e12 : selA (1808 + 8 * (m0 + i)) + 12#64 = selA (1808 + 8 * (m0 + i + 1) + 4) := by
      rw [lit 12, selA_add]; congr 1
    have f0 : BitVec.ofNat 64 (B + 16 * i) + 0#64 = BitVec.ofNat 64 (B + 16 * i) := BitVec.add_zero _
    have f8 : BitVec.ofNat 64 (B + 16 * i) + 8#64 = BitVec.ofNat 64 (B + 16 * i + 8) := by
      rw [lit 8, bv_ofNat_add]
    have f128 : BitVec.ofNat 64 (B + 16 * i) + 128#64 = BitVec.ofNat 64 (B + 128 + 16 * i) := by
      rw [lit 128, bv_ofNat_add]; congr 1; omega
    have f136 : BitVec.ofNat 64 (B + 16 * i) + 136#64 = BitVec.ofNat 64 (B + 128 + 16 * i + 8) := by
      rw [lit 136, bv_ofNat_add]; congr 1; omega
    have hobl : itSymBody.res.obligs s := by
      simp only [Result.obligs, itSymBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, hx7,
        e8, e12, f0, f8, f128, f136]
      refine ⟨tab_valid _ (by omega) (by omega), tab_valid _ (by omega) (by omega),
        selA_ne _ _ (by omega) (by omega), selA_ne _ _ (by omega) (by omega),
        selA_valid _ _ (by omega) (by omega) (by decide), tab_valid _ (by omega) (by omega),
        tab_valid _ (by omega) (by omega), ?_, selA_valid _ _ (by omega) (by omega) (by decide)⟩
      rw [selA_toNat _ (by omega)]; unfold SEL_LO; omega
    have st1 := symRun_reloc itSymBody rfl hsub s hpc hobl
    set s1 := itSymBody.res.st.toState s (itSymBody.res.pc.eval s + (itOff base 7 - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7, .x29] s s1 :=
      SymState.regsPreserved (st := itSymBody.res.st) rfl s _
    have h5 : s1.getReg .x5 = selA (1808 + 8 * (m0 + (i + 1))) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx5, e8]
      rw [Nat.add_assoc]
    have h7 : s1.getReg .x7 = BitVec.ofNat 64 (B + 16 * (i + 1)) := by
      simp only [s1, SymState.toState_getReg, itSymBody.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [lit 16, bv_ofNat_add]; congr 1
    have hv : s.getMem (selA (1808 + 8 * (m0 + i + 1))) = htInitDword (m0 + i + 1) :=
      htInit_load htab _ (by omega)
    have hmem1 : ∀ a, s1.getMem a =
        if a = BitVec.ofNat 64 (B + 128 + 16 * i + 8) then wHi (m0 + i + 1)
        else if a = BitVec.ofNat 64 (B + 16 * i + 8) then wHi (m0 + i + 1)
        else if a = BitVec.ofNat 64 (B + 128 + 16 * i) then wLo (m0 + i + 1)
        else if a = BitVec.ofNat 64 (B + 16 * i) then wLo (m0 + i + 1) else s.getMem a := by
      intro a
      simp only [s1, SymState.toState_getMem, itSymBody.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx5,
        e8, f0, f8, f128, f136, hv]
    have hne : ∀ x y : Nat, x < 0x3000 → y < 0x3000 → x ≠ y → BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y :=
      fun x y hx hy h => ofNat_ne x y (by omega) (by omega) h
    have hframe1 : ∀ a : Word, (a.toNat < B + 16 * i ∨ B + 16 * i + 16 ≤ a.toNat) →
        (a.toNat < B + 128 + 16 * i ∨ B + 128 + 16 * i + 16 ≤ a.toNat) → s1.getMem a = s.getMem a := by
      intro a h1 h2
      rw [hmem1, if_neg (toNatNe _ (by omega) (by omega)), if_neg (toNatNe _ (by omega) (by omega)),
        if_neg (toNatNe _ (by omega) (by omega)), if_neg (toNatNe _ (by omega) (by omega))]
    have htab1 : SelTableAt s1 := htab.of_getMem_eq fun a ha => hframe1 a
      (Or.inr (by unfold SEL_LO at ha; omega)) (Or.inr (by unfold SEL_LO at ha; omega))
    have hw1 : s1.getMem (BitVec.ofNat 64 (B + 16 * i)) = wLo (m0 + i + 1) ∧
        s1.getMem (BitVec.ofNat 64 (B + 16 * i + 8)) = wHi (m0 + i + 1) ∧
        s1.getMem (BitVec.ofNat 64 (B + 128 + 16 * i)) = wLo (m0 + i + 1) ∧
        s1.getMem (BitVec.ofNat 64 (B + 128 + 16 * i + 8)) = wHi (m0 + i + 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hmem1, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
          if_neg (hne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [hmem1, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [hmem1, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
          if_pos rfl]
      · rw [hmem1, if_pos rfl]
    have hbr : (BitVec.ofNat 64 (B + 16 * i) + 16#64 &&& 127#64 != 0#64) = decide (0 < k) := by
      rw [lit 16, bv_ofNat_add, and127 _ (by omega)]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        rw [tab_toNat _ (by omega)] at this; simp at this; omega
      · simp only [hk0, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [tab_toNat _ (by omega)]; simp; omega
    have hpc1 : s1.pc = if 0 < k then itOff base 7 else itOff base 17 := by
      simp only [s1, SymState.toState_pc, itSymBody.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hbr]
      by_cases hk0 : 0 < k
      · simp only [hk0, decide_true, ↓reduceIte]
        exact (itReloc base 7 0#64).trans (by simp [itOff])
      · simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine (itReloc base 7 0x28#64).trans ?_
        simp only [itOff, bv_ofNat_add]
    by_cases hk0 : 0 < k
    · rw [if_pos hk0] at hpc1
      obtain ⟨t, hstT, hpcT, h5T, h7T, hwT, hregsT, hfrT⟩ := ih (i + 1) s1 hk0 (by omega) hpc1 h5 h7 htab1
      refine ⟨t, Steps.of_eq (st1.trans hstT) (by simp [itSymBody.res]; omega) (by simp [itSymBody.res]; omega),
        hpcT, h5T, h7T, ?_, hregs1.trans hregsT (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hij hj
        by_cases hji : j = i
        · subst hji
          obtain ⟨w1, w2, w3, w4⟩ := hw1
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hfrT _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), w1]
          · rw [hfrT _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), w2]
          · rw [hfrT _ (Or.inr (Or.inr ⟨by rw [tab_toNat _ (by omega)]; omega,
              by rw [tab_toNat _ (by omega)]; omega⟩)), w3]
          · rw [hfrT _ (Or.inr (Or.inr ⟨by rw [tab_toNat _ (by omega)]; omega,
              by rw [tab_toNat _ (by omega)]; omega⟩)), w4]
        · exact hwT j (by omega) hj
      · intro a ha
        rw [hfrT a (by omega)]
        exact hframe1 a (by omega) (by omega)
    · rw [if_neg hk0] at hpc1
      have hk : k = 0 := by omega
      subst hk
      have hi : i = 7 := by omega
      subst hi
      refine ⟨s1, Steps.of_eq st1 rfl rfl, hpc1, by rw [h5], by rw [h7], ?_, hregs1, ?_⟩
      · intro j hij hj
        have : j = 7 := by omega
        subst this; exact hw1
      · intro a ha
        exact hframe1 a (by omega) (by omega)

/-- The patch block `[20..42)` for the layer pair at `Eb` (even layer) / `Eb + 128` (odd layer), source dwords
    `m + 1 .. m + 5`. -/
private theorem it_patch {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (m Eb : Nat) (hm : m + 6 ≤ 28) (hE : 0x2c00 ≤ Eb)
    (hE2 : Eb + 256 ≤ 0x2e00) (hE8 : Eb % 8 = 0) (s : MachineState)
    (hpc : s.pc = itOff base 20) (hx5 : s.getReg .x5 = selA (1808 + 8 * m))
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (Eb + 128))
    (hx28 : s.getReg .x28 = 0x2e00#64) (htab : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 22 22 t ∧
      t.pc = (if Eb + 384 < 0x2e00 then itOff base 20 else itOff base 42) ∧
      t.getReg .x5 = selA (1808 + 8 * (m + 5)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (Eb + 384) ∧
      (∀ l, l = Eb ∨ l = Eb + 128 →
        t.getMem (BitVec.ofNat 64 (l + 8 * 4)) = htInitDword (m + 1) ∧
        t.getMem (BitVec.ofNat 64 (l + 8 * 5)) = htInitDword (m + 2) ∧
        t.getMem (BitVec.ofNat 64 (l + 8 * 6)) = BinOp.eval .srl (htInitDword (m + 2)) 8#64) ∧
      t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * 0)) = wLo (m + 3) ∧
      t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * 8)) = wHi (m + 3) ∧
      t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * 9)) = wLo (m + 4) ∧
      t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * 10)) = wHi (m + 4) ∧
      t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * 13)) = wLo (m + 5) ∧
      RegsPreserved [.x5, .x6, .x7] s t ∧
      (∀ a : Word, (a.toNat < Eb ∨ Eb + 256 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      (∀ k, k < 16 → k ≠ 4 → k ≠ 5 → k ≠ 6 →
        t.getMem (BitVec.ofNat 64 (Eb + 8 * k)) = s.getMem (BitVec.ofNat 64 (Eb + 8 * k))) ∧
      (∀ k, k < 16 → k ≠ 0 → k ≠ 4 → k ≠ 5 → k ≠ 6 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 13 →
        t.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * k)) = s.getMem (BitVec.ofNat 64 (Eb + 128 + 8 * k))) := by
  have hsub := itSub hcode 20 22 (by omega)
  have e : ∀ o : Nat, selA (1808 + 8 * m) + BitVec.ofNat 64 o = selA (1808 + 8 * m + o) :=
    fun o => selA_add _ _
  have c : ∀ o : Nat, BitVec.ofNat 64 (Eb + 128) + BitVec.ofNat 64 o = BitVec.ofNat 64 (Eb + 128 + o) :=
    fun o => bv_ofNat_add _ _
  have n96 : BitVec.ofNat 64 (Eb + 128) + 18446744073709551520#64 = BitVec.ofNat 64 (Eb + 32) := by
    rw [show (18446744073709551520#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 96) from rfl,
      ofNat_negOff _ _ (by omega) (by omega)]; exact congrArg _ (by omega)
  have n88 : BitVec.ofNat 64 (Eb + 128) + 18446744073709551528#64 = BitVec.ofNat 64 (Eb + 40) := by
    rw [show (18446744073709551528#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 88) from rfl,
      ofNat_negOff _ _ (by omega) (by omega)]; exact congrArg _ (by omega)
  have n80 : BitVec.ofNat 64 (Eb + 128) + 18446744073709551536#64 = BitVec.ofNat 64 (Eb + 48) := by
    rw [show (18446744073709551536#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 80) from rfl,
      ofNat_negOff _ _ (by omega) (by omega)]; exact congrArg _ (by omega)
  have hobl : itSymPatch.res.obligs s := by
    simp only [Result.obligs, itSymPatch.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx5, hx7]
    simp only [n96, n88, n80]
    simp only [e, c]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact tab_valid _ (by omega) (by omega)
      | exact selA_ne _ _ (by omega) (by omega)
      | exact selA_valid _ _ (by omega) (by omega) (by decide)
      | (rw [selA_toNat _ (by omega)]; unfold SEL_LO; omega)
  have st1 := symRun_reloc itSymPatch rfl hsub s hpc hobl
  set t := itSymPatch.res.st.toState s (itSymPatch.res.pc.eval s + (itOff base 20 - 0x1000#64))
  have hregs : RegsPreserved [.x5, .x6, .x7] s t := SymState.regsPreserved (st := itSymPatch.res.st) rfl s _
  have hl : ∀ o, 1 ≤ o → o ≤ 5 → s.getMem (selA (1808 + 8 * m + 8 * o)) = htInitDword (m + o) := by
    intro o _ _
    rw [show 1808 + 8 * m + 8 * o = 1808 + 8 * (m + o) by omega]; exact htInit_load htab _ (by omega)
  have hmem : ∀ a, t.getMem a =
      if a = BitVec.ofNat 64 (Eb + 128 + 104) then wLo (m + 5) else
      if a = BitVec.ofNat 64 (Eb + 128 + 80) then wHi (m + 4) else
      if a = BitVec.ofNat 64 (Eb + 128 + 72) then wLo (m + 4) else
      if a = BitVec.ofNat 64 (Eb + 128 + 64) then wHi (m + 3) else
      if a = BitVec.ofNat 64 (Eb + 128 + 0) then wLo (m + 3) else
      if a = BitVec.ofNat 64 (Eb + 128 + 48) then BinOp.eval .srl (htInitDword (m + 2)) 8#64 else
      if a = BitVec.ofNat 64 (Eb + 48) then BinOp.eval .srl (htInitDword (m + 2)) 8#64 else
      if a = BitVec.ofNat 64 (Eb + 128 + 40) then htInitDword (m + 2) else
      if a = BitVec.ofNat 64 (Eb + 40) then htInitDword (m + 2) else
      if a = BitVec.ofNat 64 (Eb + 128 + 32) then htInitDword (m + 1) else
      if a = BitVec.ofNat 64 (Eb + 32) then htInitDword (m + 1) else s.getMem a := by
    intro a
    have l8 := hl 1 (by omega) (by omega)
    have l16 := hl 2 (by omega) (by omega)
    have l24 := hl 3 (by omega) (by omega)
    have l32 := hl 4 (by omega) (by omega)
    have l40 := hl 5 (by omega) (by omega)
    simp only [Nat.mul_one] at l8
    simp only [show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl, show 8 * 4 = 32 from rfl,
      show 8 * 5 = 40 from rfl] at l16 l24 l32 l40
    simp only [t, SymState.toState_getMem, itSymPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, hx7, hx5]
    simp only [n96, n88, n80]
    simp only [e, c]
    simp only [l8, l16, l24, l32, l40, Nat.add_zero]
  have hne : ∀ x y : Nat, x < 0x3000 → y < 0x3000 → x ≠ y → BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y :=
    fun x y hx hy h => ofNat_ne x y (by omega) (by omega) h
  refine ⟨t, Steps.of_eq st1 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hregs, ?_, ?_, ?_⟩
  · simp only [t, SymState.toState_pc, itSymPatch.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx28, lit]
    rw [bv_ofNat_add]
    have hlt : BitVec.ult (BitVec.ofNat 64 (Eb + 128 + 256)) 0x2e00#64 = decide (Eb + 384 < 0x2e00) := by
      rw [BitVec.ult, tab_toNat _ (by omega)]; simp only [show Eb + 128 + 256 = Eb + 384 by omega]; rfl
    rw [hlt]
    by_cases hc : Eb + 384 < 0x2e00
    · simp only [hc, decide_true, ↓reduceIte]
      exact (itReloc base 20 0#64).trans (by simp [itOff])
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine (itReloc base 20 0x58#64).trans ?_
      simp only [itOff, bv_ofNat_add]
  · simp only [t, SymState.toState_getReg, itSymPatch.res, RegFile.get, E.eval, BinOp.eval, hx5, lit, e]
    congr 1
  · simp only [t, SymState.toState_getReg, itSymPatch.res, RegFile.get, E.eval, BinOp.eval, hx7, lit]
    rw [bv_ofNat_add]
  · intro l hl
    rcases hl with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
    · refine ⟨?_, ?_, ?_⟩
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
      · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
        rw [if_pos (by congr 1)]
  · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
    rw [if_pos (by congr 1)]
  · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
    rw [if_pos (by congr 1)]
  · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
    rw [if_pos (by congr 1)]
  · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
    rw [if_pos (by congr 1)]
  · rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
    rw [if_pos (by congr 1)]
  · intro a ha
    rw [hmem]; repeat rw [if_neg (toNatNe _ (by omega) (by omega))]
  · intro k hk h4 h5 h6
    rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]
  · intro k hk h0 h4 h5 h6 h8 h9 h10 h13
    rw [hmem]; repeat rw [if_neg (hne _ _ (by omega) (by omega) (by omega))]

/-- `[17..19)`: next half / exit. -/
private theorem it_half {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode) (B : Nat) (hB : B + 256 ≤ 0x2e00) (s : MachineState)
    (hpc : s.pc = itOff base 17) (hx7 : s.getReg .x7 = BitVec.ofNat 64 (B + 128))
    (hx28 : s.getReg .x28 = 0x2e00#64) :
    ∃ t : MachineState, Steps image s 2 2 t ∧
      t.pc = (if B + 256 = 0x2e00 then itOff base 19 else itOff base 7) ∧
      t.getReg .x7 = BitVec.ofNat 64 (B + 256) ∧ RegsPreserved [.x7] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have st1 := symRun_reloc itSymHalf rfl (itSub hcode 17 2 (by omega)) s hpc trivial
  set t := itSymHalf.res.st.toState s (itSymHalf.res.pc.eval s + (itOff base 17 - 0x1000#64))
  have h7 : t.getReg .x7 = BitVec.ofNat 64 (B + 256) := by
    simp only [t, SymState.toState_getReg, itSymHalf.res, RegFile.get, E.eval, BinOp.eval, hx7]
    rw [lit 128, bv_ofNat_add]
  refine ⟨t, Steps.of_eq st1 rfl rfl, ?_, h7, SymState.regsPreserved (st := itSymHalf.res.st) rfl s _,
    SymState.memEq_of_nil (st := itSymHalf.res.st) rfl s _⟩
  simp only [t, SymState.toState_pc, itSymHalf.res, E.eval, BinOp.eval, CmpOp.eval, hx7, hx28]
  rw [lit 128, bv_ofNat_add, show B + 128 + 128 = B + 256 by omega]
  by_cases hc : B + 256 = 0x2e00
  · rw [hc]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine (itReloc base 17 8#64).trans ?_
    simp only [itOff, bv_ofNat_add]
  · have hne : (BitVec.ofNat 64 (B + 256) != 0x2e00#64) = true := by
      rw [bne_iff_ne]; exact ofNat_ne _ _ (by omega) (by omega) hc
    simp only [hne, hc, ↓reduceIte]
    refine (itReloc base 17 0xffffffffffffffd8#64).trans ?_
    simp only [itOff]
    exact congrArg (base + ·) (by decide)

private theorem htVal_lo (l k : Nat) (h4 : k ≠ 4) (h5 : k ≠ 5) (h6 : k ≠ 6)
    (hp : l % 2 = 0 ∨ (k ≠ 0 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 13)) (he : k % 2 = 0) :
    htVal l k = wLo (1 + 8 * (l / 2) + k / 2) := by
  unfold htVal; split_ifs <;> first | rfl | omega

private theorem htVal_hi (l k : Nat) (h4 : k ≠ 4) (h5 : k ≠ 5) (h6 : k ≠ 6)
    (hp : l % 2 = 0 ∨ (k ≠ 0 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 13)) (ho : k % 2 = 1) :
    htVal l k = wHi (1 + 8 * (l / 2) + k / 2) := by
  unfold htVal; split_ifs <;> first | rfl | omega

private theorem wLo_congr {a b : Nat} (h : a = b) : wLo a = wLo b := by subst h; rfl
private theorem wHi_congr {a b : Nat} (h : a = b) : wHi a = wHi b := by subst h; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`init_tables` specification** (shared between `sign` and `verify`): expands the `224`-byte tail of the
    data segment (`SEL_BASE + 1808`, `sp = SEL_BASE`) into `ADDR_CCAP` (one dword) and `ADDR_HT_PARAMS[0..512)`
    in `217` steps / `217` cycles. -/
theorem initTables_spec {image : Image} {base : Word}
    (hcode : CodeAt image base initTablesCode)
    (s : MachineState) (hpc : s.pc = base) (hsp : s.getReg .x2 = SEL_BASE) (htab : SelTableAt s) :
    ∃ t : MachineState,
      Steps image s 217 217 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      CCapTableAt t ∧
      HtParamsTableAt t ∧
      RegsPreserved initTablesClob s t ∧
      MemEqOutside initTablesMem s t := by
  have hsub : CodeAt image base (itFrag 0 7) := by
    simpa [itOff] using itSub hcode 0 7 (by omega)
  have hobl : itSymPre.res.obligs s := by
    simp only [Result.obligs, itSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact selA_valid 2024 8 (by omega) (by omega) (by decide)
  have st0 := symRun_reloc itSymPre rfl hsub s hpc hobl
  set s0 := itSymPre.res.st.toState s (itSymPre.res.pc.eval s + (base - 0x1000#64))
  have hregs0 : RegsPreserved initTablesClob s s0 := SymState.regsPreserved (st := itSymPre.res.st) rfl s _
  have hpc0 : s0.pc = itOff base 7 := by
    simp only [s0, SymState.toState_pc, itSymPre.res, E.eval]
    have := bv_reloc_pc base 0#64 28#64
    simp only [BitVec.add_zero, BitVec.zero_add] at this
    exact this
  have h5 : s0.getReg .x5 = selA (1808 + 8 * (0 + 0)) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have h7 : s0.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 16 * 0) := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have h28 : s0.getReg .x28 = 0x2e00#64 := by
    simp only [s0, SymState.toState_getReg, itSymPre.res, RegFile.get, E.eval, BinOp.eval]
  have hmem0 : ∀ a, s0.getMem a = if a = ADDR_CCAP then htInitDword 27 else s.getMem a := by
    intro a
    simp only [s0, SymState.toState_getMem, itSymPre.res, memEval, Addr.eval, E.eval, BinOp.eval, hsp]
    split
    · rename_i h
      rw [if_pos (by rw [h]; rfl)]
      exact htInit_load htab 27 (by omega)
    · rename_i h
      rw [if_neg (by intro h'; exact h (by rw [h']; rfl))]
  have htab0 : SelTableAt s0 := htab.of_getMem_eq fun a ha => by
    rw [hmem0, if_neg]; intro h; rw [h] at ha; revert ha; unfold SEL_LO; decide
  -- phase 1, first pair (layers 0 / 1 from dwords 1..8)
  obtain ⟨s1, st1, hpc1, h5_1, h7_1, hw1, hr1, hf1⟩ :=
    it_inner hcode 0 0x2c00 (by decide) (by decide) (by decide) (by decide) 8 0 s0 (by omega) rfl hpc0 h5 h7 htab0
  have h28_1 : s1.getReg .x28 = 0x2e00#64 := (hr1 .x28 (by decide)).trans h28
  obtain ⟨s2, st2, hpc2, h7_2, hr2, hm2⟩ := it_half hcode 0x2c00 (by decide) s1 hpc1 h7_1 h28_1
  rw [if_neg (by decide)] at hpc2
  have htab1 : SelTableAt s1 := htab0.of_getMem_eq fun a ha => hf1 a (Or.inr (Or.inl (by unfold SEL_LO at ha; omega)))
  have htab2 : SelTableAt s2 := htab1.of_getMem_eq fun a _ => hm2 a
  -- phase 1, second pair (layers 2 / 3 from dwords 9..16)
  obtain ⟨s3, st3, hpc3, h5_3, h7_3, hw3, hr3, hf3⟩ :=
    it_inner hcode 8 0x2d00 (by decide) (by decide) (by decide) (by decide) 8 0 s2 (by omega) rfl hpc2
      (by rw [hr2 .x5 (by decide), h5_1]) h7_2 htab2
  have h28_3 : s3.getReg .x28 = 0x2e00#64 :=
    (hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans h28_1)
  obtain ⟨s4, st4, hpc4, h7_4, hr4, hm4⟩ := it_half hcode 0x2d00 (by decide) s3 hpc3 h7_3 h28_3
  rw [if_pos (by decide)] at hpc4
  have htab3 : SelTableAt s3 := htab2.of_getMem_eq fun a ha => hf3 a (Or.inr (Or.inl (by unfold SEL_LO at ha; omega)))
  have htab4 : SelTableAt s4 := htab3.of_getMem_eq fun a _ => hm4 a
  -- rewind `t2` to layer 1
  have st5 := symRun_reloc itSymRew rfl (itSub hcode 19 1 (by omega)) s4 hpc4 trivial
  set s5 := itSymRew.res.st.toState s4 (itSymRew.res.pc.eval s4 + (itOff base 19 - 0x1000#64))
  have hpc5 : s5.pc = itOff base 20 := by
    simp only [s5, SymState.toState_pc, itSymRew.res, E.eval]
    refine (itReloc base 19 4#64).trans ?_
    simp only [itOff, bv_ofNat_add]
  have hr5 : RegsPreserved [.x7] s4 s5 := SymState.regsPreserved (st := itSymRew.res.st) rfl s4 _
  have hm5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil (st := itSymRew.res.st) rfl s4 _
  have h7_5 : s5.getReg .x7 = BitVec.ofNat 64 (0x2c00 + 128) := by
    simp only [s5, SymState.toState_getReg, itSymRew.res, RegFile.get, E.eval, BinOp.eval, h7_4]; decide
  have h5_5 : s5.getReg .x5 = selA (1808 + 8 * 16) := by
    rw [hr5 .x5 (by decide), hr4 .x5 (by decide), h5_3]
  have h28_5 : s5.getReg .x28 = 0x2e00#64 :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans h28_3)
  have htab5 : SelTableAt s5 := htab4.of_getMem_eq fun a _ => hm5 a
  -- N_HTX dwords + patch of layer 1 (dwords 17..21), then layer 3 (dwords 22..26)
  obtain ⟨s6, st6, hpc6, h5_6, h7_6, qb0, q00, q08, q09, q010, q013, hr6, hfO6, hfE6, hfC6⟩ :=
    it_patch hcode 16 0x2c00 (by omega) (by omega) (by omega) (by omega) s5 hpc5 h5_5 h7_5 h28_5 htab5
  rw [if_pos (by decide)] at hpc6
  have htab6 : SelTableAt s6 := htab5.of_getMem_eq fun a ha => hfO6 a (Or.inr (by unfold SEL_LO at ha; omega))
  obtain ⟨s7, st7, hpc7, h5_7, h7_7, qb1, q10, q18, q19, q110, q113, hr7, hfO7, hfE7, hfC7⟩ :=
    it_patch hcode 21 0x2d00 (by omega) (by omega) (by omega) (by omega) s6 hpc6 h5_6
      (by rw [h7_6]) ((hr6 .x28 (by decide)).trans h28_5) htab6
  rw [if_neg (by decide)] at hpc7
  have hret_code : initTablesCode[42]? = some 0x00008067#32 := rfl
  have st8 := Steps.of_ret hcode 42 hret_code s7 hpc7
  set t := s7.setPC (s7.getReg .x1 &&& ~~~1#64)
  have hregsT : RegsPreserved initTablesClob s s7 := by
    have c1 : ∀ r ∈ [Reg.x5, .x6, .x7, .x29], r ∈ initTablesClob := by decide
    have c2 : ∀ r ∈ [Reg.x7], r ∈ initTablesClob := by decide
    have c3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ initTablesClob := by decide
    have cc : ∀ r ∈ initTablesClob, r ∈ initTablesClob := fun _ h => h
    exact ((((((hregs0.trans hr1 cc c1).trans hr2 cc c2).trans hr3 cc c1).trans hr4 cc c2).trans hr5 cc c2).trans
      hr6 cc c3).trans hr7 cc c3
  have hmemT : ∀ a, t.getMem a = s7.getMem a := fun a => MachineState.getMem_setPC
  have hout : ∀ a : Word, (a.toNat < 0x2c00 ∨ 0x2e00 ≤ a.toNat) → t.getMem a = s0.getMem a := by
    intro a ha
    rw [hmemT, hfO7 a (by omega), hfO6 a (by omega), hm5, hm4, hf3 a (by omega), hm2, hf1 a (by omega)]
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
  · have hpar : ∀ k, k < 16 → ∃ j, j < 8 ∧ (k = 2 * j ∨ k = 2 * j + 1) := fun k hk => ⟨k / 2, by omega, by omega⟩
    have v0 : ∀ k < 16, t.getMem (BitVec.ofNat 64 (0x2c00 + 8 * k)) = htVal 0 k := by
      intro k hk
      by_cases hb : k = 4 ∨ k = 5 ∨ k = 6
      · rw [hmemT, hfO7 _ (by rw [tab_toNat _ (by omega)]; omega)]
        obtain ⟨b4, b5, b6⟩ := qb0 0x2c00 (Or.inl rfl)
        rcases hb with rfl | rfl | rfl
        · exact b4
        · exact b5
        · exact b6
      · rw [hmemT, hfO7 _ (by rw [tab_toNat _ (by omega)]; omega), hfE6 k hk (by omega) (by omega) (by omega),
          hm5, hm4, hf3 _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), hm2]
        obtain ⟨j, hj, rfl | rfl⟩ := hpar k hk
        · rw [show 0x2c00 + 8 * (2 * j) = 0x2c00 + 16 * j by omega, (hw1 j (by omega) hj).1,
            htVal_lo 0 _ (by omega) (by omega) (by omega) (Or.inl rfl) (by omega)]
          exact wLo_congr (by omega)
        · rw [show 0x2c00 + 8 * (2 * j + 1) = 0x2c00 + 16 * j + 8 by omega, (hw1 j (by omega) hj).2.1,
            htVal_hi 0 _ (by omega) (by omega) (by omega) (Or.inl rfl) (by omega)]
          exact wHi_congr (by omega)
    have v2 : ∀ k < 16, t.getMem (BitVec.ofNat 64 (0x2d00 + 8 * k)) = htVal 2 k := by
      intro k hk
      by_cases hb : k = 4 ∨ k = 5 ∨ k = 6
      · rw [hmemT]
        obtain ⟨b4, b5, b6⟩ := qb1 0x2d00 (Or.inl rfl)
        rcases hb with rfl | rfl | rfl
        · exact b4
        · exact b5
        · exact b6
      · rw [hmemT, hfE7 k hk (by omega) (by omega) (by omega), hfO6 _ (by rw [tab_toNat _ (by omega)]; omega),
          hm5, hm4]
        obtain ⟨j, hj, rfl | rfl⟩ := hpar k hk
        · rw [show 0x2d00 + 8 * (2 * j) = 0x2d00 + 16 * j by omega, (hw3 j (by omega) hj).1,
            htVal_lo 2 _ (by omega) (by omega) (by omega) (Or.inl rfl) (by omega)]
          exact wLo_congr (by omega)
        · rw [show 0x2d00 + 8 * (2 * j + 1) = 0x2d00 + 16 * j + 8 by omega, (hw3 j (by omega) hj).2.1,
            htVal_hi 2 _ (by omega) (by omega) (by omega) (Or.inl rfl) (by omega)]
          exact wHi_congr (by omega)
    have v1 : ∀ k < 16, t.getMem (BitVec.ofNat 64 (0x2c00 + 128 + 8 * k)) = htVal 1 k := by
      intro k hk
      rw [hmemT, hfO7 _ (by rw [tab_toNat _ (by omega)]; omega)]
      by_cases hb : k = 4 ∨ k = 5 ∨ k = 6
      · obtain ⟨b4, b5, b6⟩ := qb0 (0x2c00 + 128) (Or.inr rfl)
        rcases hb with rfl | rfl | rfl
        · exact b4
        · exact b5
        · exact b6
      · by_cases hp : k = 0 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 13
        · rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact q00
          · exact q08
          · exact q09
          · exact q010
          · exact q013
        · rw [hfC6 k hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hm5, hm4, hf3 _ (Or.inl (by rw [tab_toNat _ (by omega)]; omega)), hm2]
          obtain ⟨j, hj, rfl | rfl⟩ := hpar k hk
          · rw [show 0x2c00 + 128 + 8 * (2 * j) = 0x2c00 + 128 + 16 * j by omega, (hw1 j (by omega) hj).2.2.1,
              htVal_lo 1 _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)]
            exact wLo_congr (by omega)
          · rw [show 0x2c00 + 128 + 8 * (2 * j + 1) = 0x2c00 + 128 + 16 * j + 8 by omega, (hw1 j (by omega) hj).2.2.2,
              htVal_hi 1 _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)]
            exact wHi_congr (by omega)
    have v3 : ∀ k < 16, t.getMem (BitVec.ofNat 64 (0x2d00 + 128 + 8 * k)) = htVal 3 k := by
      intro k hk
      rw [hmemT]
      by_cases hb : k = 4 ∨ k = 5 ∨ k = 6
      · obtain ⟨b4, b5, b6⟩ := qb1 (0x2d00 + 128) (Or.inr rfl)
        rcases hb with rfl | rfl | rfl
        · exact b4
        · exact b5
        · exact b6
      · by_cases hp : k = 0 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 13
        · rcases hp with rfl | rfl | rfl | rfl | rfl
          · exact q10
          · exact q18
          · exact q19
          · exact q110
          · exact q113
        · rw [hfC7 k hk (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hfO6 _ (by rw [tab_toNat _ (by omega)]; omega), hm5, hm4]
          obtain ⟨j, hj, rfl | rfl⟩ := hpar k hk
          · rw [show 0x2d00 + 128 + 8 * (2 * j) = 0x2d00 + 128 + 16 * j by omega, (hw3 j (by omega) hj).2.2.1,
              htVal_lo 3 _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)]
            exact wLo_congr (by omega)
          · rw [show 0x2d00 + 128 + 8 * (2 * j + 1) = 0x2d00 + 128 + 16 * j + 8 by omega, (hw3 j (by omega) hj).2.2.2,
              htVal_hi 3 _ (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)]
            exact wHi_congr (by omega)
    have hv : ∀ l < 4, ∀ m < 16, t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 (8 * m)) =
        htVal l m := by
      intro l hl m hm
      rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
      have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [show 0x2c00 + 128 * 0 + 8 * m = 0x2c00 + 8 * m by omega]; exact v0 m hm
      · rw [show 0x2c00 + 128 * 1 + 8 * m = 0x2c00 + 128 + 8 * m by omega]; exact v1 m hm
      · rw [show 0x2c00 + 128 * 2 + 8 * m = 0x2d00 + 8 * m by omega]; exact v2 m hm
      · rw [show 0x2c00 + 128 * 3 + 8 * m = 0x2d00 + 128 + 8 * m by omega]; exact v3 m hm
    intro l hl
    have h0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = htVal l 0 := by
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
