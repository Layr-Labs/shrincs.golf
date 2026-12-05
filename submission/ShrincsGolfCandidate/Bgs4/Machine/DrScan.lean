import ShrincsGolfCandidate.Bgs4.Machine.DrFullDefs

/-!
# `dr_full` table-scan loop (`DrScan.lean`)

Words 60..79 of `dr_full` (`dl` .. `jal dl`): one position's digit scan over the count table, mirrored by
`Codebook.drScanDigit`; used by `DrFull.lean`.
Proof: the `drSc*` block lemmas below.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.DrLemmas

set_option maxRecDepth 100000

/-! ### Blocks (words 60..79) -/

shrincs_block drScSymDl0 := symRun {} (drb 60 1) 0x1000#64 2
shrincs_block drScSymDl1 := symRun {} (drb 61 2) 0x1000#64 3
shrincs_block drScSymDl2 := symRun {} (drb 63 1) 0x1000#64 2
shrincs_block drScSymDl3 := symRun {} (drb 64 1) 0x1000#64 2
shrincs_block drScSymLd1 := symRun {} (drb 65 3) 0x1000#64 4
shrincs_block drScSymLd0 := symRun {} (drb 68 2) 0x1000#64 3
shrincs_block drScSymCmp0 := symRun {} (drb 70 1) 0x1000#64 2
shrincs_block drScSymCmp1 := symRun {} (drb 71 1) 0x1000#64 2
shrincs_block drScSymCmp2 := symRun {} (drb 72 1) 0x1000#64 2
shrincs_block drScSymSub := symRun {} (drb 73 7) 0x1000#64 8
shrincs_block drScSymNext := symRun {} (drb 77 3) 0x1000#64 4

theorem drScIndepDl0 : allPcIndep (drb 60 1) = true := rfl
theorem drScIndepDl1 : allPcIndep (drb 61 2) = true := rfl
theorem drScIndepDl2 : allPcIndep (drb 63 1) = true := rfl
theorem drScIndepDl3 : allPcIndep (drb 64 1) = true := rfl
theorem drScIndepLd1 : allPcIndep (drb 65 3) = true := rfl
theorem drScIndepLd0 : allPcIndep (drb 68 2) = true := rfl
theorem drScIndepCmp0 : allPcIndep (drb 70 1) = true := rfl
theorem drScIndepCmp1 : allPcIndep (drb 71 1) = true := rfl
theorem drScIndepCmp2 : allPcIndep (drb 72 1) = true := rfl
theorem drScIndepSub : allPcIndep (drb 73 7) = true := rfl
theorem drScIndepNext : allPcIndep (drb 77 3) = true := rfl

/-! ### Arithmetic and layout helpers -/

theorem drSc_w (l : Nat) (hl : l < 4) : 2 ≤ htW l ∧ htW l < 2 ^ 10 := by
  interval_cases l <;> decide

/-- `d ≤ (drScanDigit …).1`. -/
theorem drSc_mono (l k s b : Nat) : ∀ (f d r : Nat), d ≤ (drScanDigit l k s b f d r).1 := by
  intro f
  induction f with
  | zero => intro d r; simp [drScanDigit]
  | succ f ih =>
    intro d r
    simp only [drScanDigit]
    split_ifs <;> first | exact le_refl d | exact le_trans (Nat.le_succ d) (ih (d + 1) _)

/-- The scan pointer offset of entry `(s', b')` of row `k`, and its range. -/
theorem drSc_off_lt (l : Nat) (hl : l < 4) (k s' b' : Nat) (hk : k < htL l) (hs : s' ≤ htV l) (hb : b' ≤ 1) :
    drCntOff l + drStride l * k + 32 * s' + 16 * b' + 16 ≤ 630672 := by
  unfold drCntOff drStride
  interval_cases l <;> simp only [htL, htV] at hk hs ⊢ <;> norm_num <;> omega

theorem drSc_valid (Y : Nat) (hY : Y + 8 ≤ 630672) (h8 : Y % 8 = 0) :
    accessValid (SEL_BASE + BitVec.ofNat 64 Y) 8 = true := by
  have h := sel_addr_toNat Y (by omega)
  exact accessValid_of_nat _ 8 (by rw [h]; unfold SEL_LO MEMORY_BYTES; omega) (by rw [h]; unfold SEL_LO; omega)

theorem drSc_addr_add (X c : Nat) : SEL_BASE + BitVec.ofNat 64 X + BitVec.ofNat 64 c = SEL_BASE + BitVec.ofNat 64 (X + c) := by
  rw [BitVec.add_assoc, bv_ofNat_add]

theorem drSc_addr_sub (X c : Nat) (hc : c ≤ X) (hX : X < 2 ^ 64) :
    SEL_BASE + BitVec.ofNat 64 X + BitVec.ofNat 64 (2 ^ 64 - c) = SEL_BASE + BitVec.ofNat 64 (X - c) := by
  rw [BitVec.add_assoc, bv_ofNat_add_neg_nat hc hX]

/-- The two dwords of count entry `C[k][s'][b']` of layer `l`. -/
theorem drSc_cnt {st : MachineState} (hsel : SelTableAt st) (l : Nat) (hl : l < 4) (k s' b' : Nat)
    (hk : k < htL l) (hs : s' ≤ htV l) (hb : b' ≤ 1) :
    st.getMem (SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * s' + 16 * b')) =
      BitVec.ofNat 64 (wotsCnt l k s' b' % 2 ^ 64) ∧
    st.getMem (SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * s' + 16 * b' + 8)) =
      BitVec.ofNat 64 (wotsCnt l k s' b' / 2 ^ 64) := by
  have key : ∀ (row : Nat) (e : Nat), e = 4 * s' + 2 * b' →
      BitVec.ofNat 64 (row >>> (64 * e)) = BitVec.ofNat 64 ((row >>> (128 * (2 * s' + b'))) % 2 ^ 128 % 2 ^ 64) ∧
      BitVec.ofNat 64 (row >>> (64 * (e + 1))) = BitVec.ofNat 64 ((row >>> (128 * (2 * s' + b'))) % 2 ^ 128 / 2 ^ 64) := by
    intro row e he
    have h1 : 128 * (2 * s' + b') = 64 * e := by omega
    have h2 : row >>> (64 * (e + 1)) = (row >>> (64 * e)) / 2 ^ 64 := by
      rw [show 64 * (e + 1) = 64 * e + 64 by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
    rw [h1, h2]
    generalize row >>> (64 * e) = Y
    constructor <;> (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
  by_cases hl2 : l < 2
  · have hk' : k < 20 := by interval_cases l <;> simpa [htL] using hk
    have hs' : s' ≤ 524 := by interval_cases l <;> simpa [htV] using hs
    have hoff : drCntOff l + drStride l * k + 32 * s' + 16 * b' = 10960 + 16800 * k + 8 * (4 * s' + 2 * b') := by
      unfold drCntOff drStride; interval_cases l <;> simp [htV] <;> omega
    have hoff8 : drCntOff l + drStride l * k + 32 * s' + 16 * b' + 8 =
        10960 + 16800 * k + 8 * (4 * s' + 2 * b' + 1) := by rw [hoff]; ring
    have hw : wotsCnt l k s' b' = (WotsCntTab.wotsCntRow01 k >>> (128 * (2 * s' + b'))) % 2 ^ 128 := by
      unfold wotsCnt; rw [if_pos hl2]
    obtain ⟨k0, k1⟩ := key (WotsCntTab.wotsCntRow01 k) (4 * s' + 2 * b') rfl
    rw [hoff8, hoff, cnt01_dword hsel k _ hk' (by omega), cnt01_dword hsel k _ hk' (by omega), hw]
    exact ⟨k0, k1⟩
  · have hk' : k < 22 := by interval_cases l <;> simp_all [htL]
    have hs' : s' ≤ 402 := by interval_cases l <;> simp_all [htV]
    have hoff : drCntOff l + drStride l * k + 32 * s' + 16 * b' = 346960 + 12896 * k + 8 * (4 * s' + 2 * b') := by
      unfold drCntOff drStride; interval_cases l <;> simp_all [htV] <;> omega
    have hoff8 : drCntOff l + drStride l * k + 32 * s' + 16 * b' + 8 =
        346960 + 12896 * k + 8 * (4 * s' + 2 * b' + 1) := by rw [hoff]; ring
    have hw : wotsCnt l k s' b' = (WotsCntTab.wotsCntRow23 k >>> (128 * (2 * s' + b'))) % 2 ^ 128 := by
      unfold wotsCnt; rw [if_neg hl2]
    obtain ⟨k0, k1⟩ := key (WotsCntTab.wotsCntRow23 k) (4 * s' + 2 * b') rfl
    rw [hoff8, hoff, cnt23_dword hsel k _ hk' (by omega), cnt23_dword hsel k _ hk' (by omega), hw]
    exact ⟨k0, k1⟩

theorem drSc_cnt_lt (l k s b : Nat) : wotsCnt l k s b < 2 ^ 128 := by
  unfold wotsCnt; exact Nat.mod_lt _ (by norm_num)

/-- Two-limb subtraction. -/
theorem drSc_sub2 {r c : Nat} (hr : r < 2 ^ 128) (hc : c ≤ r) :
    ((r % 2 ^ 64 + (2 ^ 64 - c % 2 ^ 64)) % 2 ^ 64) = (r - c) % 2 ^ 64 ∧
    (((r / 2 ^ 64 + (2 ^ 64 - c / 2 ^ 64)) % 2 ^ 64 + (2 ^ 64 - (if r % 2 ^ 64 < c % 2 ^ 64 then 1 else 0))) % 2 ^ 64)
      = (r - c) / 2 ^ 64 := by
  constructor
  · omega
  · split_ifs <;> omega

theorem drSc_off8 (l k s' b' : Nat) : (drCntOff l + drStride l * k + 32 * s' + 16 * b') % 8 = 0 := by
  unfold drCntOff drStride
  rw [show 32 * (htV l + 1) * k = 32 * ((htV l + 1) * k) by ring]
  split_ifs <;> omega

theorem drScPresLd0 : regFilePreserved [.x5, .x6] drScSymLd0.res.st.regs = true := rfl
theorem drScPresLd1 : regFilePreserved [.x5, .x6] drScSymLd1.res.st.regs = true := rfl
theorem drScPresDl1 : regFilePreserved [.x5] drScSymDl1.res.st.regs = true := rfl
theorem drScPresSub : regFilePreserved [.x6, .x7, .x13, .x14, .x28] drScSymSub.res.st.regs = true := rfl
theorem drScPresNext : regFilePreserved [.x7, .x28] drScSymNext.res.st.regs = true := rfl

/-! ### Block lemmas -/

/-- Words 68..69 (`dnorm`): `t0:t1 ← C[k][s'][b']`. -/
theorem drSc_ld0 {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4)
    (k s' b' : Nat) (hk : k < htL l) (hs : s' ≤ htV l) (hb : b' ≤ 1) (u : MachineState)
    (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 68))
    (h7 : u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * s' + 16 * b'))
    (hsel : SelTableAt u) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 70) ∧
      t.getReg .x5 = BitVec.ofNat 64 (wotsCnt l k s' b' % 2 ^ 64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (wotsCnt l k s' b' / 2 ^ 64) ∧
      RegsPreserved [.x5, .x6] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hXlt := drSc_off_lt l hl k s' b' hk hs hb
  have hX8 := drSc_off8 l k s' b'
  obtain ⟨hc0, hc1⟩ := drSc_cnt hsel l hl k s' b' hk hs hb
  have hobl : drScSymLd0.res.obligs u := by
    simp only [Result.obligs, drScSymLd0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
      drSc_addr_add, drSc_addr_add]
    exact ⟨drSc_valid _ (by omega) (by omega), drSc_valid _ (by omega) (by omega)⟩
  have hst := symRun_reloc drScSymLd0 drScIndepLd0 (CodeAt.sub hcode 68 2 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved drScPresLd0 u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, drScSymLd0.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drScSymLd0.res, RegFile.get, E.eval, h7]; exact hc0
  · simp only [SymState.toState_getReg, drScSymLd0.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, drSc_addr_add]; exact hc1

/-- Words 65..67 (`d = w - 2`, `b = 1`): `t0:t1 ← C[k][s'][0]` (at `t2 - 16`), `j dcmp`. -/
theorem drSc_ld1 {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4)
    (k s' : Nat) (hk : k < htL l) (hs : s' ≤ htV l) (u : MachineState)
    (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 65))
    (h7 : u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * s' + 16 * 1))
    (hsel : SelTableAt u) :
    ∃ t, Steps image u 3 3 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 70) ∧
      t.getReg .x5 = BitVec.ofNat 64 (wotsCnt l k s' 0 % 2 ^ 64) ∧
      t.getReg .x6 = BitVec.ofNat 64 (wotsCnt l k s' 0 / 2 ^ 64) ∧
      RegsPreserved [.x5, .x6] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hXlt := drSc_off_lt l hl k s' 1 hk hs (le_refl 1)
  have hX8 := drSc_off8 l k s' 0
  obtain ⟨hc0, hc1⟩ := drSc_cnt hsel l hl k s' 0 hk hs (Nat.zero_le 1)
  have e16 : drCntOff l + drStride l * k + 32 * s' + 16 * 1 - 16 = drCntOff l + drStride l * k + 32 * s' + 16 * 0 := by
    omega
  have e8 : drCntOff l + drStride l * k + 32 * s' + 16 * 1 - 8 = drCntOff l + drStride l * k + 32 * s' + 16 * 0 + 8 := by
    omega
  have a16 : (0xfffffffffffffff0#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) := rfl
  have a8 : (0xfffffffffffffff8#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) := rfl
  have hobl : drScSymLd1.res.obligs u := by
    simp only [Result.obligs, drScSymLd1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h7]
    rw [a16, a8, drSc_addr_sub _ _ (by omega) (by omega), drSc_addr_sub _ _ (by omega) (by omega), e16, e8]
    exact ⟨drSc_valid _ (by omega) (by omega), drSc_valid _ (by omega) (by omega)⟩
  have hst := symRun_reloc drScSymLd1 drScIndepLd1 (CodeAt.sub hcode 65 3 (by decide)) u hpc hobl
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved drScPresLd1 u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, drScSymLd1.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drScSymLd1.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [a16, drSc_addr_sub _ _ (by omega) (by omega), e16]; exact hc0
  · simp only [SymState.toState_getReg, drScSymLd1.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [a8, drSc_addr_sub _ _ (by omega) (by omega), e8]; exact hc1

/-- Words 61..62: `t0 ← w - 1`; `beq t3, t0, take`. -/
theorem drSc_dl1 {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4)
    (d : Nat) (hdw : d ≤ htW l - 1) (u : MachineState) (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 61))
    (h28 : u.getReg .x28 = BitVec.ofNat 64 d) (h29 : u.getReg .x29 = BitVec.ofNat 64 (htW l - 2)) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * (if d = htW l - 1 then 80 else 63)) ∧
      RegsPreserved [.x5] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  obtain ⟨hw2, hw10⟩ := drSc_w l hl
  have hst := symRun_reloc drScSymDl1 drScIndepDl1 (CodeAt.sub hcode 61 2 (by decide)) u hpc trivial
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, SymState.regsPreserved drScPresDl1 u _, SymState.memEq_of_nil rfl u _⟩
  have hadd : BitVec.ofNat 64 (htW l - 2) + 1#64 = BitVec.ofNat 64 (htW l - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, show htW l - 2 + 1 = htW l - 1 by omega]
  simp only [SymState.toState_pc, drScSymDl1.res, E.eval, CmpOp.eval, BinOp.eval, h28, h29, hadd,
    bv_ofNat_beq (show d < 2 ^ 64 by omega) (show htW l - 1 < 2 ^ 64 by omega)]
  by_cases h : d = htW l - 1
  · rw [if_pos (by simpa using h), if_pos h]; exact drPcRel (by decide)
  · rw [if_neg (by simpa using h), if_neg h]; exact drPcRel (by decide)

/-- Words 73..79 (`dsub` + `dnext`): `a3:a4 ← r - c`, `t3 += 1`, `t2 -= 32`, `j dl`. -/
theorem drSc_sub {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (u : MachineState)
    (r c d X : Nat) (hr : r < 2 ^ 128) (hc : c ≤ r) (hX : 32 ≤ X) (hX64 : X < 2 ^ 64)
    (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 73))
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (c % 2 ^ 64)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (c / 2 ^ 64))
    (h13 : u.getReg .x13 = BitVec.ofNat 64 (r % 2 ^ 64)) (h14 : u.getReg .x14 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h28 : u.getReg .x28 = BitVec.ofNat 64 d) (h7 : u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 X) :
    ∃ t, Steps image u 7 7 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 60) ∧
      t.getReg .x13 = BitVec.ofNat 64 ((r - c) % 2 ^ 64) ∧ t.getReg .x14 = BitVec.ofNat 64 ((r - c) / 2 ^ 64) ∧
      t.getReg .x28 = BitVec.ofNat 64 (d + 1) ∧ t.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (X - 32) ∧
      RegsPreserved [.x6, .x7, .x13, .x14, .x28] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc drScSymSub drScIndepSub (CodeAt.sub hcode 73 7 (by decide)) u hpc trivial
  obtain ⟨hs0, hs1⟩ := drSc_sub2 hr hc
  have hrl : r % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hcl : c % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hrh : r / 2 ^ 64 < 2 ^ 64 := by omega
  have hch : c / 2 ^ 64 < 2 ^ 64 := by omega
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved drScPresSub u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, drScSymSub.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drScSymSub.res, RegFile.get, E.eval, BinOp.eval, h13, h5]
    rw [bv_sub_ofNat' hrl hcl, hs0]
  · simp only [SymState.toState_getReg, drScSymSub.res, RegFile.get, E.eval, BinOp.eval, h13, h14, h5, h6]
    rw [bv_sub_ofNat' hrh hch, bv_sltu_ofNat hrl hcl, bv_sub_ofNat' (Nat.mod_lt _ (by norm_num)) ite01_lt64, hs1]
  · simp only [SymState.toState_getReg, drScSymSub.res, RegFile.get, E.eval, BinOp.eval, h28]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [SymState.toState_getReg, drScSymSub.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [show (0xffffffffffffffe0#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl, drSc_addr_sub X 32 hX hX64]

/-- Words 77..79 (`dnext`, `d = w - 2` with `b = 0`): `t3 += 1`, `t2 -= 32`, `j dl`. -/
theorem drSc_next {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (u : MachineState)
    (d X : Nat) (hX : 32 ≤ X) (hX64 : X < 2 ^ 64)
    (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 77))
    (h28 : u.getReg .x28 = BitVec.ofNat 64 d) (h7 : u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 X) :
    ∃ t, Steps image u 3 3 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 60) ∧
      t.getReg .x28 = BitVec.ofNat 64 (d + 1) ∧ t.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (X - 32) ∧
      RegsPreserved [.x7, .x28] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc drScSymNext drScIndepNext (CodeAt.sub hcode 77 3 (by decide)) u hpc trivial
  refine ⟨_, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, SymState.regsPreserved drScPresNext u _,
    SymState.memEq_of_nil rfl u _⟩
  · simp only [SymState.toState_pc, drScSymNext.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drScSymNext.res, RegFile.get, E.eval, BinOp.eval, h28]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [SymState.toState_getReg, drScSymNext.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [show (0xffffffffffffffe0#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl, drSc_addr_sub X 32 hX hX64]

/-- Words 70..72 (`dcmp`): `r < c` exits to `take` (80), otherwise on to `dsub` (73); `≤ 3` steps. -/
theorem drSc_cmp {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (u : MachineState)
    (r c : Nat) (hr : r < 2 ^ 128) (hc : c < 2 ^ 128) (hpc : u.pc = fb + BitVec.ofNat 64 (4 * 70))
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (c % 2 ^ 64)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (c / 2 ^ 64))
    (h13 : u.getReg .x13 = BitVec.ofNat 64 (r % 2 ^ 64)) (h14 : u.getReg .x14 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ (t : MachineState) (n : Nat), Steps image u n n t ∧ n ≤ 3 ∧
      t.pc = fb + BitVec.ofNat 64 (4 * (if r < c then 80 else 73)) ∧
      (∀ rg, t.getReg rg = u.getReg rg) ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hrl : r % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hcl : c % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have hrh : r / 2 ^ 64 < 2 ^ 64 := by omega
  have hch : c / 2 ^ 64 < 2 ^ 64 := by omega
  obtain ⟨s1, hst1, hpc1, hr1, hm1⟩ := drBr drScSymCmp0 drScIndepCmp0 (CodeAt.sub hcode 70 1 (by decide)) rfl rfl rfl
    rfl rfl u hpc
  simp only [drScSymCmp0.res, E.eval, CmpOp.eval, h14, h6, bv_ult_ofNat' hrh hch] at hpc1
  by_cases c1 : r / 2 ^ 64 < c / 2 ^ 64
  · refine ⟨s1, 1, hst1, by omega, ?_, hr1, hm1⟩
    rw [if_pos (by omega), hpc1, if_pos (by simpa using c1)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c1)] at hpc1
  replace hpc1 : s1.pc = fb + BitVec.ofNat 64 (4 * 71) := hpc1.trans (drPcRel (by decide))
  obtain ⟨s2, hst2, hpc2, hr2, hm2⟩ := drBr drScSymCmp1 drScIndepCmp1 (CodeAt.sub hcode 71 1 (by decide)) rfl rfl rfl
    rfl rfl s1 hpc1
  simp only [drScSymCmp1.res, E.eval, CmpOp.eval, hr1, h14, h6, bv_ofNat_bne hrh hch] at hpc2
  by_cases c2 : r / 2 ^ 64 = c / 2 ^ 64
  swap
  · refine ⟨s2, 2, Steps.of_eq (hst1.trans hst2) rfl rfl, by omega, ?_, fun rg => (hr2 rg).trans (hr1 rg),
      fun a => (hm2 a).trans (hm1 a)⟩
    rw [if_neg (by omega), hpc2, if_pos (by simpa using c2)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c2)] at hpc2
  replace hpc2 : s2.pc = fb + BitVec.ofNat 64 (4 * 72) := hpc2.trans (drPcRel (by decide))
  obtain ⟨s3, hst3, hpc3, hr3, hm3⟩ := drBr drScSymCmp2 drScIndepCmp2 (CodeAt.sub hcode 72 1 (by decide)) rfl rfl rfl
    rfl rfl s2 hpc2
  simp only [drScSymCmp2.res, E.eval, CmpOp.eval, hr2, hr1, h13, h5, bv_ult_ofNat' hrl hcl] at hpc3
  refine ⟨s3, 3, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, le_refl _, ?_,
    fun rg => ((hr3 rg).trans (hr2 rg)).trans (hr1 rg), fun a => ((hm3 a).trans (hm2 a)).trans (hm1 a)⟩
  by_cases c3 : r % 2 ^ 64 < c % 2 ^ 64
  · rw [if_pos (by omega), hpc3, if_pos (by simpa using c3)]
    exact drPcRel (by decide)
  · rw [if_neg (by omega), hpc3, if_neg (by simpa using c3)]
    exact drPcRel (by decide)

/-- **Scan loop** (`dl` = word 60, exits to `take` = word 80): with candidate digit `d` in `t3`, the entry
    pointer `t2 = &C[k][s - d][b]` (row `k` of layer `l`'s count table in the data blob), rank `r` in `a3:a4`,
    remaining sum `s` in `a5`, step-1 flag `b` in `a6`, `w - 2` in `t4`, the loop reaches `take` with
    `(t3, a3:a4) = drScanDigit l k s b f d r`, touching only `t0, t1, t2, a3, a4, t3` and no memory. -/
theorem dr_scan_loop {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4)
    (k s b : Nat) (hk : k < htL l) (hs : s ≤ htV l) (hb : b ≤ 1) :
    ∀ (f d r : Nat) (st : MachineState), htW l ≤ d + f → d ≤ htW l - 1 → d ≤ s → r < 2 ^ 128 →
      st.pc = fb + BitVec.ofNat 64 (4 * 60) →
      st.getReg .x28 = BitVec.ofNat 64 d →
      st.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * (s - d) + 16 * b) →
      st.getReg .x13 = BitVec.ofNat 64 (r % 2 ^ 64) → st.getReg .x14 = BitVec.ofNat 64 (r / 2 ^ 64) →
      st.getReg .x15 = BitVec.ofNat 64 s → st.getReg .x16 = BitVec.ofNat 64 b →
      st.getReg .x29 = BitVec.ofNat 64 (htW l - 2) →
      SelTableAt st →
      ∃ (t : MachineState) (n : Nat), Steps image st n n t ∧
        n ≤ 16 * ((drScanDigit l k s b f d r).1 - d) + (if d = htW l - 1 then 3 else 13) ∧
        t.pc = fb + BitVec.ofNat 64 (4 * 80) ∧
        t.getReg .x28 = BitVec.ofNat 64 (drScanDigit l k s b f d r).1 ∧
        t.getReg .x13 = BitVec.ofNat 64 ((drScanDigit l k s b f d r).2 % 2 ^ 64) ∧
        t.getReg .x14 = BitVec.ofNat 64 ((drScanDigit l k s b f d r).2 / 2 ^ 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28] st t ∧ (∀ a, t.getMem a = st.getMem a) := by
  obtain ⟨hw2, hw10⟩ := drSc_w l hl
  have hsV : s < 2 ^ 10 := by interval_cases l <;> simp only [htV] at hs <;> omega
  have hC : ∀ s', s' ≤ s → ∀ b', b' ≤ 1 → drCntOff l + drStride l * k + 32 * s' + 16 * b' + 16 ≤ 630672 :=
    fun s' hs' b' hb' => drSc_off_lt l hl k s' b' hk (by omega) hb'
  intro f
  induction f with
  | zero =>
    intro d r st hfd hdw
    exfalso; omega
  | succ f ih =>
    intro d r st hfd hdw hds hr hpc h28 h7 h13 h14 h15 h16 h29 hsel
    have hd64 : d < 2 ^ 64 := by omega
    have hs64 : s < 2 ^ 64 := by omega
    -- word 60: `beq t3, a5, take`
    obtain ⟨s1, hst1, hpc1, hr1, hm1⟩ := drBr drScSymDl0 drScIndepDl0 (CodeAt.sub hcode 60 1 (by decide)) rfl rfl
      rfl rfl rfl st hpc
    simp only [drScSymDl0.res, E.eval, CmpOp.eval, h28, h15, bv_ofNat_beq hd64 hs64] at hpc1
    by_cases hdS : d = s
    · have hres : drScanDigit l k s b (f + 1) d r = (d, r) := by
        simp only [drScanDigit]; rw [if_pos (Or.inl hdS)]
      refine ⟨s1, 1, hst1, ?_, ?_, ?_, ?_, ?_, fun rg _ => hr1 rg, hm1⟩
      · rw [hres]; split_ifs <;> omega
      · rw [hpc1, if_pos (by simpa using hdS)]; exact drPcRel (by decide)
      · rw [hres, hr1, h28]
      · rw [hres, hr1, h13]
      · rw [hres, hr1, h14]
    rw [if_neg (by simpa using hdS)] at hpc1
    replace hpc1 : s1.pc = fb + BitVec.ofNat 64 (4 * 61) := hpc1.trans (drPcRel (by decide))
    have r01 : RegsPreserved [] st s1 := fun rg _ => hr1 rg
    -- words 61..62: `beq t3, w - 1, take`
    obtain ⟨s2, hst2, hpc2, hr2, hm2⟩ :=
      drSc_dl1 hcode l hl d hdw s1 hpc1 ((hr1 _).trans h28) ((hr1 _).trans h29)
    have r02 : RegsPreserved [.x5] st s2 := r01.trans hr2 (by simp) (fun _ h => h)
    have m02 : ∀ a, s2.getMem a = st.getMem a := fun a => (hm2 a).trans (hm1 a)
    have g2 : ∀ rg, rg ≠ .x5 → s2.getReg rg = st.getReg rg := fun rg h => r02 rg (by simp [h])
    by_cases hdW : d = htW l - 1
    · have hres : drScanDigit l k s b (f + 1) d r = (d, r) := by
        simp only [drScanDigit]; rw [if_pos (Or.inr hdW)]
      refine ⟨s2, 1 + 2, hst1.trans hst2, ?_, ?_, ?_, ?_, ?_, r02.mono (by decide), m02⟩
      · rw [hres, if_pos hdW]; omega
      · rw [hpc2, if_pos hdW]
      · rw [hres, g2 .x28 (by decide), h28]
      · rw [hres, g2 .x13 (by decide), h13]
      · rw [hres, g2 .x14 (by decide), h14]
    rw [if_neg hdW] at hpc2
    have hdlt : d < s := lt_of_le_of_ne hds hdS
    have hdw' : d < htW l - 1 := lt_of_le_of_ne hdw hdW
    -- word 63: `bne t3, t4, dnorm`
    obtain ⟨s3, hst3, hpc3, hr3, hm3⟩ := drBr drScSymDl2 drScIndepDl2 (CodeAt.sub hcode 63 1 (by decide)) rfl rfl
      rfl rfl rfl s2 hpc2
    have hw264 : htW l - 2 < 2 ^ 64 := by omega
    simp only [drScSymDl2.res, E.eval, CmpOp.eval, g2 .x28 (by decide), g2 .x29 (by decide), h28, h29,
      bv_ofNat_bne hd64 hw264] at hpc3
    have g3 : ∀ rg, rg ≠ .x5 → s3.getReg rg = st.getReg rg := fun rg h => (hr3 rg).trans (g2 rg h)
    have r03 : RegsPreserved [.x5] st s3 := fun rg h => g3 rg (by simpa using h)
    have m03 : ∀ a, s3.getMem a = st.getMem a := fun a => (hm3 a).trans (m02 a)
    have hsel3 : SelTableAt s3 := hsel.of_getMem_eq fun a _ => m03 a
    -- pointer facts for the next position
    set X := drCntOff l + drStride l * k + 32 * (s - d) + 16 * b with hX
    have hXlt : X + 16 ≤ 630672 := hC (s - d) (by omega) b hb
    have hX32 : 32 ≤ X := by rw [hX]; omega
    have hXn : X - 32 = drCntOff l + drStride l * k + 32 * (s - (d + 1)) + 16 * b := by
      rw [hX]; have : s - d = (s - (d + 1)) + 1 := by omega
      rw [this]; ring_nf; omega
    -- the continuation after `t3 += 1`, `t2 -= 32` with rank `r'`
    have hcont : ∀ (u : MachineState) (r' : Nat), r' < 2 ^ 128 → u.pc = fb + BitVec.ofNat 64 (4 * 60) →
        u.getReg .x28 = BitVec.ofNat 64 (d + 1) → u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (X - 32) →
        u.getReg .x13 = BitVec.ofNat 64 (r' % 2 ^ 64) → u.getReg .x14 = BitVec.ofNat 64 (r' / 2 ^ 64) →
        (∀ rg, rg ≠ .x5 → rg ≠ .x6 → rg ≠ .x7 → rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x28 → u.getReg rg = st.getReg rg) →
        (∀ a, u.getMem a = st.getMem a) →
        ∃ (t : MachineState) (n : Nat), Steps image u n n t ∧
          n ≤ 16 * ((drScanDigit l k s b f (d + 1) r').1 - (d + 1)) + (if d + 1 = htW l - 1 then 3 else 13) ∧
          t.pc = fb + BitVec.ofNat 64 (4 * 80) ∧
          t.getReg .x28 = BitVec.ofNat 64 (drScanDigit l k s b f (d + 1) r').1 ∧
          t.getReg .x13 = BitVec.ofNat 64 ((drScanDigit l k s b f (d + 1) r').2 % 2 ^ 64) ∧
          t.getReg .x14 = BitVec.ofNat 64 ((drScanDigit l k s b f (d + 1) r').2 / 2 ^ 64) ∧
          RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
      intro u r' hr' hpcu h28u h7u h13u h14u hgu hmu
      exact ih (d + 1) r' u (by omega) (by omega) (by omega) hr' hpcu h28u (by rw [h7u, hXn]) h13u h14u
        (by rw [hgu .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h15])
        (by rw [hgu .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h16])
        (by rw [hgu .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h29])
        (hsel.of_getMem_eq fun a _ => hmu a)
    have hmono : ∀ r', d + 1 ≤ (drScanDigit l k s b f (d + 1) r').1 := fun r' => drSc_mono l k s b f (d + 1) r'
    have neT : ∀ rg, rg ∉ ([.x5, .x6, .x7, .x13, .x14, .x28] : List Reg) →
        rg ≠ .x5 ∧ rg ≠ .x6 ∧ rg ≠ .x7 ∧ rg ≠ .x13 ∧ rg ≠ .x14 ∧ rg ≠ .x28 := by
      intro rg h
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      exact h
    -- generic compare-then-subtract tail from `dcmp` (word 70) with count `c`
    have htail : ∀ (u : MachineState) (c pre : Nat), Steps image st pre pre u →
        u.pc = fb + BitVec.ofNat 64 (4 * 70) →
        u.getReg .x5 = BitVec.ofNat 64 (c % 2 ^ 64) → u.getReg .x6 = BitVec.ofNat 64 (c / 2 ^ 64) →
        (∀ rg, rg ≠ .x5 → rg ≠ .x6 → u.getReg rg = st.getReg rg) → (∀ a, u.getMem a = st.getMem a) →
        c < 2 ^ 128 →
        drScanDigit l k s b (f + 1) d r = (if r < c then (d, r) else drScanDigit l k s b f (d + 1) (r - c)) →
        pre ≤ 8 → (d + 1 = htW l - 1 ∨ pre ≤ 6) →
        ∃ (t : MachineState) (n : Nat), Steps image st n n t ∧
          n ≤ 16 * ((drScanDigit l k s b (f + 1) d r).1 - d) + (if d = htW l - 1 then 3 else 13) ∧
          t.pc = fb + BitVec.ofNat 64 (4 * 80) ∧
          t.getReg .x28 = BitVec.ofNat 64 (drScanDigit l k s b (f + 1) d r).1 ∧
          t.getReg .x13 = BitVec.ofNat 64 ((drScanDigit l k s b (f + 1) d r).2 % 2 ^ 64) ∧
          t.getReg .x14 = BitVec.ofNat 64 ((drScanDigit l k s b (f + 1) d r).2 / 2 ^ 64) ∧
          RegsPreserved [.x5, .x6, .x7, .x13, .x14, .x28] st t ∧ (∀ a, t.getMem a = st.getMem a) := by
      intro u c pre hpre hpcu h5u h6u hgu hmu hc hres hpre8 hpre6
      have h13u : u.getReg .x13 = BitVec.ofNat 64 (r % 2 ^ 64) := (hgu .x13 (by decide) (by decide)).trans h13
      have h14u : u.getReg .x14 = BitVec.ofNat 64 (r / 2 ^ 64) := (hgu .x14 (by decide) (by decide)).trans h14
      have h28u : u.getReg .x28 = BitVec.ofNat 64 d := (hgu .x28 (by decide) (by decide)).trans h28
      have h7u : u.getReg .x7 = SEL_BASE + BitVec.ofNat 64 X := (hgu .x7 (by decide) (by decide)).trans h7
      obtain ⟨u1, n1, hstc, hn1, hpcc, hrc, hmc⟩ := drSc_cmp hcode u r c hr hc hpcu h5u h6u h13u h14u
      by_cases hlt : r < c
      · rw [if_pos hlt] at hres
        refine ⟨u1, pre + n1, hpre.trans hstc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hres, if_neg hdW]; omega
        · rw [hpcc, if_pos hlt]
        · rw [hres, hrc, h28u]
        · rw [hres, hrc, h13u]
        · rw [hres, hrc, h14u]
        · intro rg hrg
          obtain ⟨n5, n6, _⟩ := neT rg hrg
          rw [hrc, hgu rg n5 n6]
        · intro a; rw [hmc, hmu]
      · rw [if_neg hlt] at hres
        have hcr : c ≤ r := by omega
        obtain ⟨u2, hsts, hpcs, h13s, h14s, h28s, h7s, hrs, hms⟩ :=
          drSc_sub hcode u1 r c d X hr hcr hX32 (by omega) (by rw [hpcc, if_neg hlt]) (by rw [hrc, h5u])
            (by rw [hrc, h6u]) (by rw [hrc, h13u]) (by rw [hrc, h14u]) (by rw [hrc, h28u]) (by rw [hrc, h7u])
        obtain ⟨t, n', hstt, hn', hpct, h28t, h13t, h14t, hrt, hmt⟩ :=
          hcont u2 (r - c) (by omega) hpcs h28s h7s h13s h14s
            (fun rg n5 n6 n7 n13 n14 n28 => by
              rw [hrs rg (by simp [n6, n7, n13, n14, n28]), hrc, hgu rg n5 n6])
            (fun a => by rw [hms, hmc, hmu])
        refine ⟨t, pre + n1 + 7 + n', ((hpre.trans hstc).trans hsts).trans hstt, ?_, hpct, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hres, if_neg hdW]
          have hm := hmono (r - c)
          split_ifs at hn' with h1 <;> omega
        · rw [hres]; exact h28t
        · rw [hres]; exact h13t
        · rw [hres]; exact h14t
        · intro rg hrg
          obtain ⟨n5, n6, n7, n13, n14, n28⟩ := neT rg hrg
          rw [hrt rg hrg, hrs rg (by simp [n6, n7, n13, n14, n28]), hrc, hgu rg n5 n6]
        · intro a; rw [hmt, hms, hmc, hmu]
    by_cases hd2 : d = htW l - 2
    · -- `d = w - 2`: word 64 `beq a6, zero, dnext`
      rw [if_neg (by simpa using hd2)] at hpc3
      replace hpc3 : s3.pc = fb + BitVec.ofNat 64 (4 * 64) := hpc3.trans (drPcRel (by decide))
      obtain ⟨s4, hst4, hpc4, hr4, hm4⟩ := drBr drScSymDl3 drScIndepDl3 (CodeAt.sub hcode 64 1 (by decide)) rfl rfl
        rfl rfl rfl s3 hpc3
      have hb64 : b < 2 ^ 64 := by omega
      simp only [drScSymDl3.res, E.eval, CmpOp.eval, g3 .x16 (by decide), h16,
        bv_ofNat_beq hb64 (show 0 < 2 ^ 64 by norm_num)] at hpc4
      have g4 : ∀ rg, rg ≠ .x5 → s4.getReg rg = st.getReg rg := fun rg h => (hr4 rg).trans (g3 rg h)
      have m04 : ∀ a, s4.getMem a = st.getMem a := fun a => (hm4 a).trans (m03 a)
      by_cases hb0 : b = 0
      · -- `dnext` (word 77): count `0`, never taken
        rw [if_pos (by simpa using hb0)] at hpc4
        replace hpc4 : s4.pc = fb + BitVec.ofNat 64 (4 * 77) := hpc4.trans (drPcRel (by decide))
        obtain ⟨s5, hst5, hpc5, h28s, h7s, hr5, hm5⟩ := drSc_next hcode s4 d X hX32 (by omega) hpc4
          ((g4 .x28 (by decide)).trans h28) ((g4 .x7 (by decide)).trans h7)
        have hres : drScanDigit l k s b (f + 1) d r = drScanDigit l k s b f (d + 1) r := by
          simp only [drScanDigit]
          rw [if_neg (by omega), if_pos hd2, if_pos hb0, if_neg (Nat.not_lt_zero r), Nat.sub_zero]
        obtain ⟨t, n', hstt, hn', hpct, h28t, h13t, h14t, hrt, hmt⟩ :=
          hcont s5 r hr hpc5 h28s h7s
            (by rw [hr5 .x13 (by decide), g4 .x13 (by decide), h13])
            (by rw [hr5 .x14 (by decide), g4 .x14 (by decide), h14])
            (fun rg n5 n6 n7 n13 n14 n28 => by rw [hr5 rg (by simp [n7, n28]), g4 rg n5])
            (fun a => by rw [hm5, m04])
        refine ⟨t, 1 + 2 + 1 + 1 + 3 + n',
          Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans (hst5.trans hstt)) (by omega) (by omega),
          ?_, hpct, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hres, if_neg hdW]
          have hm := hmono r
          rw [if_pos (show d + 1 = htW l - 1 by omega)] at hn'
          omega
        · rw [hres]; exact h28t
        · rw [hres]; exact h13t
        · rw [hres]; exact h14t
        · intro rg hrg
          obtain ⟨n5, n6, n7, n13, n14, n28⟩ := neT rg hrg
          rw [hrt rg hrg, hr5 rg (by simp [n7, n28]), g4 rg n5]
        · intro a; rw [hmt, hm5, m04]
      · -- `b = 1`: words 65..67 load `C[k][s - d][0]`, then `dcmp`
        have hb1 : b = 1 := by omega
        rw [if_neg (by simpa using hb0)] at hpc4
        replace hpc4 : s4.pc = fb + BitVec.ofNat 64 (4 * 65) := hpc4.trans (drPcRel (by decide))
        obtain ⟨s5, hst5, hpc5, h5s, h6s, hr5, hm5⟩ := drSc_ld1 hcode l hl k (s - d) hk (by omega) s4 hpc4
          (by rw [g4 .x7 (by decide), h7, hX, hb1]) (hsel.of_getMem_eq fun a _ => m04 a)
        have hres : drScanDigit l k s b (f + 1) d r =
            (if r < wotsCnt l k (s - d) 0 then (d, r) else drScanDigit l k s b f (d + 1) (r - wotsCnt l k (s - d) 0)) := by
          simp only [drScanDigit]
          rw [if_neg (by omega), if_pos hd2, if_neg hb0, hb1]
        exact htail s5 (wotsCnt l k (s - d) 0) 8
          (Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) (by omega) (by omega))
          hpc5 h5s h6s (fun rg n5 n6 => by rw [hr5 rg (by simp [n5, n6]), g4 rg n5]) (fun a => by rw [hm5, m04])
          (drSc_cnt_lt l k (s - d) 0) hres (le_refl 8) (Or.inl (by omega))
    · -- `d ≠ w - 2`: words 68..69 load `C[k][s - d][b]`, then `dcmp`
      rw [if_pos (by simpa using hd2)] at hpc3
      replace hpc3 : s3.pc = fb + BitVec.ofNat 64 (4 * 68) := hpc3.trans (drPcRel (by decide))
      obtain ⟨s4, hst4, hpc4, h5s, h6s, hr4, hm4⟩ := drSc_ld0 hcode l hl k (s - d) b hk (by omega) hb s3 hpc3
        (by rw [g3 .x7 (by decide), h7]) hsel3
      have hres : drScanDigit l k s b (f + 1) d r =
          (if r < wotsCnt l k (s - d) b then (d, r) else drScanDigit l k s b f (d + 1) (r - wotsCnt l k (s - d) b)) := by
        simp only [drScanDigit]
        rw [if_neg (by omega), if_neg hd2]
      exact htail s4 (wotsCnt l k (s - d) b) 6
        (Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) (by omega) (by omega))
        hpc4 h5s h6s (fun rg n5 n6 => by rw [hr4 rg (by simp [n5, n6]), g3 rg n5]) (fun a => by rw [hm4, m03])
        (drSc_cnt_lt l k (s - d) b) hres (by norm_num) (Or.inr (le_refl 6))

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
