import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfTable
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_ult_eq)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords (pair)
open private chunkSlice from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows
open private image_bit dataBit from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory
open private w_extend from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

abbrev word := BitVec.ofNat 64
abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

shrincs_block boundSign := symRun {} verify_block_2aa0 0x2aa0#64 2
shrincs_block rowHead := symRun {} verify_block_2aa4 0x2aa4#64 12
shrincs_block emptyRow := symRun {} verify_block_2b58 0x2b58#64 4
shrincs_block fullRow := symRun {} verify_block_2b64 0x2b64#64 3


private theorem max_eq (l : Fin 4) (k : Nat) (hk : k < htL l) :
    BinOp.eval (.w .mul) (word k) (word (htW l - 1)) = word (maximum l k) := by
  have hkb : k < 23 := hk.trans_le (htL_le_23 l)
  have hw : htW l - 1 ≤ 69 := by fin_cases l <;> decide
  have hmul : k * (htW l - 1) < 2 ^ 31 := by
    exact (Nat.mul_le_mul (by omega : k ≤ 22) hw).trans_lt (by decide)
  have he (n : Nat) : (word n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (((word k).truncate 32 * (word (htW l - 1)).truncate 32).signExtend 64) = _
  rw [he, he]
  have hp : BitVec.ofNat 32 k * BitVec.ofNat 32 (htW l - 1) = BitVec.ofNat 32 (k * (htW l - 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [hp, w_extend _ hmul]
  rfl

private theorem row_eq (l : Fin 4) (k : Nat) (hk : k < htL l) :
    (word k <<< 32 >>> 27) + 0xfdf460#64 + word l.val * 736#64 =
      word (rowAddress l k) := by
  have hkb : k < 23 := hk.trans_le (htL_le_23 l)
  have hl := l.isLt
  have hShift : word k <<< 32 >>> 27 = word (32 * k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k * 2 ^ 32 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 32 * k < 2 ^ 64)]
    omega
  have hLayer : word l.val * 736#64 = word (736 * l.val) := by fin_cases l <;> rfl
  rw [hShift, hLayer, ← show word 0xfdf460 = 0xfdf460#64 from rfl, bv_ofNat_add, bv_ofNat_add]
  exact congrArg word (by unfold rowAddress rowsBase; omega)

private theorem max_lt (l : Fin 4) (k : Nat) (hk : k < htL l) : maximum l k < 2 ^ 64 := by
  have hkb : k < 23 := hk.trans_le (htL_le_23 l)
  have hw : htW l - 1 ≤ 69 := by fin_cases l <;> decide
  exact (Nat.mul_le_mul (by omega : k ≤ 22) hw).trans_lt (by decide)

/-- The negative-bound branch returns a zero count. -/
theorem negative (s : MachineState) (hpc : s.pc = 0x2aa0#64)
    (hneg : (s.getReg .x13).slt 0#64 = true) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      pair t .x10 .x11 = 0#128 ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let u := boundSign.res.toState s
  have hs := symRun_sound boundSign codeAt_verify_block_2aa0 s hpc (by
    simp [boundSign.res, Result.obligs, Oblig.all])
  have hup : u.pc = 0x2b58#64 := by
    change (if (s.getReg .x13).slt 0#64 then 0x2b58#64 else 0x2aa4#64) = _
    rw [hneg]
    rfl
  let t := emptyRow.res.toState u
  have hu := symRun_sound emptyRow codeAt_verify_block_2b58 u hup (by
    simp [emptyRow.res, Result.obligs, Oblig.all])
  have hz : pair t .x10 .x11 = 0#128 := by
    change (0#64 ++ 0#64 : BitVec 128) = 0#128
    decide
  exact ⟨t, hs.trans hu, rfl, hz, rfl,
    (SymState.regsPreserved (st := boundSign.res.st) (clob := clobbers) rfl s _).trans
      (SymState.regsPreserved (st := emptyRow.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩

/-- Dispatch the CDF routine to the full-row or interior case. -/
theorem dispatch (s : MachineState) (l : Fin 4) (k b : Nat)
    (hk : k < htL l) (hb : b ≤ htTargetSum l) (hpc : s.pc = 0x2aa0#64)
    (h10 : s.getReg .x10 = word l.val) (h11 : s.getReg .x11 = word (htW l))
    (h12 : s.getReg .x12 = word k) (h13 : s.getReg .x13 = word b) :
    ∃ t, Steps verifyImage s 12 18 t ∧
      t.pc = (if maximum l k ≤ b then 0x2b64#64 else 0x2ad0#64) ∧
      t.getReg .x10 = word (maximum l k) ∧ t.getReg .x12 = word (rowAddress l k) ∧
      t.getReg .x13 = word b ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let u := boundSign.res.toState s
  have hs := symRun_sound boundSign codeAt_verify_block_2aa0 s hpc (by
    simp [boundSign.res, Result.obligs, Oblig.all])
  have hb' : b ≤ 506 := hb.trans (by fin_cases l <;> decide)
  have hup : u.pc = 0x2aa4#64 := by
    change (if (s.getReg .x13).slt 0#64 then 0x2b58#64 else 0x2aa4#64) = _
    rw [h13]
    have hn : (word b).slt 0#64 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rw [BitVec.slt_iff_toInt_lt] at h
      unfold BitVec.toInt at h
      have hz : (0#64 : Word).toNat = 0 := rfl
      simp only [bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64), hz] at h
      omega
    rw [hn]
    rfl
  let t := rowHead.res.toState u
  have ht := symRun_sound rowHead codeAt_verify_block_2aa4 u hup (by
    simp [rowHead.res, Result.obligs, Oblig.all])
  have ht10 : t.getReg .x10 = word (maximum l k) := by
    change BinOp.eval (.w .mul) (s.getReg .x12) (s.getReg .x11 + 0xffffffffffffffff#64) = _
    rw [h12, h11]
    have he : word (htW l) + 0xffffffffffffffff#64 = word (htW l - 1) := by
      fin_cases l <;> decide
    rw [he, max_eq l k hk]
  have ht12 : t.getReg .x12 = word (rowAddress l k) := by
    change (s.getReg .x12 <<< 32 >>> 27) + 0xfdf460#64 + s.getReg .x10 * 736#64 = _
    rw [h12, h10]
    exact row_eq l k hk
  have htpc : t.pc = if maximum l k ≤ b then 0x2b64#64 else 0x2ad0#64 := by
    have hexpr : rowHead.res.pc = .ite .geu (.reg .x13)
        (.bin (.w .mul) (.reg .x12) (.bin .add (.reg .x11) (.c 0xffffffffffffffff#64)))
        (.c 0x2b64#64) (.c 0x2ad0#64) := rfl
    simp only [t, Result.toState_pc, hexpr, E.eval, CmpOp.eval]
    have hb' : u.getReg .x13 = word b := h13
    have hm : BinOp.eval (.w .mul) (u.getReg .x12) (BinOp.eval .add (u.getReg .x11) 0xffffffffffffffff#64) =
        word (maximum l k) := ht10
    refine (congrArg₂ (fun x y : Word => if !x.ult y then 0x2b64#64 else 0x2ad0#64)
      hb' hm).trans ?_
    have hlt : (word b).ult (word (maximum l k)) = decide (b < maximum l k) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
        bv_ofNat_toNat_of_lt (max_lt l k hk)]
    rw [hlt]
    by_cases h : maximum l k ≤ b
    · simp [h, show ¬b < maximum l k by omega]
    · simp [h, show b < maximum l k by omega]
  exact ⟨t, hs.trans ht, htpc, ht10, ht12, h13, rfl,
    (SymState.regsPreserved (st := boundSign.res.st) (clob := clobbers) rfl s _).trans
      (SymState.regsPreserved (st := rowHead.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩

/-- The suffix's full-count field consists of its two adjacent words. -/
private theorem full_words (a : Nat) (ha : VerifyAccHtCdfRows.dataBase ≤ a) :
    word (imageNat (a + 8) 8) ++ word (imageNat a 8) = BitVec.ofNat 128 (imageNat a 16) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  have hi' : i < 8 * 16 := hi
  have he := image_bit a 16 i hi' (by decide)
  by_cases h : i < 64
  · have hb := image_bit a 8 i h (by decide)
    simp only [h, if_true, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, hb, he]
  · have hb := image_bit (a + 8) 8 (i - 64) (by omega) (by decide)
    simp only [h, if_false, BitVec.getLsbD_ofNat, hi, show i - 64 < 64 by omega,
      decide_true, Bool.true_and, hb, he]
    apply congrArg dataBit
    change 0xfdef90 ≤ a at ha
    change 8 * (a + 8 - 0xfdef90) + (i - 64) = 8 * (a - 0xfdef90) + i
    omega

/-- Return a suffix's total count when the bound reaches its maximum sum. -/
theorem full (s : MachineState) (l : Fin 4) (k : Nat) (hk : k < htL l)
    (hpc : s.pc = 0x2b64#64) (h12 : s.getReg .x12 = word (rowAddress l k))
    (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      pair t .x10 .x11 = BitVec.ofNat 128 (total l k) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t := by
  let a := rowAddress l k
  have hkb : k < 23 := hk.trans_le (htL_le_23 l)
  have hl := l.isLt
  have hal : a % 8 = 0 := by dsimp [a, rowAddress, rowsBase]; omega
  have ha : VerifyAccHtCdfRows.dataBase ≤ a ∧ a + 32 ≤ 0xfffff7 := by
    change 0xfdef90 ≤ a ∧ a + 32 ≤ 0xfffff7
    dsimp [a, rowAddress, rowsBase]
    omega
  have ha' : 0xfdef90 ≤ a := ha.1
  have hav (off : Nat) (h₀ : off = 16 ∨ off = 24) : accessValid (s.getReg .x12 + word off) 8 = true := by
    rw [h12, bv_ofNat_add]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega : a + off < 2 ^ 64)]
      change _ ≤ 2 ^ 24
      omega
    · rw [bv_ofNat_toNat_of_lt (by omega : a + off < 2 ^ 64)]
      omega
  have ho : fullRow.res.obligs s := by
    simp only [fullRow.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hav 24 (Or.inr rfl), hav 16 (Or.inl rfl)⟩
  let u := fullRow.res.toState s
  have hsu := symRun_sound fullRow codeAt_verify_block_2b64 s hpc ho
  have huPc : u.pc = 0x2b6c#64 := rfl
  have hut := Steps.of_ret codeAt_verify_block_2b6c 0 rfl u huPc
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  have hr : RegsPreserved clobbers s u := SymState.regsPreserved (st := fullRow.res.st) rfl s _
  refine ⟨t, hsu.trans hut, by
    change (u.getReg .x1 &&& ~~~1#64) = _
    rw [hr .x1 (by decide)], ?_, rfl,
    fun r h => by rw [show t.getReg r = _ from MachineState.getReg_setPC]; exact hr r h⟩
  change (s.getMem (s.getReg .x12 + 24#64) ++ s.getMem (s.getReg .x12 + 16#64)) =
    BitVec.ofNat 128 (total l k)
  rw [h12, ← show word 24 = 24#64 from rfl, ← show word 16 = 16#64 from rfl, bv_ofNat_add, bv_ofNat_add,
    VerifyAccHtCdfMemory.aligned_word s hro (a + 24) (show 0xfdef90 ≤ _ by omega) (by omega) (by omega),
    VerifyAccHtCdfMemory.aligned_word s hro (a + 16) (show 0xfdef90 ≤ _ by omega) (by omega) (by omega)]
  have he := full_words (a + 16) (by omega)
  simpa only [total, a, Nat.add_assoc] using he

shrincs_block reflectBlock := symRun {} verify_block_2ad0 0x2ad0#64 5
shrincs_block loweredBlock := symRun {} verify_block_2ae0 0x2ae0#64 2
shrincs_block addressBlock := symRun {} verify_block_2ae4 0x2ae4#64 14

private theorem w_reflect (m b : Nat) (hb : b < m) (hm : m < 2 ^ 31) :
    BinOp.eval (.w .add) (word m) (~~~word b) = word (m - 1 - b) := by
  change (((word m).truncate 32 + (~~~word b).truncate 32).signExtend 64) = _
  have he : (word m).truncate 32 + (~~~word b).truncate 32 = BitVec.ofNat 32 (m - 1 - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_not,
      bv_ofNat_toNat_of_lt (by omega : m < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64), BitVec.toNat_ofNat]
    omega
  rw [he, w_extend _ (by omega)]

private theorem rowMaximum_small (l : Fin 4) (k : Nat) (hk : k < htL l) : maximum l k ≤ 1518 := by
  have hw : htW l - 1 ≤ 69 := by fin_cases l <;> decide
  exact Nat.mul_le_mul (show k ≤ 22 by have := htL_le_23 l; omega) hw

/-- Select the stored half of the symmetric row. -/
theorem reflect (s : MachineState) (l : Fin 4) (k b : Nat) (hk : k < htL l)
    (hb : b < maximum l k) (hpc : s.pc = 0x2ad0#64)
    (h10 : s.getReg .x10 = word (maximum l k)) (h13 : s.getReg .x13 = word b) :
    ∃ n ≤ 5, ∃ t, Steps verifyImage s n n t ∧ t.pc = 0x2ae4#64 ∧
      t.getReg .x11 = word (min b (maximum l k - 1 - b)) ∧
      t.getReg .x14 = word (maximum l k - 1 - b) ∧ t.mem = s.mem ∧
      RegsPreserved [.x11, .x14] s t := by
  let m := maximum l k - 1 - b
  let u := reflectBlock.res.toState s
  have hsu := symRun_sound reflectBlock codeAt_verify_block_2ad0 s hpc (by
    simp [reflectBlock.res, Result.obligs, Oblig.all])
  have hm := rowMaximum_small l k hk
  have h14 : u.getReg .x14 = word m := by
    change BinOp.eval (.w .add) (s.getReg .x10) (s.getReg .x13 ^^^ 0xffffffffffffffff#64) = _
    rw [h10, h13]
    have he : word b ^^^ 0xffffffffffffffff#64 = ~~~word b := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
        show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.getLsbD_allOnes,
        Bool.xor_true]
    rw [he]
    exact w_reflect _ _ hb (by omega)
  have hc : (s.getReg .x13).ult (u.getReg .x14) = true ↔ b < m := by
    rw [h13, h14, BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by dsimp [m]; omega)]
  have hr : RegsPreserved [.x11, .x14] s u :=
    SymState.regsPreserved (st := reflectBlock.res.st) rfl s _
  by_cases h : b < m
  · have hup : u.pc = 0x2ae4#64 := by
      change (if (s.getReg .x13).ult (u.getReg .x14) then 0x2ae4#64 else 0x2ae0#64) = _
      rw [hc.mpr h]
      rfl
    refine ⟨4, by decide, u, hsu, hup, ?_, h14, rfl, hr⟩
    change s.getReg .x13 = word (min b m)
    rw [h13, Nat.min_eq_left (by omega)]
  · have hup : u.pc = 0x2ae0#64 := by
      change (if (s.getReg .x13).ult (u.getReg .x14) then 0x2ae4#64 else 0x2ae0#64) = _
      rw [Bool.eq_false_iff.mpr (mt hc.mp h)]
      rfl
    let t := loweredBlock.res.toState u
    have hut := symRun_sound loweredBlock codeAt_verify_block_2ae0 u hup (by
      simp [loweredBlock.res, Result.obligs, Oblig.all])
    refine ⟨5, le_rfl, t, hsu.trans hut, rfl, ?_, h14, rfl, ?_⟩
    · change u.getReg .x14 = word (min b m)
      rw [h14, Nat.min_eq_right (by omega)]
    · exact hr.trans (SymState.regsPreserved (st := loweredBlock.res.st) rfl u _)
        (fun _ x => x) (fun _ x => x)

private theorem image_slice32 (a off : Nat) (ha : VerifyAccHtCdfRows.dataBase ≤ a) (ho : off ≤ 4) :
    (word (imageNat a 8)).extractLsb' (8 * off) 32 = BitVec.ofNat 32 (imageNat (a + off) 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := image_bit a 8 (8 * off + i) (by omega) (by decide)
  have hc := image_bit (a + off) 4 i hi (by decide)
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    show 8 * off + i < 64 by omega, hb, hc]
  apply congrArg dataBit
  change 0xfdef90 ≤ a at ha
  change 8 * (a - 0xfdef90) + (8 * off + i) = 8 * (a + off - 0xfdef90) + i
  omega

private theorem imageNat_lt (a n : Nat) : imageNat a n < 2 ^ (8 * n) := by
  unfold imageNat
  unfold chunkSlice
  exact Nat.mod_lt _ (by positivity)

private theorem u_extend (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem row_load (s : MachineState) (hro : RodataAt verifyImage s) (a : Nat)
    (ha : VerifyAccHtCdfRows.dataBase ≤ a) (hal : a % 8 = 0) (hend : a + 8 ≤ 0xfffff7)
    (j : Fin 2) :
    extractWord32 (s.getMem (word a)) j.val = BitVec.ofNat 32 (imageNat (a + 4 * j.val) 4) := by
  have hw := VerifyAccHtCdfMemory.aligned_word s hro a ha hal hend
  have he (x : Word) : extractWord32 x j.val = x.extractLsb' (8 * (4 * j.val)) 32 := by
    fin_cases j <;> rfl
  rw [he, hw]
  exact image_slice32 a (4 * j.val) ha (by have := j.isLt; omega)

private theorem mul_word (a b : Nat) : word a * word b = word (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem low32_word (a : Nat) (ha : a < 2 ^ 32) : word a <<< 32 >>> 32 = word a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem entry_location (l : Fin 4) (k i : Nat) (hk : 0 < k) (hL : k < htL l)
    (hi : firstIndex l k ≤ i) (hI : i ≤ lastIndex l k) :
    VerifyAccHtCdfRows.dataBase ≤ entryAddress l k i ∧ entryAddress l k i + (if 8 < size l k then 24 else 16) ≤ 0xfffff7 ∧
    (i - first l k) * size l k < 2 ^ 32 := by
  obtain ⟨⟨hs, _, _, hbound⟩, hfirst, _, _⟩ := VerifyAccHtCdfTable.row_spec l k hk hL
  have he := Nat.mul_le_mul_right (size l k) (show i - first l k ≤ lastIndex l k - firstIndex l k by omega)
  rw [Nat.add_mul, Nat.one_mul] at hbound
  simp only [entryAddress, entriesBase, VerifyAccHtCdfRows.dataBase]
  change 0xfdffe0 + offset l k + ((lastIndex l k - firstIndex l k) * size l k + size l k) + 16 ≤ _ at hbound
  refine ⟨by omega, ?_, by omega⟩
  split <;> omega

/-- Resolve the row metadata to the address and byte width of a packed CDF entry. -/
theorem address (s : MachineState) (l : Fin 4) (k i : Nat)
    (hk : 0 < k) (hL : k < htL l) (hi : firstIndex l k ≤ i) (hI : i ≤ lastIndex l k)
    (hpc : s.pc = 0x2ae4#64) (h11 : s.getReg .x11 = word i)
    (h12 : s.getReg .x12 = word (rowAddress l k)) (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 13 16 t ∧
      t.pc = (if 8 < size l k then 0x2b70#64 else 0x2b18#64) ∧
      t.getReg .x10 = word (size l k) ∧ t.getReg .x11 = word (entryAddress l k i) ∧
      t.mem = s.mem ∧ RegsPreserved [.x10, .x11, .x15, .x16] s t := by
  let a := rowAddress l k
  have ha : 0xfdef90 ≤ a ∧ a + 16 ≤ 0xfffff7 ∧ a % 8 = 0 := by
    have hl := l.isLt
    have hkb := hL.trans_le (htL_le_23 l)
    dsimp [a, rowAddress, rowsBase]
    omega
  have hv (o : Nat) (ho : o % 4 = 0) (h₀ : o ≤ 8) :
      accessValid (s.getReg .x12 + word o) 4 = true := by
    rw [h12, bv_ofNat_add]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega : a + o < 2 ^ 64)]
      change _ ≤ 2 ^ 24
      omega
    · rw [bv_ofNat_toNat_of_lt (by omega : a + o < 2 ^ 64)]
      omega
  have hAlign : (s.getReg .x12).toNat % 8 = 0 := by
    rw [h12, bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
    exact ha.2.2
  have ho : addressBlock.res.obligs s := by
    simp only [addressBlock.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hv 0 (by decide) (by decide), hv 8 (by decide) (by decide), hAlign,
      hv 4 (by decide) (by decide)⟩
  let t := addressBlock.res.toState s
  have hst := symRun_sound addressBlock codeAt_verify_block_2ae4 s hpc ho
  obtain ⟨⟨hs, hsize, _, _⟩, hfirst, _, _⟩ := VerifyAccHtCdfTable.row_spec l k hk hL
  have hiFirst : first l k ≤ i := hfirst ▸ hi
  have hFirstSize : first l k ≤ 506 := by
    rw [hfirst]
    exact (Nat.min_le_left ..).trans ((Nat.sub_le ..).trans (by fin_cases l <;> decide))
  have hloadFirst : (extractWord32 (s.getMem (s.getReg .x12)) 1).signExtend 64 = word (first l k) := by
    have he := row_load s hro a ha.1 ha.2.2 (by omega) 1
    change extractWord32 (s.getMem (word (rowAddress l k))) 1 = BitVec.ofNat 32 (first l k) at he
    rw [h12, he]
    exact w_extend _ (by change first l k < 2 ^ 31; omega)
  have hloadSize : (extractWord32 (s.getMem (s.getReg .x12 + 8#64)) 0).zeroExtend 64 = word (size l k) := by
    have he := row_load s hro (a + 8) (show 0xfdef90 ≤ _ by omega) (by omega) (by omega) 0
    change extractWord32 (s.getMem (word (rowAddress l k + 8))) 0 = BitVec.ofNat 32 (size l k) at he
    rw [h12, ← show word 8 = 8#64 from rfl, bv_ofNat_add, he]
    exact u_extend _ (by change size l k < 2 ^ 32; omega)
  have hloadOffset : (extractWord32 (s.getMem (s.getReg .x12)) 0).zeroExtend 64 = word (offset l k) := by
    have he := row_load s hro a ha.1 ha.2.2 (by omega) 0
    change extractWord32 (s.getMem (word (rowAddress l k))) 0 = BitVec.ofNat 32 (offset l k) at he
    rw [h12, he]
    exact u_extend _ (imageNat_lt _ 4)
  have hidx : i ≤ 1518 := by
    have hm := rowMaximum_small l k hL
    unfold lastIndex at hI
    have hp := hI.trans (Nat.min_le_right ..)
    omega
  have hprod := (entry_location l k i hk hL hi hI).2.2
  have ht10 : t.getReg .x10 = word (size l k) := hloadSize
  have ht11 : t.getReg .x11 = word (entryAddress l k i) := by
    change ((extractWord32 (s.getMem (s.getReg .x12)) 0).zeroExtend 64 + 0xfdffe0#64 +
      (((s.getReg .x11 - (extractWord32 (s.getMem (s.getReg .x12)) 1).signExtend 64) *
        (extractWord32 (s.getMem (s.getReg .x12 + 8#64)) 0).zeroExtend 64) <<< 32 >>> 32)) = _
    rw [hloadOffset, hloadFirst, hloadSize, h11, bv_ofNat_sub hiFirst (by omega), mul_word,
      low32_word _ hprod, BitVec.add_comm (word (offset l k)) 0xfdffe0#64,
      ← show word entriesBase = 0xfdffe0#64 from rfl, bv_ofNat_add, bv_ofNat_add]
    rfl
  have htp : t.pc = if 8 < size l k then 0x2b70#64 else 0x2b18#64 := by
    change (if (8#64 : Word).ult (t.getReg .x10) then 0x2b70#64 else 0x2b18#64) = _
    rw [ht10]
    have hb : (8#64 : Word).ult (word (size l k)) = true ↔ 8 < size l k := by
      simp only [BitVec.ult_iff_toNat_lt, show (8#64 : Word).toNat = 8 from rfl,
        bv_ofNat_toNat_of_lt (show size l k < 2 ^ 64 by omega)]
    by_cases h : 8 < size l k
    · rw [if_pos h, hb.mpr h]; rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr (mt hb.mp h)]; rfl
  exact ⟨t, hst, htp, ht10, ht11, rfl,
    SymState.regsPreserved (st := addressBlock.res.st) rfl s _⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup
