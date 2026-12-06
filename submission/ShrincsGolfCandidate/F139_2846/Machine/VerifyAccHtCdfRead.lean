import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRows (imageNat)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup (word)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory (unaligned unaligned_word)
open private imageNat_lt from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfLookup
open private image_bit dataBit from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfMemory

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x15, .x16, .x17]

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev shift (a : Nat) := 8 * (a % 8)
abbrev floor (a : Nat) := a - a % 8
abbrev crop (x : Word) (n : Nat) := word (x.toNat % 2 ^ (8 * n))

private theorem aligned_address (a : Nat) (ha : a < 2 ^ 64) :
    word a &&& 0xfffffffffffffff8#64 = word (floor a) := by
  change alignToDword (word a) = _
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by dsimp [floor]; omega)]

private theorem shift_address (a : Nat) (ha : a < 2 ^ 64) :
    word a <<< 61 >>> 58 = word (shift a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by dsimp [shift]; omega)]
  dsimp [shift]
  omega

private theorem load_valid (a off : Nat) (ho : off = 0 ∨ off = 8) (ha : a + 16 ≤ 0xfffff7) :
    accessValid (word (floor a) + word off) 8 = true := by
  rw [bv_ofNat_add]
  have h : floor a + off < 2 ^ 64 := by dsimp [floor]; omega
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt h]
    change _ ≤ 2 ^ 24
    dsimp [floor]
    omega
  · rw [bv_ofNat_toNat_of_lt h]
    dsimp [floor]
    omega

private theorem validity (s : MachineState) (a : Nat) (r : Reg)
    (hr : s.getReg r = word (floor a)) (ha : a + 16 ≤ 0xfffff7) :
    accessValid (s.getReg r + 8#64) 8 = true := by
  rw [hr]
  exact load_valid a 8 (Or.inr rfl) ha

private theorem shifted_word (s : MachineState) (a : Nat) (ha : a + 16 ≤ 0xfffff7)
    (hf : a % 8 ≠ 0) :
    BinOp.eval .srl (s.getMem (word (floor a))) (word (shift a)) |||
      BinOp.eval .sll (s.getMem (word (floor a) + 8#64)) (0#64 - word (shift a)) = unaligned s a := by
  have hs : shift a < 64 := by dsimp [shift]; omega
  have hp : (0#64 - word (shift a)).toNat % 64 = 64 - shift a := by
    simp only [BitVec.toNat_sub, show (0#64 : Word).toNat = 0 from rfl,
      bv_ofNat_toNat_of_lt (by omega : shift a < 2 ^ 64)]
    dsimp [shift] at *
    omega
  simp only [unaligned, hf, if_false, BinOp.eval, bv_ofNat_toNat_of_lt (by omega : shift a < 2 ^ 64),
    Nat.mod_eq_of_lt hs, hp, floor, shift, ← show word 8 = 8#64 from rfl, bv_ofNat_add]

private theorem crop_machine (x : Word) (n : Nat) (hn : 0 < n) (hN : n ≤ 8) :
    BinOp.eval .srl (BinOp.eval .sll x (0#64 - (word n <<< 3))) (0#64 - (word n <<< 3)) = crop x n := by
  have hshift : (0#64 - (word n <<< 3)).toNat % 64 = 64 - 8 * n := by
    interval_cases n <;> decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.eval, hshift, bv_shl_shr_toNat _ _ (by omega : 64 - 8 * n < 64)]
  rw [show 64 - (64 - 8 * n) = 8 * n by omega]
  exact (bv_ofNat_toNat_of_lt ((Nat.mod_le ..).trans_lt x.isLt)).symm

private theorem assembled (a n : Nat) (ha : 0xfdef90 ≤ a) (hn : 0 < n) (hN : n ≤ 16) :
    ((if n ≤ 8 then 0#64 else crop (word (imageNat (a + 8) 8)) (n - 8)) ++
      (if n ≤ 8 then crop (word (imageNat a 8)) n else word (imageNat a 8))) =
        BitVec.ofNat 128 (imageNat a n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases hn8 : n ≤ 8
  · rw [if_pos hn8, if_pos hn8]
    by_cases h64 : i < 64
    · have he := image_bit a 8 i h64 (by decide)
      simp only [h64, if_true, crop, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat, hi, decide_true, Bool.true_and,
        Nat.testBit_mod_two_pow, he]
      by_cases hin : i < 8 * n
      · simp only [hin, decide_true, Bool.true_and, image_bit a n i hin hN]
      · simp only [hin, decide_false, Bool.false_and]
        symm
        exact Nat.testBit_lt_two_pow ((imageNat_lt a n).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · have hzero : (0 : Nat).testBit (i - 64) = false := Nat.testBit_lt_two_pow (by positivity)
      simp only [h64, if_false, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        BitVec.toNat_ofNat, Nat.zero_mod, hzero, Bool.and_false]
      symm
      change (imageNat a n).testBit i = false
      exact Nat.testBit_lt_two_pow ((imageNat_lt a n).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega : 8 * n ≤ i)))
  · rw [if_neg hn8, if_neg hn8]
    by_cases h64 : i < 64
    · have hin : i < 8 * n := by omega
      simp only [h64, if_true, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
        image_bit a 8 i h64 (by decide), image_bit a n i hin hN]
    · have hij : i - 64 < 64 := by omega
      have he := image_bit (a + 8) 8 (i - 64) hij (by decide)
      simp only [h64, if_false, crop, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat, hi, hij, decide_true, Bool.true_and,
        Nat.testBit_mod_two_pow, he]
      by_cases hin : i < 8 * n
      · simp only [show i - 64 < 8 * (n - 8) by omega, decide_true, Bool.true_and, image_bit a n i hin hN]
        apply congrArg dataBit
        change 8 * (a + 8 - 0xfdef90) + (i - 64) = 8 * (a - 0xfdef90) + i
        omega
      · simp only [show ¬i - 64 < 8 * (n - 8) by omega, decide_false, Bool.false_and]
        symm
        exact Nat.testBit_lt_two_pow ((imageNat_lt a n).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))

shrincs_block narrowLoad := symRun {} verify_block_2b18 0x2b18#64 6
shrincs_block narrowJoin := symRun {} verify_block_2b2c 0x2b2c#64 6
shrincs_block narrowCrop := symRun {} verify_block_2b40 0x2b40#64 7
shrincs_block highLoad := symRun {} verify_block_2b70 0x2b70#64 7
shrincs_block highJoin := symRun {} verify_block_2b88 0x2b88#64 6
shrincs_block lowLoad := symRun {} verify_block_2b9c 0x2b9c#64 11
shrincs_block lowJoin := symRun {} verify_block_2bc4 0x2bc4#64 6

private theorem zero_test (a : Nat) (x : Word) (hx : x = word (shift a)) :
    (x == 0#64) = decide (a % 8 = 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, hx, ← BitVec.toNat_inj,
    bv_ofNat_toNat_of_lt (by dsimp [shift]; omega)]
  change 8 * (a % 8) = 0 ↔ a % 8 = 0
  omega

private theorem narrow_window (s : MachineState) (a : Nat) (ha : a + 16 ≤ 0xfffff7)
    (hp : s.pc = 0x2b18#64) (h11 : s.getReg .x11 = word a) :
    ∃ k ≤ 10, ∃ t, Steps verifyImage s k k t ∧ t.pc = 0x2b40#64 ∧
      t.getReg .x15 = unaligned s a ∧ t.mem = s.mem ∧
      RegsPreserved [.x11, .x15, .x16, .x17] s t := by
  let u := narrowLoad.res.toState s
  have had : s.getReg .x11 &&& 0xfffffffffffffff8#64 = word (floor a) := by
    rw [h11, aligned_address _ (by omega)]
  have hs := symRun_sound narrowLoad codeAt_verify_block_2b18 s hp (by
    simp only [narrowLoad.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, had]
    simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using load_valid a 0 (Or.inl rfl) ha)
  have hu16 : u.getReg .x16 = word (floor a) := had
  have hu15 : u.getReg .x15 = s.getMem (word (floor a)) := congrArg s.getMem had
  have hu11 : u.getReg .x11 = word (shift a) := by
    change s.getReg .x11 <<< 61 >>> 58 = _
    rw [h11, shift_address _ (by omega)]
  have hup : u.pc = if a % 8 = 0 then 0x2b40#64 else 0x2b2c#64 := by
    change (if u.getReg .x11 == 0#64 then 0x2b40#64 else 0x2b2c#64) = _
    rw [zero_test a _ hu11]
    simp only [decide_eq_true_eq]
  have hur : RegsPreserved [.x11, .x15, .x16, .x17] s u :=
    SymState.regsPreserved (st := narrowLoad.res.st) rfl s _
  by_cases hz : a % 8 = 0
  · exact ⟨5, by decide, u, hs, hup.trans (if_pos hz), by simpa only [unaligned, hz, if_true, floor] using hu15,
      rfl, hur⟩
  · let t := narrowJoin.res.toState u
    have hut := symRun_sound narrowJoin codeAt_verify_block_2b2c u (hup.trans (if_neg hz)) (by
      simp only [narrowJoin.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        List.all_cons, List.all_nil, Bool.and_true]
      exact validity u a .x16 hu16 ha)
    refine ⟨10, le_rfl, t, hs.trans hut, rfl, ?_, rfl, hur.trans
      (SymState.regsPreserved (st := narrowJoin.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
    change BinOp.eval .sll (u.getMem (u.getReg .x16 + 8#64)) (0#64 - u.getReg .x11) |||
      BinOp.eval .srl (u.getReg .x15) (u.getReg .x11) = _
    have hmem (p : Word) : u.getMem p = s.getMem p := rfl
    rw [hu16, hmem, hu15, hu11, BitVec.or_comm]
    exact shifted_word s a ha hz

/-- Load a CDF entry occupying at most one word. -/
theorem narrow (s : MachineState) (a n : Nat) (ha : 0xfdef90 ≤ a) (hend : a + 16 ≤ 0xfffff7)
    (hn : 0 < n) (hN : n ≤ 8) (hp : s.pc = 0x2b18#64)
    (h10 : s.getReg .x10 = word n) (h11 : s.getReg .x11 = word a) (hro : RodataAt verifyImage s) :
    ∃ k ≤ 16, ∃ t, Steps verifyImage s k k t ∧ t.pc = 0x2bd8#64 ∧
      VerifyAccRankWords.pair t .x10 .x11 = BitVec.ofNat 128 (imageNat a n) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  obtain ⟨k, hk, u, hsu, hup, hu15, hum, hur⟩ := narrow_window s a hend hp h11
  let t := narrowCrop.res.toState u
  have hut := symRun_sound narrowCrop codeAt_verify_block_2b40 u hup (by
    simp [narrowCrop.res, Result.obligs, Oblig.all])
  refine ⟨k + 6, by omega, t, hsu.trans hut, rfl, ?_, by exact hum, ?_⟩
  · change ((0#64 : Word) ++ (BinOp.eval .srl (BinOp.eval .sll (u.getReg .x15)
      (0#64 - (u.getReg .x10 <<< 3))) (0#64 - (u.getReg .x10 <<< 3))) : BitVec 128) =
      BitVec.ofNat 128 (imageNat a n)
    rw [hu15, hur .x10 (by decide), h10, crop_machine _ _ hn hN, unaligned_word s hro a ha hend]
    simpa only [hN, if_true] using assembled a n ha hn (by omega)
  · exact hur.trans (SymState.regsPreserved (st := narrowCrop.res.st)
      (clob := clobbers) rfl u _) (by decide) (fun _ h => h)

private theorem high_window (s : MachineState) (a : Nat) (ha : a + 24 ≤ 0xfffff7)
    (hp : s.pc = 0x2b70#64) (h11 : s.getReg .x11 = word a) :
    ∃ k ≤ 11, ∃ t, Steps verifyImage s k k t ∧ t.pc = 0x2b9c#64 ∧
      t.getReg .x15 = unaligned s (a + 8) ∧ t.mem = s.mem ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t := by
  let u := highLoad.res.toState s
  have ha8 : s.getReg .x11 + 8#64 = word (a + 8) := by
    rw [h11]
    exact bv_ofNat_add a 8
  have had : (s.getReg .x11 + 8#64) &&& 0xfffffffffffffff8#64 = word (floor (a + 8)) := by
    rw [ha8, aligned_address _ (by omega)]
  have hs := symRun_sound highLoad codeAt_verify_block_2b70 s hp (by
    simp only [highLoad.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, had]
    simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using load_valid (a + 8) 0 (Or.inl rfl) (by omega))
  have hu16 : u.getReg .x16 = word (floor (a + 8)) := had
  have hu15 : u.getReg .x15 = s.getMem (word (floor (a + 8))) := congrArg s.getMem had
  have hu17 : u.getReg .x17 = word (shift (a + 8)) := by
    change (s.getReg .x11 + 8#64) <<< 61 >>> 58 = _
    rw [ha8, shift_address _ (by omega)]
  have hup : u.pc = if (a + 8) % 8 = 0 then 0x2b9c#64 else 0x2b88#64 := by
    change (if u.getReg .x17 == 0#64 then 0x2b9c#64 else 0x2b88#64) = _
    rw [zero_test _ _ hu17]
    simp only [decide_eq_true_eq]
  have hur : RegsPreserved [.x5, .x15, .x16, .x17] s u :=
    SymState.regsPreserved (st := highLoad.res.st) rfl s _
  by_cases hz : (a + 8) % 8 = 0
  · exact ⟨6, by decide, u, hs, hup.trans (if_pos hz), by simpa only [unaligned, hz, if_true, floor] using hu15,
      rfl, hur⟩
  · let t := highJoin.res.toState u
    have hut := symRun_sound highJoin codeAt_verify_block_2b88 u (hup.trans (if_neg hz)) (by
      simp only [highJoin.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        List.all_cons, List.all_nil, Bool.and_true]
      exact validity u (a + 8) .x16 hu16 (by omega))
    refine ⟨11, le_rfl, t, hs.trans hut, rfl, ?_, rfl, hur.trans
      (SymState.regsPreserved (st := highJoin.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
    change BinOp.eval .sll (u.getMem (u.getReg .x16 + 8#64)) (0#64 - u.getReg .x17) |||
      BinOp.eval .srl (u.getReg .x15) (u.getReg .x17) = _
    have hmem (p : Word) : u.getMem p = s.getMem p := rfl
    rw [hu16, hmem, hu15, hu17, BitVec.or_comm]
    exact shifted_word s (a + 8) (by omega) hz

private theorem crop_high (x : Word) (n : Nat) (hn : 8 < n) (hN : n ≤ 16) :
    BinOp.eval .srl (BinOp.eval .sll x (128#64 - (word n <<< 3))) (128#64 - (word n <<< 3)) =
      crop x (n - 8) := by
  have hshift : (128#64 - (word n <<< 3)).toNat % 64 =
      (0#64 - (word (n - 8) <<< 3)).toNat % 64 := by
    interval_cases n <;> decide
  have hc := crop_machine x (n - 8) (by omega) (by omega)
  simpa only [BinOp.eval, hshift] using hc

/-- Load the low word and the cropped high word of a wide CDF entry. -/
theorem wide (s : MachineState) (a n : Nat) (ha : 0xfdef90 ≤ a) (hend : a + 24 ≤ 0xfffff7)
    (hn : 8 < n) (hN : n ≤ 16) (hp : s.pc = 0x2b70#64)
    (h10 : s.getReg .x10 = word n) (h11 : s.getReg .x11 = word a) (hro : RodataAt verifyImage s) :
    ∃ k ≤ 26, ∃ t, Steps verifyImage s k k t ∧ t.pc = 0x2bd8#64 ∧
      VerifyAccRankWords.pair t .x10 .x11 = BitVec.ofNat 128 (imageNat a n) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  obtain ⟨k, hk, v, hsv, hvp, hv15, hvm, hvr⟩ := high_window s a hend hp h11
  let u := lowLoad.res.toState v
  have hv11 := (hvr .x11 (by decide)).trans h11
  have had : v.getReg .x11 &&& 0xfffffffffffffff8#64 = word (floor a) := by
    rw [hv11, aligned_address _ (by omega)]
  have hvu := symRun_sound lowLoad codeAt_verify_block_2b9c v hvp (by
    simp only [lowLoad.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, had]
    simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using load_valid a 0 (Or.inl rfl) (by omega))
  have hu16 : u.getReg .x16 = word (floor a) := had
  have hmem (p : Word) : v.getMem p = s.getMem p := by simp only [MachineState.getMem, hvm]
  have hu10 : u.getReg .x10 = s.getMem (word (floor a)) := (congrArg v.getMem had).trans (hmem _)
  have hu15 : u.getReg .x15 = word (shift a) := by
    change v.getReg .x11 <<< 61 >>> 58 = _
    rw [hv11, shift_address _ (by omega)]
  have hu11 : u.getReg .x11 = crop (unaligned s (a + 8)) (n - 8) := by
    change BinOp.eval .srl (BinOp.eval .sll (v.getReg .x15) (128#64 - (v.getReg .x10 <<< 3)))
      (128#64 - (v.getReg .x10 <<< 3)) = _
    rw [hv15, hvr .x10 (by decide), h10]
    exact crop_high _ _ hn hN
  have hup : u.pc = if a % 8 = 0 then 0x2bd8#64 else 0x2bc4#64 := by
    change (if u.getReg .x15 == 0#64 then 0x2bd8#64 else 0x2bc4#64) = _
    rw [zero_test _ _ hu15]
    simp only [decide_eq_true_eq]
  have hur : RegsPreserved clobbers s u := hvr.trans
    (SymState.regsPreserved (st := lowLoad.res.st) (clob := clobbers) rfl v _)
    (by decide) (fun _ h => h)
  have heng (low : Word) (he : low = unaligned s a) :
      u.getReg .x11 ++ low = BitVec.ofNat 128 (imageNat a n) := by
    rw [hu11, he, unaligned_word s hro (a + 8) (show 0xfdef90 ≤ _ by omega) (by omega),
      unaligned_word s hro a ha (by omega)]
    simpa only [if_neg (Nat.not_le.mpr hn)] using assembled a n ha (by omega) hN
  by_cases hz : a % 8 = 0
  · refine ⟨k + 10, by omega, u, hsv.trans hvu, hup.trans (if_pos hz), heng _ ?_, hvm, hur⟩
    simpa only [unaligned, hz, if_true, floor] using hu10
  · let t := lowJoin.res.toState u
    have hut := symRun_sound lowJoin codeAt_verify_block_2bc4 u (hup.trans (if_neg hz)) (by
      simp only [lowJoin.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        List.all_cons, List.all_nil, Bool.and_true]
      exact validity u a .x16 hu16 (by omega))
    refine ⟨k + 15, by omega, t, (hsv.trans hvu).trans hut, rfl, heng _ ?_, hvm, hur.trans
      (SymState.regsPreserved (st := lowJoin.res.st) rfl u _) (fun _ h => h) (fun _ h => h)⟩
    change BinOp.eval .sll (u.getMem (u.getReg .x16 + 8#64)) (0#64 - u.getReg .x15) |||
      BinOp.eval .srl (u.getReg .x10) (u.getReg .x15) = _
    have hum (p : Word) : u.getMem p = s.getMem p := hmem p
    rw [hu16, hum, hu10, hu15, BitVec.or_comm]
    exact shifted_word s a (by omega) hz

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtCdfRead
