import ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof

/-!
# `M167_2832` `H_msg` Field Decoder Proof (`VfDecodeHMsgProof.lean`)

Proves `decodeHMsgFields_spec` (`CODE_decode_hmsg_fields`, 103 insns, `262` steps / `295` cycles,
writes only `[(0x10e0, 0x1240)]`): produces `DigestInMem t (mkGoodDigestOfAns hAns) carryMsg`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem hmsg_or_pos_pack (lf0 lf1 lf2 lf3 : Nat)
    (h0 : lf0 < 960) (h1 : lf1 < 960) (h2 : lf2 < 512) (h3 : lf3 < 422) :
    (((BitVec.ofNat 64 lf0 ||| (BitVec.ofNat 64 lf1 <<< 10)) |||
      (BitVec.ofNat 64 lf2 <<< 20)) ||| (BitVec.ofNat 64 lf3 <<< 29)) =
      BitVec.ofNat 64 (lf0 + lf1 * 2 ^ 10 + lf2 * 2 ^ 20 + lf3 * 2 ^ 29) := by
  rw [bv_or_shift_eq_add (by omega : lf0 < 2 ^ 10) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : lf0 + lf1 * 2 ^ 10 < 2 ^ 20) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : lf0 + lf1 * 2 ^ 10 + lf2 * 2 ^ 20 < 2 ^ 29) (by decide) (by omega)]

private theorem hmsg_posHi_div31_div31 (posHi : Nat) :
    (posHi / 30) / 30 = posHi / (30 * 30) := by
  rw [Nat.div_div_eq_div_mul]

private theorem hmsg_rks_div248 (rem58 : Nat) :
    ((rem58 % HMSG_M1_BASE) / HMSG_POS_ODD) / BGS_N0 =
      (((rem58 % HMSG_M1_BASE) / HMSG_POS_ODD) / BGS_N0) % BGS_NL := by
  set v := rem58 % HMSG_M1_BASE
  have hlt : v < HMSG_M1_BASE := Nat.mod_lt _ (by decide)
  have hmb : HMSG_M1_BASE = 189900 * 512 * 512 := by decide
  have hpo : HMSG_POS_ODD = 189900 := rfl
  have hn0 : BGS_N0 = 512 := rfl
  have hnl : BGS_NL = 512 := rfl
  rw [hmb] at hlt
  rw [hpo, hn0, hnl, Nat.mod_eq_of_lt (by omega)]

/-! ### Symbolic Blocks for `CODE_decode_hmsg_fields` (`0x14a4`, 109 insns) -/

private def dhfB0 : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 0 19
private def dhfB1 : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 19 24
private def dhfB2 : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 43 8
private def dhfLfLoop : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 51 5
private def dhfB3 : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 56 12
private def dhfOwLoop : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 68 8
private def dhfB4a : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 76 7
private def dhfB4b : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 83 5
private def dhfRk2Loop : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 88 5
private def dhfB5 : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 93 3
private def dhfRk3Loop : List (BitVec 32) := sliceCode CODE_decode_hmsg_fields 96 5

shrincs_block dhfSym0   := symRun {} dhfB0      0x1000#64 24
shrincs_block dhfSym1   := symRun {} dhfB1      0x1000#64 28
shrincs_block dhfSym2   := symRun {} dhfB2      0x1000#64 14
shrincs_block dhfSymLf  := symRun {} dhfLfLoop  0x1000#64 8
shrincs_block dhfSym3   := symRun {} dhfB3      0x1000#64 20
shrincs_block dhfSymOw  := symRun {} dhfOwLoop  0x1000#64 12
shrincs_block dhfSym4a  := symRun {} dhfB4a     0x1000#64 10
shrincs_block dhfSym4b  := symRun {} dhfB4b     0x1000#64 10
shrincs_block dhfSymRk2 := symRun {} dhfRk2Loop 0x1000#64 8
shrincs_block dhfSym5   := symRun {} dhfB5      0x1000#64 6
shrincs_block dhfSymRk3 := symRun {} dhfRk3Loop 0x1000#64 8

private theorem dhfIndep0   : allPcIndep dhfB0      = true := rfl
private theorem dhfIndep1   : allPcIndep dhfB1      = true := rfl
private theorem dhfIndep2   : allPcIndep dhfB2      = true := rfl
private theorem dhfIndepLf  : allPcIndep dhfLfLoop  = true := rfl
private theorem dhfIndep3   : allPcIndep dhfB3      = true := rfl
private theorem dhfIndepOw  : allPcIndep dhfOwLoop  = true := rfl
private theorem dhfIndep4a  : allPcIndep dhfB4a     = true := rfl
private theorem dhfIndep4b  : allPcIndep dhfB4b     = true := rfl
private theorem dhfIndepRk2 : allPcIndep dhfRk2Loop = true := rfl
private theorem dhfIndep5   : allPcIndep dhfB5      = true := rfl
private theorem dhfIndepRk3 : allPcIndep dhfRk3Loop = true := rfl

private theorem dhfMem4b : dhfSym4b.res.st.mem = [] := rfl
private theorem dhfMem5  : dhfSym5.res.st.mem  = [] := rfl

/-- Loop 1 (`dhf_lf_loop`, `[54..58]`): unpacks `leaves[0..8]` from `w0 >>> 24`. -/
private theorem dhf_lf_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields) (w0 : Word) :
    ∀ (rem r : Nat) (_hr : r + (rem + 1) = 9) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 51) →
      s.getReg .x30 = BitVec.ofNat 64 (w0.toNat / 2 ^ (24 + 4 * r)) →
      s.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * r) →
      s.getReg .x14 = ADDR_LEAVES + 72#64 →
      ∃ t : MachineState,
        Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 56) ∧
        t.getReg .x31 = ADDR_LEAVES + 72#64 ∧
        (∀ j < rem + 1, t.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + j))) =
          BitVec.ofNat 64 ((w0.toNat / 2 ^ (24 + 4 * (r + j))) % 16)) ∧
        RegsPreserved [.x15, .x30, .x31] s t ∧
        MemEqOutside [(0x1120 + 8 * r, 0x1168)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro r hr s hpc hx30 hx31 hx14
    have haddr_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1120 + 8 * r := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) dhfLfLoop := by
      simpa [dhfLfLoop] using CodeAt.sub hcode 51 5 (by decide)
    have hobl : dhfSymLf.res.obligs s := by
      simp only [Result.obligs, dhfSymLf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hst := symRun_reloc dhfSymLf dhfIndepLf hsub s hpc hobl
    set t := dhfSymLf.res.st.toState s _ with ht
    have hnext31 : ADDR_LEAVES + BitVec.ofNat 64 (8 * r) + 8#64 = ADDR_LEAVES + 72#64 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (ADDR_LEAVES + 72#64).ult (ADDR_LEAVES + 72#64) = false := by simp [BitVec.ult]
    have hw0_lt : w0.toNat / 2 ^ (24 + 4 * r) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt
    refine ⟨t, Steps.of_eq hst (by simp [dhfSymLf.res]) (by simp [dhfSymLf.res]),
      by simp only [ht, SymState.toState_pc, dhfSymLf.res, E.eval, BinOp.eval, CmpOp.eval,
           hx31, hx14, hnext31, hultF, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, dhfSymLf.res, RegFile.get, E.eval, BinOp.eval, hx31, hnext31],
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, SymState.toState_getMem, dhfSymLf.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx30, hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl]
        rw [bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt hw0_lt]; rfl,
      SymState.regsPreserved (by decide) s _,
      fun a ha => by
        have h0 := ha (0x1120 + 8 * r, 0x1168) (by simp)
        rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
          intro kv hkv; simp only [dhfSymLf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hx31, show signExtend12 0#12 = 0#64 from rfl,
            BitVec.add_zero, haddr_toNat] at h1; omega)]⟩
  | succ rem ih =>
    intro r hr s hpc hx30 hx31 hx14
    have haddr_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1120 + 8 * r := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) dhfLfLoop := by
      simpa [dhfLfLoop] using CodeAt.sub hcode 51 5 (by decide)
    have hobl : dhfSymLf.res.obligs s := by
      simp only [Result.obligs, dhfSymLf.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hst := symRun_reloc dhfSymLf dhfIndepLf hsub s hpc hobl
    set u1 := dhfSymLf.res.st.toState s _ with hu1
    have hnext31 : ADDR_LEAVES + BitVec.ofNat 64 (8 * r) + 8#64 =
        ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8 * r + 8 = 8 * (r + 1) by omega]
    have hnext_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1))).toNat = 0x1120 + 8 * (r + 1) := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hultT : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1))).ult (ADDR_LEAVES + 72#64) = true := by
      rw [bv_ult_eq, hnext_toNat, show (ADDR_LEAVES + 72#64).toNat = 0x1168 from rfl, decide_eq_true (by omega)]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 51) := by
      simp only [hu1, SymState.toState_pc, dhfSymLf.res, E.eval, BinOp.eval, CmpOp.eval,
        hx31, hx14, hnext31, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hw0_lt : w0.toNat / 2 ^ (24 + 4 * r) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt
    have hu1_30 : u1.getReg .x30 = BitVec.ofNat 64 (w0.toNat / 2 ^ (24 + 4 * (r + 1))) := by
      simp only [hu1, SymState.toState_getReg, dhfSymLf.res, RegFile.get, E.eval, BinOp.eval,
        hx30, show (4#64 : Word).toNat % 64 = 4 from rfl]
      rw [bv_shr_ofNat_eq _ 4 hw0_lt, Nat.div_div_eq_div_mul, ← pow_add,
        show 24 + 4 * r + 4 = 24 + 4 * (r + 1) by omega]
    have hu1_31 : u1.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1)) := by
      simp only [hu1, SymState.toState_getReg, dhfSymLf.res, RegFile.get, E.eval, BinOp.eval, hx31, hnext31]
    have hreg1 : RegsPreserved [.x15, .x30, .x31] s u1 := SymState.regsPreserved (by decide) s _
    have hu1_slot : u1.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) =
        BitVec.ofNat 64 ((w0.toNat / 2 ^ (24 + 4 * r)) % 16) := by
      simp only [hu1, SymState.toState_getMem, dhfSymLf.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx30, hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl]
      rw [bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt hw0_lt]; rfl
    have hmem1 : MemEqOutside [(0x1120 + 8 * r, 0x1120 + 8 * (r + 1))] s u1 := by
      intro a ha
      have h0 := ha (0x1120 + 8 * r, 0x1120 + 8 * (r + 1)) (by simp)
      rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dhfSymLf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx31, show signExtend12 0#12 = 0#64 from rfl,
          BitVec.add_zero, haddr_toNat] at h1; omega)]
    obtain ⟨t, hstT, htpc, ht31, htMem, hregT, hmemT⟩ :=
      ih (r + 1) (by omega) u1 hu1pc hu1_30 hu1_31 (by rw [hreg1 .x14 (by decide), hx14])
    refine ⟨t, Steps.of_eq (hst.trans hstT)
        (by simp [dhfSymLf.res]; omega) (by simp [dhfSymLf.res]; omega),
      htpc, ht31, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero]
        rw [hmemT _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_toNat]; omega)]
        exact hu1_slot
      | succ j' =>
        rw [show r + (j' + 1) = (r + 1) + j' by omega]
        exact htMem j' (by omega)
    · intro a ha
      have h0 := ha (0x1120 + 8 * r, 0x1168) (by simp)
      rw [hmemT a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
      exact hmem1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)

/-- Loop 2 (`dhf_ow_loop`, `[74..81]`): computes `owners[1..11]` from `uInit` and `leaves[0..10]`. -/
private theorem dhf_ow_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields) (gd : GoodDigest) :
    ∀ (rem r : Nat) (_hr : r + (rem + 1) = 11) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 68) →
      (∀ k < 11, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (gd.leaf k)) →
      s.getReg .x28 = BitVec.ofNat 64 (gd.owner r) →
      s.getReg .x30 = ADDR_OWNERS + BitVec.ofNat 64 (8 * r) →
      s.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * r) →
      s.getReg .x14 = ADDR_LEAVES + 88#64 →
      ∃ t : MachineState,
        Steps image s (8 * (rem + 1)) (8 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 76) ∧
        (∀ j < rem + 1, t.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1 + j))) =
          BitVec.ofNat 64 (gd.owner (r + 1 + j))) ∧
        RegsPreserved [.x15, .x28, .x30, .x31] s t ∧
        MemEqOutside [(0x1180 + 8 * (r + 1), 0x11e0)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro r hr s hpc hlf hx28 hx30 hx31 hx14
    have hlf_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1120 + 8 * r := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have how_next : ADDR_OWNERS + BitVec.ofNat 64 (8 * r) + 8#64 =
        ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8 * r + 8 = 8 * (r + 1) by omega]
    have how_toNat : (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1))).toNat = 0x1180 + 8 * (r + 1) := by
      rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hlf_next : ADDR_LEAVES + BitVec.ofNat 64 (8 * r) + 8#64 = ADDR_LEAVES + 88#64 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) dhfOwLoop := by
      simpa [dhfOwLoop] using CodeAt.sub hcode 68 8 (by decide)
    have hobl : dhfSymOw.res.obligs s := by
      simp only [Result.obligs, dhfSymOw.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx30, hx31, how_next, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [how_toNat]; unfold MEMORY_BYTES; omega) (by rw [how_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hlf_toNat]; unfold MEMORY_BYTES; omega) (by rw [hlf_toNat]; omega)⟩
    have hst := symRun_reloc dhfSymOw dhfIndepOw hsub s hpc hobl
    set t := dhfSymOw.res.st.toState s _ with ht
    have hultF : (ADDR_LEAVES + 88#64).ult (ADDR_LEAVES + 88#64) = false := by simp [BitVec.ult]
    have how_val : ((BitVec.ofNat 64 (gd.owner r) &&& BitVec.ofNat 64 (2 ^ 4 - 1)) <<< 4) |||
        BitVec.ofNat 64 (gd.leaf r) = BitVec.ofNat 64 (gd.owner (r + 1)) := by
      have ho_lt : gd.owner r < 256 := bgsOwnerOf_lt_256 gd.uInit gd.leaves0 r
      have hl_lt : gd.leaf r < 16 := by
        unfold GoodDigest.leaf; rw [dif_pos (by omega)]; exact (gd.leaves0 ⟨r, by omega⟩).isLt
      rw [bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt (by omega),
        bv_or_shift_eq_add_nat hl_lt (by decide) (by have := Nat.mod_lt (gd.owner r) (by decide : 0 < 16); omega)]
      congr 1
      conv_rhs => unfold GoodDigest.owner bgsOwnerOf; rw [dif_pos (by omega)]
      unfold GoodDigest.leaf; rw [dif_pos (by omega)]; rfl
    refine ⟨t, Steps.of_eq hst (by simp [dhfSymOw.res]) (by simp [dhfSymOw.res]),
      by simp only [ht, SymState.toState_pc, dhfSymOw.res, E.eval, BinOp.eval, CmpOp.eval,
           hx31, hx14, hlf_next, hultF, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; rw [Nat.add_zero]
        simp only [ht, SymState.toState_getMem, dhfSymOw.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx28, hx30, hx31, how_next, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl, hlf r (by omega), how_val],
      SymState.regsPreserved (by decide) s _,
      fun a ha => by
        have h0 := ha (0x1180 + 8 * (r + 1), 0x11e0) (by simp)
        rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
          intro kv hkv; simp only [dhfSymOw.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hx30, how_next,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, how_toNat] at h1; omega)]⟩
  | succ rem ih =>
    intro r hr s hpc hlf hx28 hx30 hx31 hx14
    have hlf_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1120 + 8 * r := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have how_next : ADDR_OWNERS + BitVec.ofNat 64 (8 * r) + 8#64 =
        ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8 * r + 8 = 8 * (r + 1) by omega]
    have how_toNat : (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1))).toNat = 0x1180 + 8 * (r + 1) := by
      rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hlf_next : ADDR_LEAVES + BitVec.ofNat 64 (8 * r) + 8#64 =
        ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8 * r + 8 = 8 * (r + 1) by omega]
    have hlf_next_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1))).toNat = 0x1120 + 8 * (r + 1) := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 68)) dhfOwLoop := by
      simpa [dhfOwLoop] using CodeAt.sub hcode 68 8 (by decide)
    have hobl : dhfSymOw.res.obligs s := by
      simp only [Result.obligs, dhfSymOw.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx30, hx31, how_next, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [how_toNat]; unfold MEMORY_BYTES; omega) (by rw [how_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hlf_toNat]; unfold MEMORY_BYTES; omega) (by rw [hlf_toNat]; omega)⟩
    have hst := symRun_reloc dhfSymOw dhfIndepOw hsub s hpc hobl
    set u1 := dhfSymOw.res.st.toState s _ with hu1
    have hultT : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1))).ult (ADDR_LEAVES + 88#64) = true := by
      rw [bv_ult_eq, hlf_next_toNat, show (ADDR_LEAVES + 88#64).toNat = 0x1178 from rfl, decide_eq_true (by omega)]
    have how_val : ((BitVec.ofNat 64 (gd.owner r) &&& BitVec.ofNat 64 (2 ^ 4 - 1)) <<< 4) |||
        BitVec.ofNat 64 (gd.leaf r) = BitVec.ofNat 64 (gd.owner (r + 1)) := by
      have ho_lt : gd.owner r < 256 := bgsOwnerOf_lt_256 gd.uInit gd.leaves0 r
      have hl_lt : gd.leaf r < 16 := by
        unfold GoodDigest.leaf; rw [dif_pos (by omega)]; exact (gd.leaves0 ⟨r, by omega⟩).isLt
      rw [bv_and_mask_eq _ 4 (by decide), bv_ofNat_toNat_of_lt (by omega),
        bv_or_shift_eq_add_nat hl_lt (by decide) (by have := Nat.mod_lt (gd.owner r) (by decide : 0 < 16); omega)]
      congr 1
      conv_rhs => unfold GoodDigest.owner bgsOwnerOf; rw [dif_pos (by omega)]
      unfold GoodDigest.leaf; rw [dif_pos (by omega)]; rfl
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 68) := by
      simp only [hu1, SymState.toState_pc, dhfSymOw.res, E.eval, BinOp.eval, CmpOp.eval,
        hx31, hx14, hlf_next, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hreg1 : RegsPreserved [.x15, .x28, .x30, .x31] s u1 := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(0x1180 + 8 * (r + 1), 0x1180 + 8 * (r + 2))] s u1 := by
      intro a ha
      have h0 := ha (0x1180 + 8 * (r + 1), 0x1180 + 8 * (r + 2)) (by simp)
      rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dhfSymOw.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx30, how_next,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, how_toNat] at h1; omega)]
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (gd.owner (r + 1)) := by
      simp only [hu1, SymState.toState_getReg, dhfSymOw.res, RegFile.get, E.eval, BinOp.eval,
        hx28, hx31, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
        show (4#64 : Word).toNat % 64 = 4 from rfl, hlf r (by omega), how_val]
    have hu1_30 : u1.getReg .x30 = ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1)) := by
      simp only [hu1, SymState.toState_getReg, dhfSymOw.res, RegFile.get, E.eval, BinOp.eval, hx30, how_next]
    have hu1_31 : u1.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (r + 1)) := by
      simp only [hu1, SymState.toState_getReg, dhfSymOw.res, RegFile.get, E.eval, BinOp.eval, hx31, hlf_next]
    have hu1_slot : u1.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r + 1))) = BitVec.ofNat 64 (gd.owner (r + 1)) := by
      simp only [hu1, SymState.toState_getMem, dhfSymOw.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx28, hx30, hx31, how_next, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
        show (4#64 : Word).toNat % 64 = 4 from rfl, hlf r (by omega), how_val]
    have hu1_lf : ∀ k < 11, u1.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (gd.leaf k) := by
      intro k hk
      rw [hmem1 _ (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        left; rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hlf k hk
    obtain ⟨t, hstT, htpc, htMem, hregT, hmemT⟩ :=
      ih (r + 1) (by omega) u1 hu1pc hu1_lf hu1_28 hu1_30 hu1_31 (by rw [hreg1 .x14 (by decide), hx14])
    refine ⟨t, Steps.of_eq (hst.trans hstT)
        (by simp [dhfSymOw.res]; omega) (by simp [dhfSymOw.res]; omega),
      htpc, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero]
        rw [hmemT _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [how_toNat]; omega)]
        exact hu1_slot
      | succ j' =>
        rw [show r + 1 + (j' + 1) = r + 1 + 1 + j' by omega]
        exact htMem j' (by omega)
    · intro a ha
      have h0 := ha (0x1180 + 8 * (r + 1), 0x11e0) (by simp)
      rw [hmemT a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
      exact hmem1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)

/-- Generic base-2048 5-digit unpack loop (`dhf_rk2_loop` at `95`, `dhf_rk3_loop` at `103`). -/
private theorem dhf_rk5_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields)
    (loopIdx slotBase : Nat)
    (hloop : (loopIdx = 88 ∧ slotBase = 1) ∨ (loopIdx = 96 ∧ slotBase = 6))
    (w : Word) :
    ∀ (rem j : Nat) (hj : j + (rem + 1) = 5) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * loopIdx) →
      s.getReg .x13 = BitVec.ofNat 64 ((w.toNat % HMSG_NM5) / BGS_NM ^ j) →
      s.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j)) →
      s.getReg .x16 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5)) →
      ∃ t : MachineState,
        Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopIdx + 5)) ∧
        t.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5)) ∧
        (∀ d (hd : d < rem + 1), t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j + d))) =
          BitVec.ofNat 64 (unpackRank5 w ⟨j + d, by omega⟩).val) ∧
        RegsPreserved [.x13, .x15, .x17] s t ∧
        MemEqOutside [(0x11e0 + 8 * (slotBase + j), 0x11e0 + 8 * (slotBase + 5))] s t := by
  have hcode_eq : dhfRk3Loop = dhfRk2Loop := by decide
  have hsubLoop : CodeAt image (base + BitVec.ofNat 64 (4 * loopIdx)) dhfRk2Loop := by
    rcases hloop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [dhfRk2Loop] using CodeAt.sub hcode 88 5 (by decide)
    · rw [← hcode_eq]; simpa [dhfRk3Loop] using CodeAt.sub hcode 96 5 (by decide)
  have hsb_lt : slotBase ≤ 6 := by rcases hloop with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  intro rem
  induction rem with
  | zero =>
    intro j hj s hpc hx13 hx15 hx16
    have haddr_toNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j))).toNat = 0x11e0 + 8 * (slotBase + j) := by
      rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hobl : dhfSymRk2.res.obligs s := by
      simp only [Result.obligs, dhfSymRk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx15, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hst := symRun_reloc dhfSymRk2 dhfIndepRk2 hsubLoop s hpc hobl
    set t := dhfSymRk2.res.st.toState s _ with ht
    have hnext15 : ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j)) + 8#64 =
        ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5))).ult
        (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5))) = false := by simp [BitVec.ult]
    have hv_lt64 : (w.toNat % HMSG_NM5) / BGS_NM ^ j < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _)
        (lt_trans (Nat.mod_lt w.toNat (by decide : 0 < HMSG_NM5)) (by decide : HMSG_NM5 < 2 ^ 64))
    refine ⟨t, Steps.of_eq hst (by simp [dhfSymRk2.res]) (by simp [dhfSymRk2.res]),
      by simp only [ht, SymState.toState_pc, dhfSymRk2.res, E.eval, BinOp.eval, CmpOp.eval,
           hx15, hx16, hnext15, hultF, Bool.false_eq_true, ↓reduceIte]
         rcases hloop with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, dhfSymRk2.res, RegFile.get, E.eval, BinOp.eval, hx15, hnext15],
      fun d hd => by
        have hd0 : d = 0 := by omega
        subst hd0; rw [Nat.add_zero]
        simp only [ht, SymState.toState_getMem, dhfSymRk2.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx13, hx15, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
          show (2047#64 : Word) = BitVec.ofNat 64 (2 ^ 11 - 1) from rfl]
        rw [bv_and_mask_eq _ 11 (by decide), bv_ofNat_toNat_of_lt hv_lt64]; rfl,
      SymState.regsPreserved (by decide) s _,
      fun a ha => by
        have h0 := ha (0x11e0 + 8 * (slotBase + j), 0x11e0 + 8 * (slotBase + 5)) (by simp)
        rw [ht, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
          intro kv hkv; simp only [dhfSymRk2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
          simp only [Addr.eval, E.eval, BinOp.eval, hx15, show signExtend12 0#12 = 0#64 from rfl,
            BitVec.add_zero, haddr_toNat] at h1; omega)]⟩
  | succ rem ih =>
    intro j hj s hpc hx13 hx15 hx16
    have haddr_toNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j))).toNat = 0x11e0 + 8 * (slotBase + j) := by
      rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hobl : dhfSymRk2.res.obligs s := by
      simp only [Result.obligs, dhfSymRk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx15, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [haddr_toNat]; unfold MEMORY_BYTES; omega) (by rw [haddr_toNat]; omega)
    have hst := symRun_reloc dhfSymRk2 dhfIndepRk2 hsubLoop s hpc hobl
    set u1 := dhfSymRk2.res.st.toState s _ with hu1
    have hnext15 : ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j)) + 8#64 =
        ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + (j + 1))) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, bv_ofNat_add,
        show 8 * (slotBase + j) + 8 = 8 * (slotBase + (j + 1)) by omega]
    have hnext_toNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + (j + 1)))).toNat =
        0x11e0 + 8 * (slotBase + (j + 1)) := by
      rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hend_toNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5))).toNat =
        0x11e0 + 8 * (slotBase + 5) := by
      rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    have hultT : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + (j + 1)))).ult
        (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + 5))) = true := by
      rw [bv_ult_eq, hnext_toNat, hend_toNat, decide_eq_true (by omega)]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * loopIdx) := by
      simp only [hu1, SymState.toState_pc, dhfSymRk2.res, E.eval, BinOp.eval, CmpOp.eval,
        hx15, hx16, hnext15, hultT, ↓reduceIte]
      rcases hloop with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact bv_reloc_off base _ _ _ rfl
    have hv_lt64 : (w.toNat % HMSG_NM5) / BGS_NM ^ j < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _)
        (lt_trans (Nat.mod_lt w.toNat (by decide : 0 < HMSG_NM5)) (by decide : HMSG_NM5 < 2 ^ 64))
    have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 ((w.toNat % HMSG_NM5) / BGS_NM ^ (j + 1)) := by
      simp only [hu1, SymState.toState_getReg, dhfSymRk2.res, RegFile.get, E.eval, BinOp.eval, hx13,
        show (11#64 : Word).toNat % 64 = 11 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hv_lt64, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (Nat.mod_lt w.toNat (by decide : 0 < HMSG_NM5)) (by decide : HMSG_NM5 < 2 ^ 64))),
        Nat.div_div_eq_div_mul, show (2 : Nat) ^ 11 = BGS_NM from rfl, ← pow_succ]
    have hu1_15 : u1.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + (j + 1))) := by
      simp only [hu1, SymState.toState_getReg, dhfSymRk2.res, RegFile.get, E.eval, BinOp.eval, hx15, hnext15]
    have hreg1 : RegsPreserved [.x13, .x15, .x17] s u1 := SymState.regsPreserved (by decide) s _
    have hu1_slot : u1.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (slotBase + j))) =
        BitVec.ofNat 64 (unpackRank5 w ⟨j, by omega⟩).val := by
      simp only [hu1, SymState.toState_getMem, dhfSymRk2.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx13, hx15, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        show (2047#64 : Word) = BitVec.ofNat 64 (2 ^ 11 - 1) from rfl]
      rw [bv_and_mask_eq _ 11 (by decide), bv_ofNat_toNat_of_lt hv_lt64]; rfl
    have hmem1 : MemEqOutside [(0x11e0 + 8 * (slotBase + j), 0x11e0 + 8 * (slotBase + (j + 1)))] s u1 := by
      intro a ha
      have h0 := ha (0x11e0 + 8 * (slotBase + j), 0x11e0 + 8 * (slotBase + (j + 1))) (by simp)
      rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
        intro kv hkv; simp only [dhfSymRk2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hx15, show signExtend12 0#12 = 0#64 from rfl,
          BitVec.add_zero, haddr_toNat] at h1; omega)]
    obtain ⟨t, hstT, htpc, ht15, htMem, hregT, hmemT⟩ :=
      ih (j + 1) (by omega) u1 hu1pc hu1_13 hu1_15
        (by rw [hreg1 .x16 (by decide), hx16])
    refine ⟨t, Steps.of_eq (hst.trans hstT)
        (by simp [dhfSymRk2.res]; omega) (by simp [dhfSymRk2.res]; omega),
      htpc, ht15, ?_, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_⟩
    · intro d hd
      cases d with
      | zero =>
        rw [Nat.add_zero]
        rw [hmemT _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; rw [haddr_toNat]; omega)]
        exact hu1_slot
      | succ d' =>
        rw [show slotBase + j + (d' + 1) = slotBase + (j + 1) + d' by omega,
          show (⟨j + (d' + 1), _⟩ : Fin 5) = ⟨j + 1 + d', by omega⟩ by apply Fin.ext; simp; omega]
        exact htMem d' (by omega)
    · intro a ha
      have h0 := ha (0x11e0 + 8 * (slotBase + j), 0x11e0 + 8 * (slotBase + 5)) (by simp)
      rw [hmemT a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)]
      exact hmem1 a (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)

/-- Complete specification of `CODE_decode_hmsg_fields` (`0x14a4`, 109 insns).
    Writes only `[(0x10e0, 0x1240)]`, takes `262` steps / `295` cycles,
    and establishes `DigestInMem t (mkGoodDigestOfAns hAns) carryMsg`. -/
theorem decodeHMsgFields_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (hAns : BitVec 256) (carryMsg : Nat) (_hc : carryMsg < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 carryMsg)
    (hw0 : s.getMem ADDR_HOUT = hMsgW0 hAns)
    (hw1 : s.getMem (ADDR_HOUT + 8#64) = hMsgW1 hAns)
    (hw2 : s.getMem (ADDR_HOUT + 16#64) = hMsgW2 hAns)
    (hw3 : s.getMem (ADDR_HOUT + 24#64) = hMsgW3 hAns) :
    ∃ t : MachineState,
      Steps image s 262 295 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DigestInMem t (mkGoodDigestOfAns hAns) carryMsg ∧
      RegsPreserved hmsgClob s t ∧
      MemEqOutside [(0x10e0, 0x1240)] s t := by
  set gd := mkGoodDigestOfAns hAns with hgd
  set w0 := hMsgW0 hAns; set w1 := hMsgW1 hAns; set w2 := hMsgW2 hAns; set w3 := hMsgW3 hAns
  set rem58 := w1.toNat / 2 ^ 6
  set v1 := rem58 % HMSG_M1_BASE
  set posHi := v1 % HMSG_POS_ODD
  set rks := v1 / HMSG_POS_ODD
  have hrem58_lt64 : rem58 < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) w1.isLt
  have hv1_lt : v1 < HMSG_M1_BASE := Nat.mod_lt _ (by decide)
  have hpos_lt : posHi < HMSG_POS_ODD := Nat.mod_lt _ (by decide)
  have hrks_lt : rks < BGS_N0 * BGS_NL := by
    have hmb : HMSG_M1_BASE = 189900 * 512 * 512 := by decide
    have hpo : HMSG_POS_ODD = 189900 := rfl
    have hn0 : BGS_N0 = 512 := rfl
    have hnl : BGS_NL = 512 := rfl
    unfold rks; rw [hmb] at hv1_lt; rw [hpo, hn0, hnl]; omega
  have hhc := hro.hmsgConsts
  have hro_c2 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 16#64) = BitVec.ofNat 64 HMSG_M1_BASE := hhc.2.2.1
  have hro_c3 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 24#64) = BitVec.ofNat 64 HMSG_NM5 := hhc.2.2.2.1
  have hro_c7 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 56#64) = BitVec.ofNat 64 HMSG_POS_ODD := hhc.2.2.2.2.2.2.2
  have hrem58_bv : w1 >>> 6 = BitVec.ofNat 64 rem58 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hrem58_lt64]
  -- `[0..19]` dhfB0
  have h4160 : s.getMem 4160#64 = w0 := hw0
  have h4168 : s.getMem 4168#64 = w1 := hw1
  have hro2_lit : s.getMem 16775440#64 = BitVec.ofNat 64 HMSG_M1_BASE := hro_c2
  have hro7_lit : s.getMem 16775480#64 = BitVec.ofNat 64 HMSG_POS_ODD := hro_c7
  have hsub0 : CodeAt image base dhfB0 := by simpa [dhfB0, sliceCode] using CodeAt.sub hcode 0 19 (by decide)
  have hobl0 : dhfSym0.res.obligs s := by
    simp [Result.obligs, dhfSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hst0 := symRun_reloc dhfSym0 dhfIndep0 hsub0 s hpc hobl0
  set u1 := dhfSym0.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hu1, SymState.toState_pc, dhfSym0.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hmem0 : MemEqOutside [(0x1108, 0x1110)] s u1 := by
    intro a ha
    have h0 := ha (0x1108, 0x1110) (by simp)
    rw [hu1, SymState.toState_getMem, memEval_eq_of_ne s _ a (by
      intro kv hkv; simp only [dhfSym0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval] at h1; change a.toNat = 0x1108 at h1; omega)]
  have hreg0 : RegsPreserved hmsgClob s u1 := SymState.regsPreserved (by decide) s _
  have hu1_carry : u1.getMem (ADDR_POS + 40#64) = BitVec.ofNat 64 carryMsg := by
    simp only [hu1, SymState.toState_getMem, dhfSym0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      show ADDR_POS + 40#64 = 4360#64 from rfl, ha0, ↓reduceIte]
  have hu1_5 : u1.getReg .x5 = ADDR_HOUT := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_6 : u1.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu1_7 : u1.getReg .x7 = ADDR_POS := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_11 : u1.getReg .x11 = w0 := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval, memEval, Addr.eval, h4160]
  have hu1_12 : u1.getReg .x12 = w1 := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval, memEval, Addr.eval, h4168]
  have hv1_lt64 : v1 < 2 ^ 64 := lt_trans hv1_lt (by decide : HMSG_M1_BASE < 2 ^ 64)
  have hpos_lt64 : posHi < 2 ^ 64 := lt_trans hpos_lt (by decide : HMSG_POS_ODD < 2 ^ 64)
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 rks := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval,
      memEval, Addr.eval, h4168, hro2_lit, hro7_lit,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_bv]
    rw [rv64_remu_ofNat _ _ hrem58_lt64 (by decide) (by decide),
      rv64_divu_ofNat _ _ hv1_lt64 (by decide) (by decide)]
  have hpos_eval : rv64_remu (rv64_remu (BitVec.ofNat 64 rem58) (BitVec.ofNat 64 HMSG_M1_BASE))
      (BitVec.ofNat 64 HMSG_POS_ODD) = BitVec.ofNat 64 posHi := by
    rw [rv64_remu_ofNat _ _ hrem58_lt64 (by decide) (by decide),
      rv64_remu_ofNat _ _ hv1_lt64 (by decide) (by decide)]
  have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 (posHi % 30) := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval,
      memEval, Addr.eval, h4168, hro2_lit, hro7_lit,
      show (30#64 : Word) = BitVec.ofNat 64 30 from rfl,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_bv, hpos_eval]
    exact rv64_remu_ofNat _ _ hpos_lt64 (by decide) (by decide)
  have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 ((posHi / 30) % 30) := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval,
      memEval, Addr.eval, h4168, hro2_lit, hro7_lit,
      show (30#64 : Word) = BitVec.ofNat 64 30 from rfl,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_bv, hpos_eval]
    rw [rv64_divu_ofNat _ _ hpos_lt64 (by decide) (by decide),
      rv64_remu_ofNat _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hpos_lt64) (by decide) (by decide)]
  have hu1_17 : u1.getReg .x17 = BitVec.ofNat 64 ((posHi / (30 * 30)) % 211) := by
    simp only [hu1, SymState.toState_getReg, dhfSym0.res, RegFile.get, E.eval, BinOp.eval,
      memEval, Addr.eval, h4168, hro2_lit, hro7_lit,
      show (30#64 : Word) = BitVec.ofNat 64 30 from rfl,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_bv, hpos_eval]
    rw [rv64_divu_ofNat _ _ hpos_lt64 (by decide) (by decide),
      rv64_divu_ofNat _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hpos_lt64) (by decide) (by decide),
      hmsg_posHi_div31_div31]
    have hpo : HMSG_POS_ODD = 189900 := rfl
    rw [Nat.mod_eq_of_lt (by omega : posHi / (30 * 30) < 211)]
  -- `[20..43]` dhfB1: stores lf0, lf1, lf2, lf3, pos
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) dhfB1 := by
    simpa [dhfB1] using CodeAt.sub hcode 19 24 (by decide)
  have hobl1 : dhfSym1.res.obligs u1 := by
    simp only [Result.obligs, dhfSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu1_7, and_true]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hst1 := symRun_reloc dhfSym1 dhfIndep1 hsub1 u1 hu1pc hobl1
  set u2 := dhfSym1.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 43) := by
    simp only [hu2, SymState.toState_pc, dhfSym1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x15, .x16, .x17, .x28, .x29] u1 u2 := SymState.regsPreserved (by decide) u1 _
  have hmem1 : MemEqOutside [(0x10e0, 0x1108)] u1 u2 := by
    intro a ha
    have h0 := ha (0x10e0, 0x1108) (by simp)
    rw [hu2, SymState.toState_getMem, memEval_eq_of_ne u1 _ a (by
      intro kv hkv
      simp only [dhfSym1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu1_7, BitVec.add_zero] at h1
        first | (change a.toNat = 0x10e0 at h1; omega)
              | (change a.toNat = 0x10e8 at h1; omega)
              | (change a.toNat = 0x10f0 at h1; omega)
              | (change a.toNat = 0x10f8 at h1; omega)
              | (change a.toNat = 0x1100 at h1; omega)))]
  have hlf0_eq : (BitVec.ofNat 64 (posHi % 30) <<< 5) ||| (w0 &&& BitVec.ofNat 64 (2 ^ 5 - 1)) =
      BitVec.ofNat 64 gd.lf0.val := by
    rw [bv_and_mask_eq w0 5 (by decide),
      bv_or_shift_eq_add_nat (Nat.mod_lt _ (by decide)) (by decide)
        (by have := Nat.mod_lt posHi (by decide : 0 < 30); omega)]
    rfl
  have hlf1_eq : (BitVec.ofNat 64 ((posHi / 30) % 30) <<< 5) ||| ((w0 >>> 5) &&& BitVec.ofNat 64 (2 ^ 5 - 1)) =
      BitVec.ofNat 64 gd.lf1.val := by
    rw [bv_shr_and_mask_eq w0 5 5 (by decide) (by decide),
      bv_or_shift_eq_add_nat (Nat.mod_lt _ (by decide)) (by decide)
        (by have := Nat.mod_lt (posHi / 30) (by decide : 0 < 30); omega)]
    rfl
  have hlf2_eq : (w0 >>> 10) &&& BitVec.ofNat 64 (2 ^ 9 - 1) = BitVec.ofNat 64 gd.lf2.val := by
    rw [bv_shr_and_mask_eq w0 10 9 (by decide) (by decide)]; rfl
  have hlf3_eq : (BitVec.ofNat 64 ((posHi / (30 * 30)) % 211) <<< 1) |||
      ((w0 >>> 19) &&& BitVec.ofNat 64 (2 ^ 1 - 1)) = BitVec.ofNat 64 gd.lf3.val := by
    rw [bv_shr_and_mask_eq w0 19 1 (by decide) (by decide),
      bv_or_shift_eq_add_nat (Nat.mod_lt _ (by decide)) (by decide)
        (by have := Nat.mod_lt (posHi / (30 * 30)) (by decide : 0 < 211); omega)]
    rfl
  have hu2_pos : u2.getMem ADDR_POS = BitVec.ofNat 64 gd.posNat := by
    simp only [hu2, SymState.toState_getMem, dhfSym1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_11, hu1_15, hu1_16, hu1_17, BitVec.add_zero, ↓reduceIte,
      show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
      show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl, show (1#64 : Word).toNat % 64 = 1 from rfl, show (BitVec.ofNat 64 (2 ^ 1 - 1)).toNat % 64 = 1 from rfl, show (10#64 : Word).toNat % 64 = 10 from rfl,
      show (19#64 : Word).toNat % 64 = 19 from rfl, show (20#64 : Word).toNat % 64 = 20 from rfl,
      show (29#64 : Word).toNat % 64 = 29 from rfl, hlf0_eq, hlf1_eq, hlf2_eq, hlf3_eq]
    exact hmsg_or_pos_pack gd.lf0.val gd.lf1.val gd.lf2.val gd.lf3.val
      gd.lf0.isLt gd.lf1.isLt gd.lf2.isLt gd.lf3.isLt
  have hu2_lf0 : u2.getMem (ADDR_POS + 8#64) = BitVec.ofNat 64 gd.lf0.val := by
    simp only [hu2, SymState.toState_getMem, dhfSym1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_11, hu1_15, BitVec.add_zero,
      show ADDR_POS + 8#64 ≠ ADDR_POS by decide, show ADDR_POS + 8#64 ≠ ADDR_POS + 32#64 by decide,
      show ADDR_POS + 8#64 ≠ ADDR_POS + 24#64 by decide, show ADDR_POS + 8#64 ≠ ADDR_POS + 16#64 by decide,
      ↓reduceIte, show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hlf0_eq]
  have hu2_lf1 : u2.getMem (ADDR_POS + 16#64) = BitVec.ofNat 64 gd.lf1.val := by
    simp only [hu2, SymState.toState_getMem, dhfSym1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_11, hu1_16, BitVec.add_zero,
      show ADDR_POS + 16#64 ≠ ADDR_POS by decide, show ADDR_POS + 16#64 ≠ ADDR_POS + 32#64 by decide,
      show ADDR_POS + 16#64 ≠ ADDR_POS + 24#64 by decide, ↓reduceIte,
      show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
      show (5#64 : Word).toNat % 64 = 5 from rfl, hlf1_eq]
  have hu2_lf2 : u2.getMem (ADDR_POS + 24#64) = BitVec.ofNat 64 gd.lf2.val := by
    simp only [hu2, SymState.toState_getMem, dhfSym1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_11, BitVec.add_zero,
      show ADDR_POS + 24#64 ≠ ADDR_POS by decide, show ADDR_POS + 24#64 ≠ ADDR_POS + 32#64 by decide,
      ↓reduceIte, show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
      show (10#64 : Word).toNat % 64 = 10 from rfl, hlf2_eq]
  have hu2_lf3 : u2.getMem (ADDR_POS + 32#64) = BitVec.ofNat 64 gd.lf3.val := by
    simp only [hu2, SymState.toState_getMem, dhfSym1.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu1_7, hu1_11, hu1_17, BitVec.add_zero,
      show ADDR_POS + 32#64 ≠ ADDR_POS by decide, ↓reduceIte,
      show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (BitVec.ofNat 64 (2 ^ 1 - 1)).toNat % 64 = 1 from rfl, show (19#64 : Word).toNat % 64 = 19 from rfl, hlf3_eq]
  have hu2_11 : u2.getReg .x11 = w0 := by rw [hreg1 .x11 (by decide), hu1_11]
  -- `[44..53]` dhfB2
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) dhfB2 := by
    simpa [dhfB2] using CodeAt.sub hcode 43 8 (by decide)
  have hobl2 : dhfSym2.res.obligs u2 := by
    simp [Result.obligs, dhfSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hst2 := symRun_reloc dhfSym2 dhfIndep2 hsub2 u2 hu2pc hobl2
  set u3 := dhfSym2.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 51) := by
    simp only [hu3, SymState.toState_pc, dhfSym2.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved [.x14, .x28, .x29, .x30, .x31] u2 u3 := SymState.regsPreserved (by decide) u2 _
  have hmem2 : MemEqOutside [(0x1110, 0x1118)] u2 u3 := by
    intro a ha
    have h0 := ha (0x1110, 0x1118) (by simp)
    rw [hu3, SymState.toState_getMem, memEval_eq_of_ne u2 _ a (by
      intro kv hkv; simp only [dhfSym2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have h1 := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval] at h1; change a.toNat = 0x1110 at h1; omega)]
  have huinit_eq : (w0 >>> 20) &&& BitVec.ofNat 64 (2 ^ 4 - 1) = BitVec.ofNat 64 gd.uInit.val := by
    rw [bv_shr_and_mask_eq w0 20 4 (by decide) (by decide)]; rfl
  have hu3_uinit : u3.getMem ADDR_UINIT = BitVec.ofNat 64 gd.uInit.val := by
    simp only [hu3, SymState.toState_getMem, dhfSym2.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_11, show ADDR_UINIT = 4368#64 from rfl, ↓reduceIte,
      show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      show (20#64 : Word).toNat % 64 = 20 from rfl, huinit_eq]
  have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 gd.uInit.val := by
    simp only [hu3, SymState.toState_getReg, dhfSym2.res, RegFile.get, E.eval, BinOp.eval,
      hu2_11, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      show (20#64 : Word).toNat % 64 = 20 from rfl, huinit_eq]
  have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 (w0.toNat / 2 ^ (24 + 4 * 0)) := by
    simp only [hu3, SymState.toState_getReg, dhfSym2.res, RegFile.get, E.eval, BinOp.eval,
      hu2_11, show (24#64 : Word).toNat % 64 = 24 from rfl, Nat.mul_zero, Nat.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) w0.isLt)]
  have hu3_31 : u3.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * 0) := by
    simp only [hu3, SymState.toState_getReg, dhfSym2.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu3_14 : u3.getReg .x14 = ADDR_LEAVES + 72#64 := by
    simp only [hu3, SymState.toState_getReg, dhfSym2.res, RegFile.get, E.eval, BinOp.eval]; rfl
  -- `[54..58]` dhf_lf_loop (9 iters)
  obtain ⟨u4, hstLf, hu4pc, hu4_31, hu4_lf08, hregLf, hmemLf⟩ :=
    dhf_lf_loop_spec hcode w0 8 0 (by decide) u3 hu3pc hu3_30 hu3_31 hu3_14
  -- `[59..73]` dhfB3
  have hu4_12 : u4.getReg .x12 = w1 := by
    rw [hregLf .x12 (by decide), hreg2 .x12 (by decide), hreg1 .x12 (by decide), hu1_12]
  have hu4_11 : u4.getReg .x11 = w0 := by rw [hregLf .x11 (by decide), hreg2 .x11 (by decide), hu2_11]
  have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 gd.uInit.val := by
    rw [hregLf .x28 (by decide), hu3_28]
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) dhfB3 := by
    simpa [dhfB3] using CodeAt.sub hcode 56 12 (by decide)
  have hobl3 : dhfSym3.res.obligs u4 := by
    simp only [Result.obligs, dhfSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu4_31, and_true]
    exact ⟨by decide, by decide, by decide⟩
  have hst3 := symRun_reloc dhfSym3 dhfIndep3 hsub3 u4 hu4pc hobl3
  set u5 := dhfSym3.res.st.toState u4 _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 68) := by
    simp only [hu5, SymState.toState_pc, dhfSym3.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg3 : RegsPreserved [.x14, .x15, .x30, .x31] u4 u5 := SymState.regsPreserved (by decide) u4 _
  have hmem3 : MemEqOutside [(0x1168, 0x1188)] u4 u5 := by
    intro a ha
    have h0 := ha (0x1168, 0x1188) (by simp)
    rw [hu5, SymState.toState_getMem, memEval_eq_of_ne u4 _ a (by
      intro kv hkv
      simp only [dhfSym3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl <;> (
        intro heq; have h1 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval, hu4_31, BitVec.add_zero] at h1
        first | (change a.toNat = 0x1168 at h1; omega)
              | (change a.toNat = 0x1170 at h1; omega)
              | (change a.toNat = 0x1178 at h1; omega)
              | (change a.toNat = 0x1180 at h1; omega)))]
  have hu5_lf : ∀ k < 12, u5.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (gd.leaf k) := by
    intro k hk
    by_cases hk9 : k < 9
    · rw [hmem3 _ (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left
        rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega)]
      have h := hu4_lf08 k hk9
      rw [Nat.zero_add] at h; rw [h]
      congr 1; unfold GoodDigest.leaf; rw [dif_pos (by omega)]; simp [gd, mkGoodDigestOfAns, show k < 10 by omega]; rfl
    · rcases (show k = 9 ∨ k = 10 ∨ k = 11 by omega) with rfl | rfl | rfl
      · simp only [hu5, SymState.toState_getMem, dhfSym3.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu4_31, hu4_11, hu4_12, BitVec.add_zero,
          show ADDR_LEAVES + 72#64 ≠ 4480#64 by decide,
          show ADDR_LEAVES + 72#64 ≠ ADDR_LEAVES + 72#64 + 16#64 by decide,
          show ADDR_LEAVES + 72#64 ≠ ADDR_LEAVES + 72#64 + 8#64 by decide,
          ↓reduceIte, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl]
        apply BitVec.eq_of_toNat_eq
        rw [show (60#64 : Word).toNat % 64 = 60 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (show gd.leaf 9 < 2 ^ 64 from lt_trans (gd.leaves0 ⟨9, by decide⟩).isLt (by decide))]
        change w0.toNat / 2 ^ 60 = (w0.toNat / 2 ^ 60) % 16
        rw [Nat.mod_eq_of_lt (by have := w0.isLt; omega)]
      · simp only [hu5, SymState.toState_getMem, dhfSym3.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu4_31, hu4_12, BitVec.add_zero,
          show ADDR_LEAVES + 80#64 ≠ 4480#64 by decide,
          show ADDR_LEAVES + 80#64 ≠ ADDR_LEAVES + 72#64 + 16#64 by decide,
          show ADDR_LEAVES + 80#64 = ADDR_LEAVES + 72#64 + 8#64 by decide,
          ↓reduceIte, show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl]
        rw [bv_and_mask_eq w1 4 (by decide)]
        rfl
      · simp only [hu5, SymState.toState_getMem, dhfSym3.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu4_31, hu4_12, BitVec.add_zero,
          show ADDR_LEAVES + 88#64 ≠ 4480#64 by decide,
          show ADDR_LEAVES + 88#64 = ADDR_LEAVES + 72#64 + 16#64 by decide,
          ↓reduceIte, show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
          show (4#64 : Word).toNat % 64 = 4 from rfl]
        rw [bv_shr_and_mask_eq w1 4 2 (by decide) (by decide)]; rfl
  have hu5_ow0 : u5.getMem ADDR_OWNERS = BitVec.ofNat 64 (gd.owner 0) := by
    simp only [hu5, SymState.toState_getMem, dhfSym3.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu4_28, show ADDR_OWNERS = 4480#64 from rfl, ↓reduceIte]
    rfl
  -- `[74..81]` dhf_ow_loop (11 iters)
  obtain ⟨u6, hstOw, hu6pc, hu6_ow11, hregOw, hmemOw⟩ :=
    dhf_ow_loop_spec hcode gd 10 0 (by decide) u5 hu5pc
      (fun k hk => hu5_lf k (by omega))
      (by rw [hreg3 .x28 (by decide), hu4_28]; rfl)
      (by simp only [hu5, SymState.toState_getReg, dhfSym3.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu5, SymState.toState_getReg, dhfSym3.res, RegFile.get, E.eval, BinOp.eval]; rfl)
      (by simp only [hu5, SymState.toState_getReg, dhfSym3.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  have hmem_s6 : MemEqOutside [(0x10e0, 0x11e0)] s u6 := by
    intro a ha
    have h0 := ha (0x10e0, 0x11e0) (by simp)
    rw [hmemOw a (by intro r hr; simp at hr; subst hr; omega),
      hmem3 a (by intro r hr; simp at hr; subst hr; omega),
      hmemLf a (by intro r hr; simp at hr; subst hr; omega),
      hmem2 a (by intro r hr; simp at hr; subst hr; omega),
      hmem1 a (by intro r hr; simp at hr; subst hr; omega),
      hmem0 a (by intro r hr; simp at hr; subst hr; omega)]
  have hu6_5 : u6.getReg .x5 = ADDR_HOUT := by
    rw [hregOw .x5 (by decide), hreg3 .x5 (by decide), hregLf .x5 (by decide),
      hreg2 .x5 (by decide), hreg1 .x5 (by decide), hu1_5]
  have hu6_6 : u6.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by
    rw [hregOw .x6 (by decide), hreg3 .x6 (by decide), hregLf .x6 (by decide),
      hreg2 .x6 (by decide), hreg1 .x6 (by decide), hu1_6]
  have hu6_13 : u6.getReg .x13 = BitVec.ofNat 64 rks := by
    rw [hregOw .x13 (by decide), hreg3 .x13 (by decide), hregLf .x13 (by decide),
      hreg2 .x13 (by decide), hreg1 .x13 (by decide), hu1_13]
  have hu6_w2 : u6.getMem (ADDR_HOUT + 16#64) = w2 := by
    rw [hmem_s6 _ (by intro r hr; simp at hr; subst hr; left; decide)]; exact hw2
  have hu6_w3 : u6.getMem (ADDR_HOUT + 24#64) = w3 := by
    rw [hmem_s6 _ (by intro r hr; simp at hr; subst hr; left; decide)]; exact hw3
  have hu6_nm5 : u6.getMem (DATA_BASE + RO_HMSG_CONSTS + 24#64) = BitVec.ofNat 64 HMSG_NM5 := by
    rw [hmem_s6 _ (by intro r hr; simp at hr; subst hr; right; decide)]; exact hro_c3
  -- `[82..88]` dhfB4a
  have hsub4a : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) dhfB4a := by
    simpa [dhfB4a] using CodeAt.sub hcode 76 7 (by decide)
  have hobl4a : dhfSym4a.res.obligs u6 := by
    simp [Result.obligs, dhfSym4a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hst4a := symRun_reloc dhfSym4a dhfIndep4a hsub4a u6 hu6pc hobl4a
  set u7a := dhfSym4a.res.st.toState u6 _ with hu7a
  have hu7apc : u7a.pc = base + BitVec.ofNat 64 (4 * 83) := by
    simp only [hu7a, SymState.toState_pc, dhfSym4a.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg4a : RegsPreserved [.x14, .x15, .x30, .x31] u6 u7a := SymState.regsPreserved (by decide) u6 _
  have hmem4 : MemEqOutside [(0x11e0, 0x11e8), (0x1238, 0x1240)] u6 u7a := by
    intro a ha
    have h0 := ha (0x11e0, 0x11e8) (by simp)
    have h1 := ha (0x1238, 0x1240) (by simp)
    rw [hu7a, SymState.toState_getMem, memEval_eq_of_ne u6 _ a (by
      intro kv hkv
      simp only [dhfSym4a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> (
        intro heq; have h2 := congrArg BitVec.toNat heq
        simp only [Addr.eval, E.eval, BinOp.eval] at h2
        first | (change a.toNat = 0x11e0 at h2; omega) | (change a.toNat = 0x1238 at h2; omega)))]
  have hrks_lt64 : rks < 2 ^ 64 := lt_trans hrks_lt (by decide : BGS_N0 * BGS_NL < 2 ^ 64)
  have hu7_rk0 : u7a.getMem ADDR_BGS_RK = BitVec.ofNat 64 (gd.rank 0) := by
    simp only [hu7a, SymState.toState_getMem, dhfSym4a.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu6_13, show ADDR_BGS_RK ≠ 4664#64 by decide,
      show ADDR_BGS_RK = 4576#64 from rfl, ↓reduceIte,
      show (512#64 : Word) = BitVec.ofNat 64 BGS_N0 from rfl]
    rw [rv64_remu_ofNat _ _ hrks_lt64 (by decide) (by decide)]; rfl
  have hu7_rk11 : u7a.getMem (ADDR_BGS_RK + 88#64) = BitVec.ofNat 64 (gd.rank 11) := by
    simp only [hu7a, SymState.toState_getMem, dhfSym4a.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu6_13, show ADDR_BGS_RK + 88#64 = 4664#64 from rfl, ↓reduceIte,
      show (512#64 : Word) = BitVec.ofNat 64 BGS_N0 from rfl]
    rw [rv64_divu_ofNat _ _ hrks_lt64 (by decide) (by decide), hmsg_rks_div248]; rfl
  have hu7a_5 : u7a.getReg .x5 = ADDR_HOUT := by rw [hreg4a .x5 (by decide), hu6_5]
  have hu7a_6 : u7a.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by rw [hreg4a .x6 (by decide), hu6_6]
  have hu7a_30 : u7a.getReg .x30 = ADDR_BGS_RK := by
    simp only [hu7a, SymState.toState_getReg, dhfSym4a.res, RegFile.get, E.eval, BinOp.eval]
  have hu7a_w2 : u7a.getMem (ADDR_HOUT + 16#64) = w2 := by
    rw [hmem4 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl <;> (left; decide))]
    exact hu6_w2
  have hu7a_nm5 : u7a.getMem (DATA_BASE + RO_HMSG_CONSTS + 24#64) = BitVec.ofNat 64 HMSG_NM5 := by
    rw [hmem4 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl <;> (right; decide))]
    exact hu6_nm5
  -- `[89..94]` dhfB4b
  have hsub4b : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) dhfB4b := by
    simpa [dhfB4b] using CodeAt.sub hcode 83 5 (by decide)
  have hobl4b : dhfSym4b.res.obligs u7a := by
    simp only [Result.obligs, dhfSym4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu7a_5, hu7a_6, and_true]
    exact ⟨accessValid_hout 16 (by simp), accessValid_hmsg_ro 24 (by simp)⟩
  have hst4b := symRun_reloc dhfSym4b dhfIndep4b hsub4b u7a hu7apc hobl4b
  set u7 := dhfSym4b.res.st.toState u7a _ with hu7
  have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 88) := by
    simp only [hu7, SymState.toState_pc, dhfSym4b.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg4b : RegsPreserved [.x13, .x14, .x15, .x16, .x31] u7a u7 := SymState.regsPreserved (by decide) u7a _
  have hmem4b : ∀ a, u7.getMem a = u7a.getMem a := SymState.memEq_of_nil dhfMem4b u7a _
  have hreg4 : RegsPreserved [.x13, .x14, .x15, .x16, .x30, .x31] u6 u7 :=
    (hreg4a.mono (by decide)).trans (hreg4b.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu7_13 : u7.getReg .x13 = BitVec.ofNat 64 ((w2.toNat % HMSG_NM5) / BGS_NM ^ 0) := by
    simp only [hu7, SymState.toState_getReg, dhfSym4b.res, RegFile.get, E.eval, BinOp.eval,
      hu7a_5, hu7a_6, hu7a_w2, hu7a_nm5, pow_zero, Nat.div_one]
    have h := rv64_remu_ofNat w2.toNat HMSG_NM5 w2.isLt (by decide) (by decide)
    simpa [BitVec.ofNat_toNat] using h
  have hu7_15 : u7.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (1 + 0)) := by
    simp only [hu7, SymState.toState_getReg, dhfSym4b.res, RegFile.get, E.eval, BinOp.eval, hu7a_30]
  have hu7_16 : u7.getReg .x16 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (1 + 5)) := by
    simp only [hu7, SymState.toState_getReg, dhfSym4b.res, RegFile.get, E.eval, BinOp.eval, hu7a_30]
  have hu7_30 : u7.getReg .x30 = ADDR_BGS_RK := by rw [hreg4b .x30 (by decide), hu7a_30]
  have hu7_31 : u7.getReg .x31 = BitVec.ofNat 64 HMSG_NM5 := by
    simp only [hu7, SymState.toState_getReg, dhfSym4b.res, RegFile.get, E.eval, BinOp.eval, hu7a_6, hu7a_nm5]
  -- `[95..99]` dhf_rk2_loop (5 iters)
  obtain ⟨u8, hstRk2, hu8pc, hu8_15, hu8_rk2, hregRk2, hmemRk2⟩ :=
    dhf_rk5_loop_spec hcode 88 1 (Or.inl ⟨rfl, rfl⟩) w2 4 0 (by decide) u7 hu7pc hu7_13 hu7_15 hu7_16
  -- `[100..102]` dhfB5
  have hu8_5 : u8.getReg .x5 = ADDR_HOUT := by rw [hregRk2 .x5 (by decide), hreg4 .x5 (by decide), hu6_5]
  have hu8_30 : u8.getReg .x30 = ADDR_BGS_RK := by rw [hregRk2 .x30 (by decide), hu7_30]
  have hu8_31 : u8.getReg .x31 = BitVec.ofNat 64 HMSG_NM5 := by rw [hregRk2 .x31 (by decide), hu7_31]
  have hu8_w3 : u8.getMem (ADDR_HOUT + 24#64) = w3 := by
    rw [hmemRk2 _ (by intro r hr; simp at hr; subst hr; left; decide), hmem4b,
      hmem4 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl <;> (left; decide)), hu6_w3]
  have hsub5 : CodeAt image (base + BitVec.ofNat 64 (4 * 93)) dhfB5 := by
    simpa [dhfB5] using CodeAt.sub hcode 93 3 (by decide)
  have hobl5 : dhfSym5.res.obligs u8 := by
    simp only [Result.obligs, dhfSym5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu8_5, and_true]
    exact accessValid_hout 24 (by simp)
  have hst5 := symRun_reloc dhfSym5 dhfIndep5 hsub5 u8 hu8pc hobl5
  set u9 := dhfSym5.res.st.toState u8 _ with hu9
  have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 96) := by
    simp only [hu9, SymState.toState_pc, dhfSym5.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg5 : RegsPreserved [.x13, .x16] u8 u9 := SymState.regsPreserved (by decide) u8 _
  have hmem5 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil dhfMem5 u8 _
  have hu9_13 : u9.getReg .x13 = BitVec.ofNat 64 ((w3.toNat % HMSG_NM5) / BGS_NM ^ 0) := by
    simp only [hu9, SymState.toState_getReg, dhfSym5.res, RegFile.get, E.eval, BinOp.eval,
      hu8_5, hu8_31, hu8_w3, pow_zero, Nat.div_one]
    have h := rv64_remu_ofNat w3.toNat HMSG_NM5 w3.isLt (by decide) (by decide)
    simpa [BitVec.ofNat_toNat] using h
  have hu9_15 : u9.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (6 + 0)) := by
    rw [hreg5 .x15 (by decide), hu8_15]
  have hu9_16 : u9.getReg .x16 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (6 + 5)) := by
    simp only [hu9, SymState.toState_getReg, dhfSym5.res, RegFile.get, E.eval, BinOp.eval, hu8_30]
  -- `[103..107]` dhf_rk3_loop (5 iters)
  obtain ⟨u10, hstRk3, hu10pc, _, hu10_rk3, hregRk3, hmemRk3⟩ :=
    dhf_rk5_loop_spec hcode 96 6 (Or.inr ⟨rfl, rfl⟩) w3 4 0 (by decide) u9 hu9pc hu9_13 hu9_15 hu9_16
  -- `[108]` ret
  have hret := Steps.of_ret hcode 101 rfl u10 hu10pc
  have hregAll : RegsPreserved hmsgClob s u10 :=
    hreg0.trans ((hreg1.mono (by decide)).trans
      ((hreg2.mono (by decide)).trans
        ((hregLf.mono (by decide)).trans
          ((hreg3.mono (by decide)).trans
            ((hregOw.mono (by decide)).trans
              ((hreg4.mono (by decide)).trans
                ((hregRk2.mono (by decide)).trans
                  ((hreg5.mono (by decide)).trans (hregRk3.mono (by decide)) (fun _ h => h) (fun _ h => h))
                  (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
              (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
          (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  have hmem_6_10 : MemEqOutside [(0x11e0, 0x1240)] u6 u10 := by
    intro a ha
    have h0 := ha (0x11e0, 0x1240) (by simp)
    rw [hmemRk3 a (by intro r hr; simp at hr; subst hr; omega), hmem5,
      hmemRk2 a (by intro r hr; simp at hr; subst hr; omega), hmem4b,
      hmem4 a (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl <;> omega)]
  have hmemAll : MemEqOutside [(0x10e0, 0x1240)] s u10 := by
    intro a ha
    have h0 := ha (0x10e0, 0x1240) (by simp)
    rw [hmem_6_10 a (by intro r hr; simp at hr; subst hr; omega),
      hmem_s6 a (by intro r hr; simp at hr; subst hr; omega)]
  have hmem_2_10 : ∀ a : Word, 0x10e0 ≤ a.toNat → a.toNat < 0x1108 → u10.getMem a = u2.getMem a := by
    intro a h1 h2
    rw [hmem_6_10 a (by intro r hr; simp at hr; subst hr; omega),
      hmemOw a (by intro r hr; simp at hr; subst hr; omega),
      hmem3 a (by intro r hr; simp at hr; subst hr; omega),
      hmemLf a (by intro r hr; simp at hr; subst hr; omega),
      hmem2 a (by intro r hr; simp at hr; subst hr; omega)]
  refine ⟨u10.setPC (u10.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hstLf.trans (hst3.trans (hstOw.trans (hst4a.trans (hst4b.trans (hstRk2.trans (hst5.trans (hstRk3.trans hret)))))))))))
      (by simp [dhfSym0.res, dhfSym1.res, dhfSym2.res, dhfSym3.res, dhfSym4a.res, dhfSym4b.res, dhfSym5.res])
      (by simp [dhfSym0.res, dhfSym1.res, dhfSym2.res, dhfSym3.res, dhfSym4a.res, dhfSym4b.res, dhfSym5.res]),
    by change u10.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
    ?_,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact hmemAll a ha⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setPC, hmem_2_10 _ (by decide) (by decide)]; exact hu2_pos
  · intro l hl
    rw [MachineState.getMem_setPC]
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [hmem_2_10 _ (by decide) (by decide)]; exact hu2_lf0
    · rw [hmem_2_10 _ (by decide) (by decide)]; exact hu2_lf1
    · rw [hmem_2_10 _ (by decide) (by decide)]; exact hu2_lf2
    · rw [hmem_2_10 _ (by decide) (by decide)]; exact hu2_lf3
  · rw [MachineState.getMem_setPC,
      hmem_6_10 _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemOw _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmem3 _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemLf _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmem2 _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmem1 _ (by intro r hr; simp at hr; subst hr; right; decide)]
    exact hu1_carry
  · rw [MachineState.getMem_setPC,
      hmem_6_10 _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemOw _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmem3 _ (by intro r hr; simp at hr; subst hr; left; decide),
      hmemLf _ (by intro r hr; simp at hr; subst hr; left; decide)]
    exact hu3_uinit
  · intro r hr
    rw [MachineState.getMem_setPC]
    have htoNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1120 + 8 * r := by
      rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [hmem_6_10 _ (by intro rng hrng; simp at hrng; subst hrng; left; omega),
      hmemOw _ (by intro rng hrng; simp at hrng; subst hrng; left; omega)]
    exact hu5_lf r hr
  · intro r hr
    rw [MachineState.getMem_setPC]
    cases r with
    | zero =>
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        hmem_6_10 _ (by intro rng hrng; simp at hrng; subst hrng; left; decide),
        hmemOw _ (by intro rng hrng; simp at hrng; subst hrng; left; decide)]
      exact hu5_ow0
    | succ r' =>
      have htoNat : (ADDR_OWNERS + BitVec.ofNat 64 (8 * (r' + 1))).toNat = 0x1180 + 8 * (r' + 1) := by
        rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem_6_10 _ (by intro rng hrng; simp at hrng; subst hrng; left; omega)]
      simpa only [Nat.zero_add, show 1 + r' = r' + 1 by omega] using hu6_ow11 r' (by omega)
  · intro r hr
    rw [MachineState.getMem_setPC]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        hmemRk3 _ (by intro rng hrng; simp at hrng; subst hrng; left; decide), hmem5,
        hmemRk2 _ (by intro rng hrng; simp at hrng; subst hrng; left; decide), hmem4b]
      exact hu7_rk0
    · by_cases hr11 : r = 11
      · subst hr11
        rw [hmemRk3 _ (by intro rng hrng; simp at hrng; subst hrng; right; decide), hmem5,
          hmemRk2 _ (by intro rng hrng; simp at hrng; subst hrng; right; decide), hmem4b]
        exact hu7_rk11
      · by_cases hr6 : r < 6
        · have htoNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)).toNat = 0x11e0 + 8 * r := by
            rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmemRk3 _ (by intro rng hrng; simp at hrng; subst hrng; left; omega), hmem5]
          have h := hu8_rk2 (r - 1) (by omega)
          rw [show 1 + 0 + (r - 1) = r by omega] at h; rw [h]
          congr 1; unfold GoodDigest.rank
          rw [if_neg hr0, if_neg hr11, dif_pos (by omega)]
          simp [gd, mkGoodDigestOfAns, show r - 1 < 5 by omega, w2]
        · have h := hu10_rk3 (r - 6) (by omega)
          rw [show 6 + 0 + (r - 6) = r by omega] at h; rw [h]
          congr 1; unfold GoodDigest.rank
          rw [if_neg hr0, if_neg hr11, dif_pos (by omega)]
          have hge5 : ¬ (r - 1 < 5) := by omega
          simp only [gd, mkGoodDigestOfAns, hge5, ↓reduceDIte,
            show (⟨r - 1 - 5, _⟩ : Fin 5) = ⟨0 + (r - 6), by omega⟩ by apply Fin.ext; simp; omega, w3]

end ShrincsGolfCandidate.M167_2832.Machine.VfDecodeHMsgProof
