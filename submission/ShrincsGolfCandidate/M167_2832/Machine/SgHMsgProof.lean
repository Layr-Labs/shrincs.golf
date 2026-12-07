import ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
import ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof

/-!
# `M167_2832` Sign `decode_hmsg_fields` Specification (`SgHMsgProof.lean`)

Proves `decodeHMsgFields_spec` (`CODE_decode_hmsg_fields`, 100 insns) populating
`ADDR_POS..ADDR_BGS_RK` matching `mkGoodDigestOfAns`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 3: `decode_hmsg_fields` (100 insns) — Exact match to `DecodedHMsgAt`
    ============================================================================ -/

private def dhf0       : List (BitVec 32) := CODE_decode_hmsg_fields.take 36
private def dhf1       : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 36).take 13
private def dhfLfLoop  : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 49).take 5
private def dhfMid1    : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 54).take 12
private def dhfOwLoop  : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 66).take 8
private def dhfRk01    : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 74).take 6
private def dhfRk2Init : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 80).take 6
private def dhfRk2Loop : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 86).take 5
private def dhfRk3Init : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 91).take 3
private def dhfRk3Loop : List (BitVec 32) := (CODE_decode_hmsg_fields.drop 94).take 5

shrincs_block dhf0Sym       := symRun {} dhf0       0x1000#64 50
shrincs_block dhf1Sym       := symRun {} dhf1       0x1000#64 25
shrincs_block dhfLfLoopSym  := symRun {} dhfLfLoop  0x1000#64 10
shrincs_block dhfMid1Sym    := symRun {} dhfMid1    0x1000#64 20
shrincs_block dhfOwLoopSym  := symRun {} dhfOwLoop  0x1000#64 12
shrincs_block dhfRk01Sym    := symRun {} dhfRk01    0x1000#64 12
shrincs_block dhfRk2InitSym := symRun {} dhfRk2Init 0x1000#64 12
shrincs_block dhfRk2LoopSym := symRun {} dhfRk2Loop 0x1000#64 10
shrincs_block dhfRk3InitSym := symRun {} dhfRk3Init 0x1000#64 10
shrincs_block dhfRk3LoopSym := symRun {} dhfRk3Loop 0x1000#64 10

private theorem dhfIndep0  : allPcIndep dhf0       = true := rfl
private theorem dhfIndep1  : allPcIndep dhf1       = true := rfl
private theorem dhfIndepLf : allPcIndep dhfLfLoop  = true := rfl
private theorem dhfIndepM1 : allPcIndep dhfMid1    = true := rfl
private theorem dhfIndepOw : allPcIndep dhfOwLoop  = true := rfl
private theorem dhfIndep01 : allPcIndep dhfRk01    = true := rfl
private theorem dhfIndep2i : allPcIndep dhfRk2Init = true := rfl
private theorem dhfIndep2l : allPcIndep dhfRk2Loop = true := rfl
private theorem dhfIndep3i : allPcIndep dhfRk3Init = true := rfl

def decodeHMsgFieldsClob : List Reg :=
  [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

theorem decodeHMsgFieldsClob_sub_callerClob : ∀ r, r ∈ decodeHMsgFieldsClob → r ∈ callerClob := by
  have h : ∀ x ∈ decodeHMsgFieldsClob, x ∈ callerClob := by decide
  exact h

private theorem dhfPres0  : regFilePreserved decodeHMsgFieldsClob dhf0Sym.res.st.regs = true := rfl
private theorem dhfPres1  : regFilePreserved decodeHMsgFieldsClob dhf1Sym.res.st.regs = true := rfl
private theorem dhfPresLf : regFilePreserved [.x15, .x30, .x31] dhfLfLoopSym.res.st.regs = true := rfl
private theorem dhfPresM1 : regFilePreserved [.x14, .x15, .x30, .x31] dhfMid1Sym.res.st.regs = true := rfl
private theorem dhfPresOw : regFilePreserved [.x15, .x28, .x30, .x31] dhfOwLoopSym.res.st.regs = true := rfl
private theorem dhfPres01 : regFilePreserved [.x14, .x15, .x30, .x31] dhfRk01Sym.res.st.regs = true := rfl
private theorem dhfPres2i : regFilePreserved [.x13, .x14, .x15, .x16, .x31] dhfRk2InitSym.res.st.regs = true := rfl
private theorem dhfPres2l : regFilePreserved [.x13, .x15, .x17] dhfRk2LoopSym.res.st.regs = true := rfl
private theorem dhfPres3i : regFilePreserved [.x13, .x16] dhfRk3InitSym.res.st.regs = true := rfl

private theorem dhfMem2i : dhfRk2InitSym.res.st.mem = [] := rfl
private theorem dhfMem3i : dhfRk3InitSym.res.st.mem = [] := rfl

/-- Loop 1 (`dhf_lf_loop`, indices `54..58`): extracts `leaves[0..8]` from `w0 >>> 28`. -/
private theorem dhf_lf_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields) (w0 : Word) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 9) (s : MachineState),
      s.pc = base + 0xc4#64 →
      s.getReg .x14 = ADDR_LEAVES + 72#64 →
      s.getReg .x30 = w0 >>> (28 + 4 * k) →
      s.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * k) →
      ∃ t, Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + 0xd8#64 ∧
        RegsPreserved [.x15, .x30, .x31] s t ∧
        MemEqOutside [(0x1120 + 8 * k, 0x1120 + 72)] s t ∧
        t.getReg .x31 = ADDR_LEAVES + 72#64 ∧
        ∀ j < rem + 1, t.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * (k + j))) =
          BitVec.ofNat 64 ((w0.toNat / 2 ^ (28 + 4 * (k + j))) % 16) := by
  intro rem; induction rem with
  | zero =>
    intro k hkr s hpc h14 h30 h31
    have hk : k = 8 := by omega
    subst hk
    have hblk := symRun_reloc dhfLfLoopSym dhfIndepLf (CodeAt.sub hcode 49 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, dhfLfLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [BitVec.add_zero, h31]; decide)
    set t := dhfLfLoopSym.res.st.toState s (dhfLfLoopSym.res.pc.eval s + ((base + 0xc4#64) - 0x1000#64))
    have ht_pc : t.pc = base + 0xd8#64 := by
      rw [SymState.toState_pc]; dsimp only [dhfLfLoopSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h31, h14]; decide)]
      dsimp only [E.eval]
      exact bv_reloc_off base 0xc4#64 0x1014#64 0xd8#64 (by decide)
    refine ⟨t, hblk, ht_pc, regsPreserved_of_sym dhfPresLf s _, ?_, ?_, ?_⟩
    · apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfLfLoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h31]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_LEAVES] at h
    · rw [SymState.toState_getReg]; dsimp only [dhfLfLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h31]; decide
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      rw [SymState.toState_getMem]; dsimp only [dhfLfLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h31])]
      dsimp only [E.eval, BinOp.eval]; rw [h30]
      apply BitVec.eq_of_toNat_eq
      rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
        bv_and_mask_toNat _ 4 (by decide), bv_shr_toNat,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
  | succ rem ih =>
    intro k hkr s hpc h14 h30 h31
    have hblk := symRun_reloc dhfLfLoopSym dhfIndepLf (CodeAt.sub hcode 49 5 (by decide)) s hpc
      (by
        dsimp only [Result.obligs, Oblig.all, dhfLfLoopSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, h31]; refine accessValid_of_nat _ 8 ?_ ?_
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES, MEMORY_BYTES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)
    set s1 := dhfLfLoopSym.res.st.toState s (dhfLfLoopSym.res.pc.eval s + ((base + 0xc4#64) - 0x1000#64))
    have hs1_31 : s1.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfLfLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h31, BitVec.add_assoc]; congr 1
      rw [bv_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    have hs1_pc : s1.pc = base + 0xc4#64 := by
      rw [SymState.toState_pc]; dsimp only [dhfLfLoopSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        have hstep : s.getReg .x31 + 8#64 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (k + 1)) := hs1_31
        rw [bv_ult_iff, hstep, h14]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)]
      dsimp only [E.eval]
      exact bv_reloc_off base 0xc4#64 0x1000#64 0xc4#64 (by decide)
    have hs1_30 : s1.getReg .x30 = w0 >>> (28 + 4 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfLfLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_4, h30]; apply BitVec.eq_of_toNat_eq
      rw [bv_shr_toNat, bv_shr_toNat, bv_shr_toNat, Nat.div_div_eq_div_mul, ← pow_add, show 28 + 4 * k + 4 = 28 + 4 * (k + 1) by omega]
    have hs1_mem : MemEqOutside [(0x1120 + 8 * k, 0x1120 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfLfLoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h31]
      intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES] at hnat
      rcases ha _ (List.mem_cons_self ..) with h1 | h2 <;> omega
    have hs1_get : s1.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((w0.toNat / 2 ^ (28 + 4 * k)) % 16) := by
      rw [SymState.toState_getMem]; dsimp only [dhfLfLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h31])]
      dsimp only [E.eval, BinOp.eval]; rw [h30]
      apply BitVec.eq_of_toNat_eq
      rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
        bv_and_mask_toNat _ 4 (by decide), bv_shr_toNat,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
    obtain ⟨t, hstepsR, htpc, htpres, htmem, ht31, htget⟩ :=
      ih (k + 1) (by omega) s1 hs1_pc
        ((regsPreserved_of_sym dhfPresLf s _) .x14 (by simp) |>.trans h14) hs1_30 hs1_31
    refine ⟨t, ?_, htpc, (regsPreserved_of_sym dhfPresLf s _).sgComp htpres, ?_, ht31, ?_⟩
    · simpa [dhfLfLoopSym.res, show 5 + 5 * (rem + 1) = 5 * (rem + 1 + 1) by omega] using hblk.trans hstepsR
    · refine (hs1_mem.sgWeaken ?_).trans (htmem.sgWeaken ?_)
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        have hpres_k : t.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) =
            s1.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * k)) := by
          apply htmem; intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega
        rw [hpres_k, hs1_get]
      | succ j' =>
        have hkeq : k + (j' + 1) = k + 1 + j' := by omega
        rw [hkeq]; exact htget j' (by omega)

/-- Loop 2 (`dhf_ow_loop`, indices `74..81`): builds `owners[1..11]` from `uInit` and `leaves[0..10]`. -/
private theorem dhf_ow_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields) (gd : GoodDigest) :
    ∀ (rem k : Nat) (_hkr : k + (rem + 1) = 11) (s : MachineState),
      s.pc = base + 0x108#64 →
      s.getReg .x14 = ADDR_LEAVES + 88#64 →
      s.getReg .x28 = BitVec.ofNat 64 (gd.owner k) →
      s.getReg .x30 = ADDR_OWNERS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * k) →
      (∀ r < 11, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.leaf r)) →
      ∃ t, Steps image s (8 * (rem + 1)) (8 * (rem + 1)) t ∧
        t.pc = base + 0x128#64 ∧
        RegsPreserved [.x15, .x28, .x30, .x31] s t ∧
        MemEqOutside [(0x1180 + 8 * (k + 1), 0x1180 + 96)] s t ∧
        ∀ j < rem + 1, t.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1 + j))) =
          BitVec.ofNat 64 (gd.owner (k + 1 + j)) := by
  intro rem; induction rem with
  | zero =>
    intro k hkr s hpc h14 h28 h30 h31 hlf
    have hk : k = 10 := by omega
    subst hk
    have hblk := symRun_reloc dhfOwLoopSym dhfIndepOw (CodeAt.sub hcode 66 8 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, dhfOwLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [BitVec.add_zero, h31, h30]; decide)
    set t := dhfOwLoopSym.res.st.toState s (dhfOwLoopSym.res.pc.eval s + ((base + 0x108#64) - 0x1000#64))
    have ht_pc : t.pc = base + 0x128#64 := by
      rw [SymState.toState_pc]; dsimp only [dhfOwLoopSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h31, h14]; decide)]
      dsimp only [E.eval]
      exact bv_reloc_off base 0x108#64 0x1020#64 0x128#64 (by decide)
    have how11 : (((s.getReg .x28 &&& 15#64) <<< 4) ||| s.getMem (s.getReg .x31)) =
        BitVec.ofNat 64 (gd.owner 11) := by
      rw [h28, h31, hlf 10 (by decide), BitVec.or_comm]
      have hmask : BitVec.ofNat 64 (gd.owner 10) &&& 15#64 = BitVec.ofNat 64 (gd.owner 10 % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
          bv_and_mask_toNat _ 4 (by decide),
          bv_ofNat_toNat_of_lt (show gd.owner 10 < 2 ^ 64 from lt_trans (bgsOwnerOf_lt_256 _ _ 10) (by decide)),
          bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
      have hlf10_lt : gd.leaf 10 < 16 := by
        simp only [GoodDigest.leaf, show (10 : Nat) < 11 by decide, ↓reduceDIte]
        exact (gd.leaves0 ⟨10, by decide⟩).isLt
      rw [hmask, bv_or_shift_eq_add hlf10_lt (by decide) (by
        have := Nat.mod_lt (gd.owner 10) (by decide : 0 < 16); omega)]
      congr 1; simp only [GoodDigest.owner, bgsOwnerOf, GoodDigest.leaf, show (10 : Nat) < 11 by decide, ↓reduceDIte]; omega
    refine ⟨t, hblk, ht_pc, regsPreserved_of_sym dhfPresOw s _, ?_, ?_⟩
    · apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfOwLoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]; rw [h30]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_OWNERS] at h
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      rw [SymState.toState_getMem]; dsimp only [dhfOwLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h30]; decide)]
      dsimp only [E.eval, BinOp.eval]; rw [sh_4]; exact how11
  | succ rem ih =>
    intro k hkr s hpc h14 h28 h30 h31 hlf
    have hblk := symRun_reloc dhfOwLoopSym dhfIndepOw (CodeAt.sub hcode 66 8 (by decide)) s hpc
      (by
        dsimp only [Result.obligs, Oblig.all, dhfOwLoopSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, h31, h30]; refine ⟨accessValid_of_nat _ 8 ?_ ?_, accessValid_of_nat _ 8 ?_ ?_⟩
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES, MEMORY_BYTES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS, MEMORY_BYTES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS]; omega)
    set s1 := dhfOwLoopSym.res.st.toState s (dhfOwLoopSym.res.pc.eval s + ((base + 0x108#64) - 0x1000#64))
    have hs1_31 : s1.getReg .x31 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfOwLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h31, BitVec.add_assoc]; congr 1
      rw [bv_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    have hs1_30 : s1.getReg .x30 = ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfOwLoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h30, BitVec.add_assoc]; congr 1
      rw [bv_ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    have hs1_pc : s1.pc = base + 0x108#64 := by
      rw [SymState.toState_pc]; dsimp only [dhfOwLoopSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        have hstep : s.getReg .x31 + 8#64 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (k + 1)) := hs1_31
        rw [bv_ult_iff, hstep, h14]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)]
      dsimp only [E.eval]
      exact bv_reloc_off base 0x108#64 0x1000#64 0x108#64 (by decide)
    have how_next : (((s.getReg .x28 &&& 15#64) <<< 4) ||| s.getMem (s.getReg .x31)) =
        BitVec.ofNat 64 (gd.owner (k + 1)) := by
      rw [h28, h31, hlf k (by omega), BitVec.or_comm]
      have hmask : BitVec.ofNat 64 (gd.owner k) &&& 15#64 = BitVec.ofNat 64 (gd.owner k % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
          bv_and_mask_toNat _ 4 (by decide),
          bv_ofNat_toNat_of_lt (show gd.owner k < 2 ^ 64 from lt_trans (bgsOwnerOf_lt_256 _ _ k) (by decide)),
          bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
      have hlf_lt : gd.leaf k < 16 := by
        simp only [GoodDigest.leaf, show k < 11 by omega, ↓reduceDIte]
        exact (gd.leaves0 ⟨k, by omega⟩).isLt
      rw [hmask, bv_or_shift_eq_add hlf_lt (by decide) (by
        have := Nat.mod_lt (gd.owner k) (by decide : 0 < 16); omega)]
      congr 1; simp only [GoodDigest.owner, bgsOwnerOf, GoodDigest.leaf, show k < 11 by omega, ↓reduceDIte]; omega
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (gd.owner (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfOwLoopSym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_4]; exact how_next
    have hs1_mem : MemEqOutside [(0x1180 + 8 * (k + 1), 0x1180 + 8 * (k + 1) + 8)] s s1 := by
      apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfOwLoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]
      rw [show s.getReg .x30 + 8#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1)) from hs1_30]
      intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS] at hnat
      rcases ha _ (List.mem_cons_self ..) with h1 | h2 <;> omega
    have hs1_get : s1.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1))) =
        BitVec.ofNat 64 (gd.owner (k + 1)) := by
      rw [SymState.toState_getMem]; dsimp only [dhfOwLoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; exact hs1_30.symm)]
      dsimp only [E.eval, BinOp.eval]; rw [sh_4]; exact how_next
    have hs1_lf : ∀ r < 11, s1.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.leaf r) := by
      intro r hr
      rw [hs1_mem _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)]
      exact hlf r hr
    obtain ⟨t, hstepsR, htpc, htpres, htmem, htget⟩ :=
      ih (k + 1) (by omega) s1 hs1_pc
        ((regsPreserved_of_sym dhfPresOw s _) .x14 (by simp) |>.trans h14) hs1_28 hs1_30 hs1_31 hs1_lf
    refine ⟨t, ?_, htpc, (regsPreserved_of_sym dhfPresOw s _).sgComp htpres, ?_, ?_⟩
    · simpa [dhfOwLoopSym.res, show 8 + 8 * (rem + 1) = 8 * (rem + 1 + 1) by omega] using hblk.trans hstepsR
    · refine (hs1_mem.sgWeaken ?_).trans (htmem.sgWeaken ?_)
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        have hpres_k : t.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1))) =
            s1.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (k + 1))) := by
          apply htmem; intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS]; omega
        rw [hpres_k, hs1_get]
      | succ j' =>
        have hkeq : k + 1 + (j' + 1) = k + 1 + 1 + j' := by omega
        rw [hkeq]; exact htget j' (by omega)

/-- Generic base-2000 5-digit rank unpacker loop (reused for `dhf_rk2_loop` and `dhf_rk3_loop`). -/
private theorem dhf_rk5_loop {image : Image} {base : Word}
    (hslice : CodeAt image base dhfRk2Loop)
    (w : Word) (baseOff : Nat) (hbaseOff : baseOff = 1 ∨ baseOff = 6) :
    ∀ (rem k : Nat) (hkr : k + (rem + 1) = 5) (s : MachineState),
      s.pc = base →
      s.getReg .x13 = BitVec.ofNat 64 ((w.toNat % HMSG_NM5) / BGS_NM ^ k) →
      s.getReg .x14 = 2000#64 →
      s.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + k)) →
      s.getReg .x16 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + 5)) →
      ∃ t, Steps image s (5 * (rem + 1)) (11 * (rem + 1)) t ∧
        t.pc = base + 0x14#64 ∧
        RegsPreserved [.x13, .x15, .x17] s t ∧
        MemEqOutside [(0x11e0 + 8 * (baseOff + k), 0x11e0 + 8 * (baseOff + 5))] s t ∧
        t.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + 5)) ∧
        ∀ (j : Nat) (hj : j < rem + 1), t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + k + j))) =
          BitVec.ofNat 64 (unpackRank5 w ⟨k + j, by omega⟩).val := by
  intro rem; induction rem with
  | zero =>
    intro k hkr s hpc h13 h14 h15 h16
    have hk : k = 4 := by omega
    subst hk
    have hblk := symRun_reloc dhfRk2LoopSym dhfIndep2l hslice s hpc
      (by
        dsimp only [Result.obligs, Oblig.all, dhfRk2LoopSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, h15]; refine accessValid_of_nat _ 8 ?_ ?_
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK, MEMORY_BYTES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega)
    set t := dhfRk2LoopSym.res.st.toState s (dhfRk2LoopSym.res.pc.eval s + (base - 0x1000#64))
    have ht15 : t.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + 5)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfRk2LoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h15, BitVec.add_assoc]; congr 1
      rw [bv_ofNat_add, show 8 * (baseOff + 4) + 8 = 8 * (baseOff + 5) by omega]
    have ht_pc : t.pc = base + 0x14#64 := by
      rw [SymState.toState_pc]; dsimp only [dhfRk2LoopSym.res]
      rw [sgEval_ite_false (Bool.eq_false_iff.mpr (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        have hstep : s.getReg .x15 + 8#64 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + 5)) := ht15
        rw [ne_eq, bv_ult_iff, hstep, h16]; omega))]
      dsimp only [E.eval]; exact bv_reloc_pc0 base 0x14#64
    refine ⟨t, hblk, ht_pc, regsPreserved_of_sym dhfPres2l s _, ?_, ht15, ?_⟩
    · apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfRk2LoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h15]
      intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK] at hnat
      rcases ha _ (List.mem_cons_self ..) with h1 | h2 <;> omega
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      rw [SymState.toState_getMem]; dsimp only [dhfRk2LoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h15])]
      dsimp only [E.eval, BinOp.eval]; rw [h13, h14]
      apply BitVec.eq_of_toNat_eq
      have hv_lt : (w.toNat % HMSG_NM5) / BGS_NM ^ 4 < 2 ^ 64 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_NM5)) (by decide))
      rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hv_lt,
        show (2000#64 : Word).toNat = BGS_NM by rfl,
        bv_ofNat_toNat_of_lt (lt_trans (unpackRank5 w _).isLt (by decide))]; rfl
  | succ rem ih =>
    intro k hkr s hpc h13 h14 h15 h16
    have hv_lt : (w.toNat % HMSG_NM5) / BGS_NM ^ k < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_NM5)) (by decide))
    have hblk := symRun_reloc dhfRk2LoopSym dhfIndep2l hslice s hpc
      (by
        dsimp only [Result.obligs, Oblig.all, dhfRk2LoopSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, h15]; refine accessValid_of_nat _ 8 ?_ ?_
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK, MEMORY_BYTES]; omega
        · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega)
    set s1 := dhfRk2LoopSym.res.st.toState s (dhfRk2LoopSym.res.pc.eval s + (base - 0x1000#64))
    have hs1_15 : s1.getReg .x15 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + (k + 1))) := by
      rw [SymState.toState_getReg]; dsimp only [dhfRk2LoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h15, BitVec.add_assoc]; congr 1
      rw [bv_ofNat_add, show 8 * (baseOff + k) + 8 = 8 * (baseOff + (k + 1)) by omega]
    have hs1_pc : s1.pc = base := by
      rw [SymState.toState_pc]; dsimp only [dhfRk2LoopSym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]
        have hstep : s.getReg .x15 + 8#64 = ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + (k + 1))) := hs1_15
        rw [bv_ult_iff, hstep, h16]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega)]
      dsimp only [E.eval]; rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 ((w.toNat % HMSG_NM5) / BGS_NM ^ (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [dhfRk2LoopSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h13, h14]; apply BitVec.eq_of_toNat_eq
      rw [rv64_divu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hv_lt,
        show (2000#64 : Word).toNat = BGS_NM by rfl, Nat.div_div_eq_div_mul, ← pow_succ,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _)
          (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_NM5)) (by decide)))]
    have hs1_mem : MemEqOutside [(0x11e0 + 8 * (baseOff + k), 0x11e0 + 8 * (baseOff + k) + 8)] s s1 := by
      apply SymState.memEqOutside
      intro kv hkv a ha; dsimp only [dhfRk2LoopSym.res] at hkv
      rcases List.mem_singleton.mp hkv with rfl
      dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h15]
      intro heq; have hnat := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK] at hnat
      rcases ha _ (List.mem_cons_self ..) with h1 | h2 <;> omega
    have hs1_get : s1.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + k))) =
        BitVec.ofNat 64 (unpackRank5 w ⟨k, by omega⟩).val := by
      rw [SymState.toState_getMem]; dsimp only [dhfRk2LoopSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, h15])]
      dsimp only [E.eval, BinOp.eval]; rw [h13, h14]
      apply BitVec.eq_of_toNat_eq
      rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hv_lt,
        show (2000#64 : Word).toNat = BGS_NM by rfl,
        bv_ofNat_toNat_of_lt (lt_trans (unpackRank5 w _).isLt (by decide))]; rfl
    obtain ⟨t, hstepsR, htpc, htpres, htmem, ht15, htget⟩ :=
      ih (k + 1) (by omega) s1 hs1_pc hs1_13
        ((regsPreserved_of_sym dhfPres2l s _) .x14 (by simp) |>.trans h14) hs1_15
        ((regsPreserved_of_sym dhfPres2l s _) .x16 (by simp) |>.trans h16)
    refine ⟨t, ?_, htpc, (regsPreserved_of_sym dhfPres2l s _).sgComp htpres, ?_, ht15, ?_⟩
    · simpa [dhfRk2LoopSym.res, show 5 + 5 * (rem + 1) = 5 * (rem + 1 + 1) by omega,
             show 11 + 11 * (rem + 1) = 11 * (rem + 1 + 1) by omega] using hblk.trans hstepsR
    · refine (hs1_mem.sgWeaken ?_).trans (htmem.sgWeaken ?_)
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
      · intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        have hpres_k : t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + k))) =
            s1.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * (baseOff + k))) := by
          apply htmem; intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega
        rw [hpres_k, hs1_get]
      | succ j' =>
        have hkeq : baseOff + k + (j' + 1) = baseOff + (k + 1) + j' := by omega
        have hkeq2 : k + (j' + 1) = k + 1 + j' := by omega
        rw [hkeq]; simpa only [hkeq2] using htget j' (by omega)

/-- Full specification of `decode_hmsg_fields` (`CODE_decode_hmsg_fields`, 100 insns). -/
theorem decodeHMsgFields_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg_fields)
    (ans : BitVec 256) (carry : Word) (s : MachineState)
    (hpc : s.pc = base) (hro : RodataAt s) (hout : HOutAt s ans)
    (ha0 : s.getReg .x10 = carry) :
    ∃ st cyc t, Steps image s st cyc t ∧
      cyc ≤ 400 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved decodeHMsgFieldsClob s t ∧
      MemEqOutside [hmsgFieldsRange] s t ∧
      DecodedHMsgAt t (mkGoodDigestOfAns ans) carry := by
  set gd := mkGoodDigestOfAns ans
  have hc := hro.hmsgConsts
  have hbase_ro : (0xfff920#64 : Word) = DATA_BASE + RO_HMSG_CONSTS := by decide
  have hbase_ho : (0x1040#64 : Word) = ADDR_HOUT := by decide
  have hbase_pos : (0x10e0#64 : Word) = ADDR_POS := by decide
  -- Block 0: 0..36 (writes ADDR_POS+40, +8, +16, +24, +32)
  have hblk0 := symRun_reloc dhf0Sym dhfIndep0 (CodeAt.sub hcode 0 36 (by decide)) s
    (by rw [hpc]; simp)
    (by dsimp only [Result.obligs, Oblig.all, dhf0Sym.res, Oblig.holds, Addr.eval, E.eval]; try decide)
  set s1 := dhf0Sym.res.st.toState s (dhf0Sym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1_pc : s1.pc = base + 0x90#64 := by
    rw [SymState.toState_pc]; dsimp only [dhf0Sym.res, E.eval]
    rw [BitVec.add_zero]; exact bv_reloc_pc0 base 0x90#64
  have hs1_mem : MemEqOutside [(0x10e8, 0x1110)] s s1 := by
    apply SymState.memEqOutside
    intro kv hkv a ha; dsimp only [dhf0Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [Addr.eval] at h)
  have hrem54_lt : hMsgRem54 ans < 2 ^ 64 := by have := (hMsgW1 ans).isLt; unfold hMsgRem54; omega
  have hmb_lt : HMSG_M1_BASE < 2 ^ 64 := by decide
  have hpos_def : HMSG_POS_ODD = 12493 := rfl
  have hn0_def : BGS_N0 = 512 := rfl
  have hnl_def : BGS_NL = 171 := rfl
  have hv1_lt : hMsgRem54 ans % HMSG_M1_BASE < HMSG_M1_BASE := Nat.mod_lt _ (by decide)
  have hpos_lt : (hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD < 12493 := Nat.mod_lt _ (by decide)
  have hrks_lt : (hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD < BGS_N0 * BGS_NL := by
    have hmb : HMSG_M1_BASE = HMSG_POS_ODD * (BGS_N0 * BGS_NL) := by decide
    rw [hmb] at hv1_lt; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_POS_ODD)).mpr (by rw [Nat.mul_comm]; exact hv1_lt)
  have hrks_lt64 : (hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD < 2 ^ 64 := lt_trans hrks_lt (by decide)
  have hs1_5 : s1.getReg .x5 = ADDR_HOUT := rfl
  have hs1_6 : s1.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval]; exact hbase_ro
  have hs1_7 : s1.getReg .x7 = ADDR_POS := rfl
  have hs1_11 : s1.getReg .x11 = hMsgW0 ans := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval]
    rw [hbase_ho, hout.1]
  have hs1_12 : s1.getReg .x12 = hMsgW1 ans := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval]
    rw [show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl, hout.2.1]
  have hs1_v1 : rv64_remu (s.getMem 0x1048#64 >>> 10) (s.getMem 0xfff930#64) =
      BitVec.ofNat 64 (hMsgRem54 ans % HMSG_M1_BASE) := by
    rw [show (0x1048#64 : Word) = ADDR_HOUT + 8#64 from rfl,
      show (0xfff930#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 16#64 from by decide,
      hout.2.1, hc.2.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), bv_shr_toNat, bv_ofNat_toNat_of_lt (by decide),
      bv_ofNat_toNat_of_lt (by omega)]; rfl
  have hs1_posHi : rv64_remu (BitVec.ofNat 64 (hMsgRem54 ans % HMSG_M1_BASE)) (s.getMem 0xfff958#64) =
      BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) := by
    rw [show (0xfff958#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 56#64 from by decide, hc.2.2.2.2.2.2.2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD) := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_10, hs1_v1, show (0xfff958#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 56#64 from by decide, hc.2.2.2.2.2.2.2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt hrks_lt64]
  have hs1_15 : s1.getReg .x15 = BitVec.ofNat 64 gd.lf0.val := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [sh_5, sh_10, sh_19]
    rw [hs1_v1, hs1_posHi, hbase_ho, hout.1, BitVec.or_comm]
    have hhi : rv64_remu (BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD)) 31#64 =
        BitVec.ofNat 64 (((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) % 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by omega),
        show (31#64 : Word).toNat = 31 by decide, bv_ofNat_toNat_of_lt (by omega)]
    have hlo : hMsgW0 ans &&& 31#64 = BitVec.ofNat 64 ((hMsgW0 ans).toNat % 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
        bv_and_mask_toNat _ 5 (by decide), bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
    rw [hhi, hlo]; rw [bv_or_shift_eq_add (k := 5) (show (hMsgW0 ans).toNat % 32 < 2 ^ 5 from Nat.mod_lt _ (by decide)) (by decide) (by have := Nat.mod_lt ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) (by decide : 0 < 31); omega)]
    congr 1; simp only [gd, mkGoodDigestOfAns, hMsgRem54]; omega
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 gd.lf1.val := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [sh_5, sh_10, sh_19]
    rw [hs1_v1, hs1_posHi, hbase_ho, hout.1, BitVec.or_comm]
    have hhi : rv64_remu (rv64_divu (BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD)) 31#64) 31#64 =
        BitVec.ofNat 64 ((((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / 31) % 31) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_remu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide),
        bv_ofNat_toNat_of_lt (by omega), show (31#64 : Word).toNat = 31 by decide,
        bv_ofNat_toNat_of_lt (by omega)]
    have hlo : (hMsgW0 ans >>> 5) &&& 31#64 = BitVec.ofNat 64 ((hMsgW0 ans).toNat / 32 % 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
        bv_and_mask_toNat _ 5 (by decide), bv_shr_toNat,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
    rw [hhi, hlo]; rw [bv_or_shift_eq_add (k := 5) (show (hMsgW0 ans).toNat / 32 % 32 < 2 ^ 5 from Nat.mod_lt _ (by decide)) (by decide) (by have := Nat.mod_lt (((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / 31) (by decide : 0 < 31); omega)]
    congr 1; simp only [gd, mkGoodDigestOfAns, hMsgRem54]; omega
  have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 gd.lf2.val := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_10, hbase_ho, hout.1]; apply BitVec.eq_of_toNat_eq
    rw [show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
      bv_and_mask_toNat _ 9 (by decide), bv_shr_toNat,
      bv_ofNat_toNat_of_lt (lt_trans gd.lf2.isLt (by decide))]; rfl
  have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 gd.lf3.val := by
    rw [SymState.toState_getReg]; dsimp only [dhf0Sym.res, RegFile.get, E.eval, BinOp.eval]
    simp only [sh_5, sh_10, sh_19]
    rw [hs1_v1, hs1_posHi, hbase_ho, hout.1, BitVec.or_comm]
    have hhi : rv64_divu (rv64_divu (BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD)) 31#64) 31#64 =
        BitVec.ofNat 64 ((((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / (31 * 31)) % 13) := by
      apply BitVec.eq_of_toNat_eq
      rw [rv64_divu_toNat _ _ (by decide), rv64_divu_toNat _ _ (by decide),
        bv_ofNat_toNat_of_lt (by omega), show (31#64 : Word).toNat = 31 by decide,
        Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt (by omega : ((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / (31 * 31) < 13), bv_ofNat_toNat_of_lt (by omega)]
    have hlo : (hMsgW0 ans >>> 19) &&& 31#64 = BitVec.ofNat 64 ((hMsgW0 ans).toNat / 2 ^ 19 % 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
        bv_and_mask_toNat _ 5 (by decide), bv_shr_toNat,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
    rw [hhi, hlo]; rw [bv_or_shift_eq_add (k := 5) (show (hMsgW0 ans).toNat / 2 ^ 19 % 32 < 2 ^ 5 from Nat.mod_lt _ (by decide)) (by decide) (by have := Nat.mod_lt (((hMsgRem54 ans % HMSG_M1_BASE) % HMSG_POS_ODD) / (31 * 31)) (by decide : 0 < 13); omega)]
    congr 1; simp only [gd, mkGoodDigestOfAns, hMsgRem54]; omega
  have hs1_lf : ∀ l < 4, s1.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.htLeafAt l) := by
    intro l hl
    rw [SymState.toState_getMem]; dsimp only [dhf0Sym.res]
    rcases l with _ | _ | _ | _ | k
    · rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
        sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs1_15
    · rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs1_16
    · rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs1_29
    · rw [sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact hs1_17
    · omega
  have hs1_carry : s1.getMem (ADDR_POS + 40#64) = carry := by
    rw [SymState.toState_getMem]; dsimp only [dhf0Sym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide),
      sgMemEval_cons_ne (by dsimp only [Addr.eval]; decide), sgMemEval_cons_eq (by dsimp only [Addr.eval]; decide)]; exact ha0
  -- Block 1: 37..53 (packs pos at ADDR_POS, writes uInit at ADDR_UINIT, sets up lf loop)
  have hblk1 := symRun_reloc dhf1Sym dhfIndep1 (CodeAt.sub hcode 36 13 (by decide)) s1 hs1_pc
    (by dsimp only [Result.obligs, Oblig.all, dhf1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, hs1_7]; decide)
  set s2 := dhf1Sym.res.st.toState s1 (dhf1Sym.res.pc.eval s1 + ((base + 0x90#64) - 0x1000#64))
  have hs2_pc : s2.pc = base + 0xc4#64 := by
    rw [SymState.toState_pc]; dsimp only [dhf1Sym.res, E.eval]
    exact bv_reloc_off base 0x90#64 0x1034#64 0xc4#64 (by decide)
  have hs2_mem1 : MemEqOutside [(0x10e0, 0x10e8), (0x1110, 0x1118)] s1 s2 := by
    apply SymState.memEqOutside
    intro kv hkv a ha; dsimp only [dhf1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs1_7]; intro heq; subst heq; rcases ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h <;> simp [ADDR_POS] at h
    · dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, hs1_7]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_POS] at h
  have hs2_pos : s2.getMem ADDR_POS = BitVec.ofNat 64 gd.posNat := by
    rw [SymState.toState_getMem]; dsimp only [dhf1Sym.res]
    rw [sgMemEval_cons_ne (by simp only [Addr.eval, E.eval, BinOp.eval, hs1_7] <;> decide),
      sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, hs1_7])]
    dsimp only [E.eval, BinOp.eval]; rw [sh_10, sh_20, sh_29, hs1_15, hs1_16, hs1_29, hs1_17]
    have h0 : gd.lf0.val < 992 := gd.lf0.isLt
    have h1 : gd.lf1.val < 992 := gd.lf1.isLt
    have h2 : gd.lf2.val < 512 := gd.lf2.isLt
    have h3 : gd.lf3.val < 416 := gd.lf3.isLt
    rw [bv_or_shift_eq_add (by omega : gd.lf0.val < 2 ^ 10) (by decide) (by omega),
      bv_or_shift_eq_add (by omega : gd.lf0.val + gd.lf1.val * 2 ^ 10 < 2 ^ 20) (by decide) (by omega),
      bv_or_shift_eq_add (by omega : gd.lf0.val + gd.lf1.val * 2 ^ 10 + gd.lf2.val * 2 ^ 20 < 2 ^ 29) (by decide) (by omega)]
    rfl
  have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 gd.uInit.val := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_24, hs1_11]; apply BitVec.eq_of_toNat_eq
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
      bv_and_mask_toNat _ 4 (by decide), bv_shr_toNat,
      bv_ofNat_toNat_of_lt (lt_trans gd.uInit.isLt (by decide))]; rfl
  have hs2_uinit : s2.getMem ADDR_UINIT = BitVec.ofNat 64 gd.uInit.val := by
    rw [SymState.toState_getMem]; dsimp only [dhf1Sym.res]
    rw [sgMemEval_cons_eq (by simp only [Addr.eval, E.eval, BinOp.eval, hs1_7] <;> decide)]; exact hs2_28
  -- Loop 1: 54..58 (leaves[0..8])
  obtain ⟨s3, hstepsLf, hs3_pc, hs3_presLf, hs3_memLf, hs3_31, hs3_lf08⟩ :=
    dhf_lf_loop hcode (hMsgW0 ans) 8 0 (by decide) s2 hs2_pc
      (by rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [sh_28, hs1_11])
      (by rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; rfl)
  -- Block Mid1: 59..73 (leaves[9..11], owners[0], sets up ow loop)
  have hs2_7 : s2.getReg .x7 = ADDR_POS := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; exact hs1_7
  have hs3_7 : s3.getReg .x7 = ADDR_POS := (hs3_presLf .x7 (by simp)).trans hs2_7
  have hblkM1 := symRun_reloc dhfMid1Sym dhfIndepM1 (CodeAt.sub hcode 54 12 (by decide)) s3 hs3_pc
    (by dsimp only [Result.obligs, Oblig.all, dhfMid1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [BitVec.add_zero, hs3_31, hs3_7]; decide)
  set s4 := dhfMid1Sym.res.st.toState s3 (dhfMid1Sym.res.pc.eval s3 + ((base + 0xd8#64) - 0x1000#64))
  have hs4_pc : s4.pc = base + 0x108#64 := by
    rw [SymState.toState_pc]; dsimp only [dhfMid1Sym.res, E.eval]
    exact bv_reloc_off base 0xd8#64 0x1030#64 0x108#64 (by decide)
  have hs4_mem3 : MemEqOutside [(0x1168, 0x1188)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha; dsimp only [dhfMid1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs3_7]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_POS] at h
    · dsimp only [Addr.eval, E.eval]; rw [hs3_31]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_LEAVES] at h
    · dsimp only [Addr.eval, E.eval]; rw [hs3_31]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_LEAVES] at h
    · dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, hs3_31]
      intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_LEAVES] at h
  have hs2_12 : s2.getReg .x12 = hMsgW1 ans := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; exact hs1_12
  have hs3_12 : s3.getReg .x12 = hMsgW1 ans := (hs3_presLf .x12 (by simp)).trans hs2_12
  have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 gd.uInit.val := (hs3_presLf .x28 (by simp)).trans hs2_28
  have hs4_lf_all : ∀ r < 12, s4.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.leaf r) := by
    intro r hr
    by_cases hr9 : r < 9
    · have hpres : s4.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) =
          s3.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) := by
        apply hs4_mem3; intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
        left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega
      rw [hpres]; have h := hs3_lf08 r hr9; simp only [Nat.zero_add] at h
      rw [h]; congr 1; simp only [gd, GoodDigest.leaf, show r < 11 by omega, ↓reduceDIte, mkGoodDigestOfAns, hr9, ↓reduceIte]
    · rw [SymState.toState_getMem]; dsimp only [dhfMid1Sym.res]
      have hrc : r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases hrc with rfl | rfl | rfl
      · rw [sgMemEval_cons_ne (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_7] <;> decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs3_31]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs3_31]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [BitVec.add_zero, hs3_31])]
        dsimp only [E.eval, BinOp.eval]; rw [hs3_12]; apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
          bv_and_mask_toNat _ 4 (by decide),
          bv_ofNat_toNat_of_lt (show gd.leaf 9 < 2 ^ 64 from lt_trans (gd.leaves0 ⟨9, by decide⟩).isLt (by decide))]; rfl
      · rw [sgMemEval_cons_ne (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_7] <;> decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs3_31]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs3_31]; decide)]
        dsimp only [E.eval, BinOp.eval]; rw [sh_4, hs3_12]; apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
          bv_and_mask_toNat _ 4 (by decide), bv_shr_toNat,
          bv_ofNat_toNat_of_lt (show gd.leaf 10 < 2 ^ 64 from lt_trans (gd.leaves0 ⟨10, by decide⟩).isLt (by decide))]; rfl
      · rw [sgMemEval_cons_ne (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_7] <;> decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs3_31]; decide)]
        dsimp only [E.eval, BinOp.eval]; rw [show ((8#64 : Word).toNat % 64) = 8 from rfl, hs3_12]; apply BitVec.eq_of_toNat_eq
        rw [show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
          bv_and_mask_toNat _ 2 (by decide), bv_shr_toNat,
          bv_ofNat_toNat_of_lt (show gd.leaf 11 < 2 ^ 64 from lt_trans gd.leaf11.isLt (by decide))]; rfl
  have hs4_ow0 : s4.getMem ADDR_OWNERS = BitVec.ofNat 64 (gd.owner 0) := by
    rw [SymState.toState_getMem]; dsimp only [dhfMid1Sym.res]
    rw [sgMemEval_cons_eq (by simp only [Addr.eval, E.eval, BinOp.eval, hs3_7] <;> decide)]; exact hs3_28
  -- Loop 2: 74..81 (owners[1..11])
  obtain ⟨s5, hstepsOw, hs5_pc, hs5_presOw, hs5_memOw, hs5_ow11⟩ :=
    dhf_ow_loop hcode gd 10 0 (by decide) s4 hs4_pc
      (by rw [SymState.toState_getReg]; dsimp only [dhfMid1Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_7]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [dhfMid1Sym.res, RegFile.get, E.eval]; exact hs3_28)
      (by rw [SymState.toState_getReg]; dsimp only [dhfMid1Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_7]; rfl)
      (by rw [SymState.toState_getReg]; dsimp only [dhfMid1Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs3_7]; rfl)
      (fun r hr => hs4_lf_all r (by omega))
  -- Block Rk01: 82..88 (writes ADDR_BGS_RK[0] and [11])
  have hs5_7 : s5.getReg .x7 = ADDR_POS :=
    (hs5_presOw .x7 (by simp)).trans ((regsPreserved_of_sym dhfPresM1 s3 _ .x7 (by simp)).trans hs3_7)
  have hblk01 := symRun_reloc dhfRk01Sym dhfIndep01 (CodeAt.sub hcode 74 6 (by decide)) s5 hs5_pc
    (by dsimp only [Result.obligs, Oblig.all, dhfRk01Sym.res, Oblig.holds, Addr.eval, E.eval]; simp only [hs5_7]; decide)
  set s6 := dhfRk01Sym.res.st.toState s5 (dhfRk01Sym.res.pc.eval s5 + ((base + 0x128#64) - 0x1000#64))
  have hs6_pc : s6.pc = base + 0x140#64 := by
    rw [SymState.toState_pc]; dsimp only [dhfRk01Sym.res, E.eval]
    exact bv_reloc_off base 0x128#64 0x1018#64 0x140#64 (by decide)
  have hs6_mem5 : MemEqOutside [(0x11e0, 0x11e8), (0x1238, 0x1240)] s5 s6 := by
    apply SymState.memEqOutside
    intro kv hkv a ha; dsimp only [dhfRk01Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs5_7]; intro heq; subst heq; rcases ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h <;> simp [ADDR_POS] at h
    · dsimp only [Addr.eval, E.eval]; rw [hs5_7]; intro heq; subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_POS] at h
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD) := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; exact hs1_13
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 ((hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD) :=
    (hs5_presOw .x13 (by simp)).trans ((regsPreserved_of_sym dhfPresM1 s3 _ .x13 (by simp)).trans
      ((hs3_presLf .x13 (by simp)).trans hs2_13))
  have hs6_rk0 : s6.getMem ADDR_BGS_RK = BitVec.ofNat 64 (gd.rank 0) := by
    rw [SymState.toState_getMem]; dsimp only [dhfRk01Sym.res]
    rw [sgMemEval_cons_ne (by simp only [Addr.eval, E.eval, BinOp.eval, hs5_7] <;> decide), sgMemEval_cons_eq (by simp only [Addr.eval, E.eval, BinOp.eval, hs5_7] <;> decide)]
    dsimp only [E.eval, BinOp.eval]; rw [hs5_13]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hrks_lt64,
      show (512#64 : Word).toNat = BGS_N0 by decide,
      bv_ofNat_toNat_of_lt (show gd.rank 0 < 2 ^ 64 from lt_trans gd.rk0.isLt (by decide))]; rfl
  have hs6_rk11 : s6.getMem (ADDR_BGS_RK + 88#64) = BitVec.ofNat 64 (gd.rank 11) := by
    rw [SymState.toState_getMem]; dsimp only [dhfRk01Sym.res]
    rw [sgMemEval_cons_eq (by simp only [Addr.eval, E.eval, BinOp.eval, hs5_7] <;> decide)]
    dsimp only [E.eval, BinOp.eval]; rw [hs5_13]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt hrks_lt64,
      show (512#64 : Word).toNat = BGS_N0 by decide,
      bv_ofNat_toNat_of_lt (show gd.rank 11 < 2 ^ 64 from lt_trans gd.rk11.isLt (by decide))]
    have hlt159 : ((hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD) / BGS_N0 < BGS_NL := by
      have : (hMsgRem54 ans % HMSG_M1_BASE) / HMSG_POS_ODD < 512 * 171 := hrks_lt
      rw [hn0_def, hnl_def]; omega
    simp only [gd, GoodDigest.rank, mkGoodDigestOfAns, hMsgRem54, show (11 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact (Nat.mod_eq_of_lt hlt159).symm
  -- Combine MemEqOutside s -> s6
  have hs6_mem_all : MemEqOutside [hmsgFieldsRange] s s6 := by
    have h1 : MemEqOutside [hmsgFieldsRange] s s1 := hs1_mem.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    have h2 : MemEqOutside [hmsgFieldsRange] s1 s2 := hs2_mem1.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    have h3 : MemEqOutside [hmsgFieldsRange] s2 s3 := hs3_memLf.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    have h4 : MemEqOutside [hmsgFieldsRange] s3 s4 := hs4_mem3.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    have h5 : MemEqOutside [hmsgFieldsRange] s4 s5 := hs5_memOw.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    have h6 : MemEqOutside [hmsgFieldsRange] s5 s6 := hs6_mem5.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩)
    exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  have hs6_hout : HOutAt s6 ans := hout.of_memEqOutside hs6_mem_all (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; decide)
  have hs6_ro : RodataAt s6 := hro.of_memEqOutside hs6_mem_all (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs2_5 : s2.getReg .x5 = ADDR_HOUT := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; exact hs1_5
  have hs2_6 : s2.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by
    rw [SymState.toState_getReg]; dsimp only [dhf1Sym.res, RegFile.get, E.eval]; exact hs1_6
  have hs6_5 : s6.getReg .x5 = ADDR_HOUT :=
    (regsPreserved_of_sym dhfPres01 s5 _ .x5 (by simp)).trans
      ((hs5_presOw .x5 (by simp)).trans ((regsPreserved_of_sym dhfPresM1 s3 _ .x5 (by simp)).trans
        ((hs3_presLf .x5 (by simp)).trans hs2_5)))
  have hs6_6 : s6.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS :=
    (regsPreserved_of_sym dhfPres01 s5 _ .x6 (by simp)).trans
      ((hs5_presOw .x6 (by simp)).trans ((regsPreserved_of_sym dhfPresM1 s3 _ .x6 (by simp)).trans
        ((hs3_presLf .x6 (by simp)).trans hs2_6)))
  have hs6_30 : s6.getReg .x30 = ADDR_BGS_RK := by
    rw [SymState.toState_getReg]; dsimp only [dhfRk01Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs5_7]; rfl
  -- Block Rk2Init: 89..94
  have hblk2i := symRun_reloc dhfRk2InitSym dhfIndep2i (CodeAt.sub hcode 80 6 (by decide)) s6 hs6_pc
    (by dsimp only [Result.obligs, Oblig.all, dhfRk2InitSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs6_6, hs6_5]; decide)
  set s7 := dhfRk2InitSym.res.st.toState s6 (dhfRk2InitSym.res.pc.eval s6 + ((base + 0x140#64) - 0x1000#64))
  have hs7_pc : s7.pc = base + 0x158#64 := by
    rw [SymState.toState_pc]; dsimp only [dhfRk2InitSym.res, E.eval]
    exact bv_reloc_off base 0x140#64 0x1018#64 0x158#64 (by decide)
  have hs7_mem6 : MemEqOutside [] s6 s7 := memEqOutside_of_sym_empty dhfMem2i s6 _
  have hs7_31 : s7.getReg .x31 = BitVec.ofNat 64 HMSG_NM5 := by
    rw [SymState.toState_getReg]; dsimp only [dhfRk2InitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs6_6, hs6_ro.hmsgConsts.2.2.2.1]
  have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 (((hMsgW2 ans).toNat % HMSG_NM5) / BGS_NM ^ 0) := by
    rw [SymState.toState_getReg]; dsimp only [dhfRk2InitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs6_5, hs6_6, hs6_hout.2.2.1, hs6_ro.hmsgConsts.2.2.2.1]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by decide), pow_zero, Nat.div_one,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_NM5)) (by decide))]
  have hs7_14 : s7.getReg .x14 = 2000#64 := rfl
  -- Loop 3: 95..99 (rk[1..5])
  obtain ⟨s8, hstepsRk2, hs8_pc, hs8_pres2, hs8_mem2, hs8_15, hs8_rk15⟩ :=
    dhf_rk5_loop (CodeAt.sub hcode 86 5 (by decide)) (hMsgW2 ans) 1 (Or.inl rfl) 4 0 (by decide) s7 hs7_pc
      hs7_13 hs7_14
      (by rw [SymState.toState_getReg]; dsimp only [dhfRk2InitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs6_30])
      (by rw [SymState.toState_getReg]; dsimp only [dhfRk2InitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs6_30])
  -- Block Rk3Init: 100..102
  have hs8_pc' : s8.pc = base + 0x16c#64 := by rw [hs8_pc, BitVec.add_assoc]; rfl
  have hs8_5 : s8.getReg .x5 = ADDR_HOUT :=
    (hs8_pres2 .x5 (by simp)).trans ((regsPreserved_of_sym dhfPres2i s6 _ .x5 (by simp)).trans hs6_5)
  have hs8_30 : s8.getReg .x30 = ADDR_BGS_RK :=
    (hs8_pres2 .x30 (by simp)).trans ((regsPreserved_of_sym dhfPres2i s6 _ .x30 (by simp)).trans hs6_30)
  have hs8_31 : s8.getReg .x31 = BitVec.ofNat 64 HMSG_NM5 := (hs8_pres2 .x31 (by simp)).trans hs7_31
  have hs8_hout : HOutAt s8 ans :=
    hs6_hout.of_memEqOutside ((hs7_mem6.sgWeaken (by intro _ h; simp at h)).trans hs8_mem2)
      (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; decide)
  have hblk3i := symRun_reloc dhfRk3InitSym dhfIndep3i (CodeAt.sub hcode 91 3 (by decide)) s8 hs8_pc'
    (by dsimp only [Result.obligs, Oblig.all, dhfRk3InitSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs8_5]; decide)
  set s9 := dhfRk3InitSym.res.st.toState s8 (dhfRk3InitSym.res.pc.eval s8 + ((base + 0x16c#64) - 0x1000#64))
  have hs9_pc : s9.pc = base + 0x178#64 := by
    rw [SymState.toState_pc]; dsimp only [dhfRk3InitSym.res, E.eval]
    exact bv_reloc_off base 0x16c#64 0x100c#64 0x178#64 (by decide)
  have hs9_mem8 : MemEqOutside [] s8 s9 := memEqOutside_of_sym_empty dhfMem3i s8 _
  have hs9_13 : s9.getReg .x13 = BitVec.ofNat 64 (((hMsgW3 ans).toNat % HMSG_NM5) / BGS_NM ^ 0) := by
    rw [SymState.toState_getReg]; dsimp only [dhfRk3InitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs8_5, hs8_31, hs8_hout.2.2.2]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by decide), pow_zero, Nat.div_one,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_NM5)) (by decide))]
  -- Loop 4: 103..107 (rk[6..10]) — dhfRk3Loop = dhfRk2Loop identically!
  obtain ⟨s10, hstepsRk3, hs10_pc, hs10_pres3, hs10_mem3, _, hs10_rk610⟩ :=
    dhf_rk5_loop (show CodeAt image (base + BitVec.ofNat 64 (4 * 94)) dhfRk2Loop from CodeAt.sub hcode 94 5 (by decide)) (hMsgW3 ans) 6 (Or.inr rfl) 4 0 (by decide) s9 hs9_pc
      hs9_13 ((regsPreserved_of_sym dhfPres3i s8 _ .x14 (by simp)).trans ((hs8_pres2 .x14 (by simp)).trans hs7_14))
      ((regsPreserved_of_sym dhfPres3i s8 _ .x15 (by simp)).trans hs8_15)
      (by rw [SymState.toState_getReg]; dsimp only [dhfRk3InitSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs8_30])
  -- insn 108: ret
  have hs10_pc' : s10.pc = base + 0x18c#64 := by rw [hs10_pc, BitVec.add_assoc]; rfl
  have hret := Steps.of_ret hcode 99 rfl s10 hs10_pc'
  set t := s10.setPC (s10.getReg .x1 &&& ~~~1#64)
  -- Collect MemEqOutside & RegsPreserved
  have hmem_s6_t : MemEqOutside [(0x11e8, 0x1238)] s6 t := by
    have h7 : MemEqOutside [(0x11e8, 0x1238)] s6 s7 := hs7_mem6.sgWeaken (by intro _ h; simp at h)
    have h8 : MemEqOutside [(0x11e8, 0x1238)] s7 s8 := hs8_mem2.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x11e8, 0x1238), List.mem_cons_self .., by decide, by decide⟩)
    have h9 : MemEqOutside [(0x11e8, 0x1238)] s8 s9 := hs9_mem8.sgWeaken (by intro _ h; simp at h)
    have h10 : MemEqOutside [(0x11e8, 0x1238)] s9 s10 := hs10_mem3.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x11e8, 0x1238), List.mem_cons_self .., by decide, by decide⟩)
    exact (((h7.trans h8).trans h9).trans h10).trans (fun _ _ => rfl)
  have hmem_all : MemEqOutside [hmsgFieldsRange] s t :=
    hs6_mem_all.trans (hmem_s6_t.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨hmsgFieldsRange, List.mem_cons_self .., by decide, by decide⟩))
  have hpres_all : RegsPreserved decodeHMsgFieldsClob s t := by
    have hp01 : RegsPreserved decodeHMsgFieldsClob s s2 :=
      (regsPreserved_of_sym dhfPres0 s _).sgComp (regsPreserved_of_sym dhfPres1 s1 _)
    have hp23 : RegsPreserved decodeHMsgFieldsClob s2 s3 :=
      hs3_presLf.sgWeaken (by decide)
    have hp34 : RegsPreserved decodeHMsgFieldsClob s3 s4 :=
      (regsPreserved_of_sym dhfPresM1 s3 _).sgWeaken (by decide)
    have hp45 : RegsPreserved decodeHMsgFieldsClob s4 s5 :=
      hs5_presOw.sgWeaken (by decide)
    have hp56 : RegsPreserved decodeHMsgFieldsClob s5 s6 :=
      (regsPreserved_of_sym dhfPres01 s5 _).sgWeaken (by decide)
    have hp67 : RegsPreserved decodeHMsgFieldsClob s6 s7 :=
      (regsPreserved_of_sym dhfPres2i s6 _).sgWeaken (by decide)
    have hp78 : RegsPreserved decodeHMsgFieldsClob s7 s8 :=
      hs8_pres2.sgWeaken (by decide)
    have hp89 : RegsPreserved decodeHMsgFieldsClob s8 s9 :=
      (regsPreserved_of_sym dhfPres3i s8 _).sgWeaken (by decide)
    have hp910 : RegsPreserved decodeHMsgFieldsClob s9 s10 :=
      hs10_pres3.sgWeaken (by decide)
    exact (((((((((hp01.sgComp hp23).sgComp hp34).sgComp hp45).sgComp hp56).sgComp hp67).sgComp hp78).sgComp hp89).sgComp hp910).sgComp (fun _ _ => rfl))
  have hsteps_all : Steps image s _ _ t :=
    ((((((((((hblk0.trans hblk1).trans hstepsLf).trans hblkM1).trans hstepsOw).trans hblk01).trans hblk2i).trans hstepsRk2).trans hblk3i).trans hstepsRk3).trans hret)
  have hmem_s2_t : MemEqOutside [(0x1120, 0x1240)] s2 t := by
    have h3 : MemEqOutside [(0x1120, 0x1240)] s2 s3 := hs3_memLf.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1120, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h4 : MemEqOutside [(0x1120, 0x1240)] s3 s4 := hs4_mem3.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1120, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h5 : MemEqOutside [(0x1120, 0x1240)] s4 s5 := hs5_memOw.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1120, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h6 : MemEqOutside [(0x1120, 0x1240)] s5 s6 := hs6_mem5.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> exact ⟨(0x1120, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h7 : MemEqOutside [(0x1120, 0x1240)] s6 t := hmem_s6_t.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1120, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    exact (((h3.trans h4).trans h5).trans h6).trans h7
  have hmem_s4_t : MemEqOutside [(0x1188, 0x1240)] s4 t := by
    have h5 : MemEqOutside [(0x1188, 0x1240)] s4 s5 := hs5_memOw.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1188, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h6 : MemEqOutside [(0x1188, 0x1240)] s5 s6 := hs6_mem5.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> exact ⟨(0x1188, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h7 : MemEqOutside [(0x1188, 0x1240)] s6 t := hmem_s6_t.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x1188, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    exact (h5.trans h6).trans h7
  have hmem_s5_t : MemEqOutside [(0x11e0, 0x1240)] s5 t := by
    have h6 : MemEqOutside [(0x11e0, 0x1240)] s5 s6 := hs6_mem5.sgWeaken (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl <;> exact ⟨(0x11e0, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    have h7 : MemEqOutside [(0x11e0, 0x1240)] s6 t := hmem_s6_t.sgWeaken (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; exact ⟨(0x11e0, 0x1240), List.mem_cons_self .., by decide, by decide⟩)
    exact h6.trans h7
  refine ⟨_, _, t, hsteps_all, by decide, ?_, hpres_all, hmem_all, ?_⟩
  · change s10.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
    have h1 := hpres_all .x1 (by simp [decodeHMsgFieldsClob])
    change s10.getReg .x1 = s.getReg .x1 at h1; rw [h1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem_s2_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_pos]
    · intro l hl
      rw [hmem_s2_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                          left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_POS]; omega)]
      rw [hs2_mem1 _ (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
                         · right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_POS]; omega
                         · left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_POS]; omega)]
      exact hs1_lf l hl
    · rw [hmem_s2_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]
      rw [hs2_mem1 _ (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
                         · right; decide
                         · left; decide)]
      exact hs1_carry
    · rw [hmem_s2_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs2_uinit]
    · intro r hr
      rw [hmem_s4_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                          left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_LEAVES]; omega)]
      exact hs4_lf_all r hr
    · intro r hr
      rw [hmem_s5_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                          left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_OWNERS]; omega)]
      cases r with
      | zero =>
        rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [hs5_memOw _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide)]
        exact hs4_ow0
      | succ r' =>
        have h := hs5_ow11 r' (by omega)
        simpa [show 0 + 1 + r' = r' + 1 by omega] using h
    · intro r hr
      by_cases hr0 : r = 0
      · subst hr0; rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
        rw [hmem_s6_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; left; decide), hs6_rk0]
      · by_cases hr11 : r = 11
        · subst hr11
          rw [hmem_s6_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; right; decide), hs6_rk11]
        · by_cases hr6 : r < 6
          · have hmem_s8_t : MemEqOutside [(0x1210, 0x1238)] s8 t :=
              ((hs9_mem8.sgWeaken (by intro _ h; simp at h)).trans hs10_mem3).trans (fun _ _ => rfl)
            rw [hmem_s8_t _ (by intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
                                left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_RK]; omega)]
            have h := hs8_rk15 (r - 1) (by omega)
            rw [show 1 + 0 + (r - 1) = r by omega] at h
            rw [h]; congr 1
            simp only [gd, GoodDigest.rank, hr0, hr11, show r - 1 < 10 by omega, ↓reduceIte, ↓reduceDIte,
              mkGoodDigestOfAns, show r - 1 < 5 by omega, Nat.zero_add]
          · have h := hs10_rk610 (r - 6) (by omega)
            rw [show 6 + 0 + (r - 6) = r by omega] at h
            change s10.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) = _
            rw [h]; congr 1
            simp only [gd, GoodDigest.rank, hr0, hr11, show r - 1 < 10 by omega, ↓reduceIte, ↓reduceDIte,
              mkGoodDigestOfAns, show ¬ (r - 1 < 5) by omega, Nat.zero_add]
            congr 1

end ShrincsGolfCandidate.M167_2832.Machine.SgHMsgProof
