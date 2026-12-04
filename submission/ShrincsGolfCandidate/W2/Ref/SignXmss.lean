import ShrincsGolfCandidate.W2.Ref.SignHt

/-!
# Wave 2 Sign XMSS Tree Subroutine Refinement (`SignXmss`)

Exact trace refinement and cycle bounds for `signImage`'s `procXmssTreeSign` (`idx 440..499`)
matching `W2.Spec.xmssTree`.
-/

namespace ShrincsGolfCandidate.W2.Ref.SignXmss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignHt

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384


private theorem add_allOnes_eq (h : Nat) (_hh : h < 2 ^ 64 - 1) :
    BitVec.ofNat 64 (h + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem blkXmssSPickR_sc :
    blkXmssSPickR.res.steps = 3 ∧ blkXmssSPickR.res.cycles = 3 := ⟨rfl, rfl⟩
private theorem blkXmssSPickL_sc :
    blkXmssSPickL.res.steps = 4 ∧ blkXmssSPickL.res.cycles = 4 := ⟨rfl, rfl⟩
/-! ### Level 3: `procXmssTreeSign` (`idx 440..499`) -/

def S_XMSS_S_OVERHEAD : Nat :=
  1 + blkXmssSEnter.res.steps + blkXmssSMid.res.steps +
  (blkXmssSChk.res.steps + 1 + blkXmssSDir.res.steps + 1 + blkXmssSPickL.res.steps) +
  blkXmssSPreHash.res.steps + 1 + blkXmssSPostHash.res.steps + 1

def C_XMSS_S_OVERHEAD : Nat :=
  1 + blkXmssSEnter.res.cycles + blkXmssSMid.res.cycles +
  (blkXmssSChk.res.cycles + 1 + blkXmssSDir.res.cycles + 1 + blkXmssSPickL.res.cycles) +
  blkXmssSPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkXmssSPostHash.res.cycles + 1

def S_XMSS_S_MAX : Nat → Nat
  | 0 => 2 + S_LEAF_S_MAX
  | h + 1 => 2 * S_XMSS_S_MAX h + S_XMSS_S_OVERHEAD

def C_XMSS_S_MAX : Nat → Nat
  | 0 => 2 + C_LEAF_S_MAX
  | h + 1 => 2 * C_XMSS_S_MAX h + C_XMSS_S_OVERHEAD

theorem xmssTreeCompressions_zero : xmssTreeCompressions 0 = WOTS_LEAF_COMPRESSIONS := by
  unfold xmssTreeCompressions; simp

theorem xmssTreeCompressions_succ (h : Nat) :
    xmssTreeCompressions (h + 1) = 2 * xmssTreeCompressions h + 1 := by
  unfold xmssTreeCompressions
  have hp : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hge : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rw [hp]
  have hmul : 2 * 2 ^ h * WOTS_LEAF_COMPRESSIONS = 2 * (2 ^ h * WOTS_LEAF_COMPRESSIONS) := by ring
  omega

/-! #### Top-level block accessor lemmas for `procXmssTreeSign` -/

private theorem blkXmssSEnter_regs (s : MachineState) :
    (blkXmssSEnter.res.toState s).pc = pcAt IDX_procXmssTreeSign ∧
    (blkXmssSEnter.res.toState s).getReg sp = s.getReg sp + BitVec.ofInt 64 (-48) ∧
    (blkXmssSEnter.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkXmssSEnter.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkXmssSEnter.res.toState s).getReg ra = pcAt 399 ∧
    (blkXmssSEnter.res.toState s).getReg s0 = s.getReg a0 ∧
    (blkXmssSEnter.res.toState s).getReg s1 = s.getReg a1 ∧
    (blkXmssSEnter.res.toState s).getReg a0 = s.getReg a0 + 0xffffffffffffffff#64 ∧
    (blkXmssSEnter.res.toState s).getReg a1 = s.getReg a1 ∧
    (blkXmssSEnter.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssSEnter.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssSEnter.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssSEnter.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssSEnter.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssSEnter.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssSEnter.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssSEnter.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssSEnter.res.toState s).getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkXmssSEnter_stack (s : MachineState) (hsp_lo : 0xF00000 + 48 ≤ (s.getReg sp).toNat) :
    (blkXmssSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-48)) = s.getReg ra ∧
    (blkXmssSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-40)) = s.getReg s0 ∧
    (blkXmssSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-32)) = s.getReg s1 ∧
    (∀ a : Word, (a.toNat < (s.getReg sp).toNat - 48 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      (blkXmssSEnter.res.toState s).getMem a = s.getMem a) := by
  have h48 : (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = (s.getReg sp).toNat - 48 :=
    sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
  have h40 : (s.getReg sp + BitVec.ofInt 64 (-40)).toNat = (s.getReg sp).toNat - 40 :=
    sp_add_neg_toNat _ _ 40 (toNat_ofInt_neg 40 (by omega) (by omega)) (by omega) (by omega)
  have h32 : (s.getReg sp + BitVec.ofInt 64 (-32)).toNat = (s.getReg sp).toNat - 32 :=
    sp_add_neg_toNat _ _ 32 (toNat_ofInt_neg 32 (by omega) (by omega)) (by omega) (by omega)
  have h48' : (0xffffffffffffffd0#64 : Word) = BitVec.ofInt 64 (-48) := by decide
  have h40' : (0xffffffffffffffd8#64 : Word) = BitVec.ofInt 64 (-40) := by decide
  have h32' : (0xffffffffffffffe0#64 : Word) = BitVec.ofInt 64 (-32) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkXmssSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h48, h32]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h48, h40]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h40, h32]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSEnter.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32'])]; rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkXmssSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h32]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h40]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48', h48]; omega)]
    rfl

private theorem blkXmssSMid_regs (s : MachineState) (h startIdx : Nat) (hh : h ≤ 8)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (h + 1)) (hs1 : s.getReg s1 = BitVec.ofNat 64 startIdx)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSMid.res.toState s).pc = pcAt IDX_procXmssTreeSign ∧
    (blkXmssSMid.res.toState s).getReg ra = pcAt 401 ∧
    (blkXmssSMid.res.toState s).getReg a0 = BitVec.ofNat 64 h ∧
    (blkXmssSMid.res.toState s).getReg a1 = BitVec.ofNat 64 (startIdx + 2 ^ h) ∧
    CalleeSavedEq s (blkXmssSMid.res.toState s) := by
  have ha0 : s.getReg s0 + 0xffffffffffffffff#64 = BitVec.ofNat 64 h := by
    rw [hs0]; exact add_allOnes_eq h (by omega)
  refine ⟨rfl, rfl, ha0, ?_, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩⟩
  change s.getReg s1 + (1#64 <<< ((s.getReg s0 + 0xffffffffffffffff#64).toNat % 64)) = _
  rw [hs1, ha0]
  apply BitVec.eq_of_toNat_eq
  have hhlt : h < 64 := by omega
  have h1 : (1#64 : Word).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega), Nat.mod_eq_of_lt hhlt, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt (show 2 ^ h < 2 ^ 64 from Nat.pow_lt_pow_right (by omega) hhlt)]
  simp [Nat.add_mod]

private theorem blkXmssSMid_mem (s : MachineState) (hsp_hi : (s.getReg sp).toNat + 48 ≤ MEMORY_BYTES) :
    (blkXmssSMid.res.toState s).getMem (s.getReg sp + 24#64) = s.getReg a0 ∧
    (blkXmssSMid.res.toState s).getMem (s.getReg sp + 32#64) = s.getReg a1 ∧
    (∀ a : Word, a ≠ s.getReg sp + 24#64 → a ≠ s.getReg sp + 32#64 →
      (blkXmssSMid.res.toState s).getMem a = s.getMem a) := by
  have h24 : (s.getReg sp + 24#64).toNat = (s.getReg sp).toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h32 : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkXmssSMid.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h24, h32]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSMid.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · intro a h0 h1
    rw [Result_toState_getMem]; dsimp only [blkXmssSMid.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h1 (BitVec.eq_of_toNat_eq h)),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h0 (BitVec.eq_of_toNat_eq h))]
    rfl

private theorem blkXmssSChk_regs (s : MachineState) (h startIdx targetLeaf : Nat)
    (hh : h ≤ 8) (hstart : startIdx < 2 ^ 16) (htgt : targetLeaf < 2 ^ 16)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (h + 1)) (hs1 : s.getReg s1 = BitVec.ofNat 64 startIdx)
    (htgt_m : s.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSChk.res.toState s).pc = pcAt 404 ∧
    (blkXmssSChk.res.toState s).getReg t0 = BitVec.ofNat 64 targetLeaf ∧
    (blkXmssSChk.res.toState s).getReg t1 = BitVec.ofNat 64 (targetLeaf / 2 ^ (h + 1)) ∧
    (blkXmssSChk.res.toState s).getReg t2 = BitVec.ofNat 64 (startIdx / 2 ^ (h + 1)) ∧
    (blkXmssSChk.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkXmssSChk.res.toState s).getReg a1 = s.getReg a1 ∧
    CalleeSavedEq s (blkXmssSChk.res.toState s) ∧
    (∀ a : Word, (blkXmssSChk.res.toState s).getMem a = s.getMem a) := by
  have hsrl : ∀ x : Nat, x < 2 ^ 16 →
      (BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) = BitVec.ofNat 64 (x / 2 ^ (h + 1)) := by
    intro x hx; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show h + 1 < 64 by omega),
      Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  refine ⟨rfl, htgt_m, ?_, ?_, rfl, rfl,
    ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩, fun _ => rfl⟩
  · change s.getMem 0x3368#64 >>> ((s.getReg s0).toNat % 64) = _; rw [htgt_m, hs0]; exact hsrl targetLeaf htgt
  · change s.getReg s1 >>> ((s.getReg s0).toNat % 64) = _; rw [hs1, hs0]; exact hsrl startIdx hstart

private theorem blkXmssSDir_regs (s : MachineState) (h targetLeaf : Nat)
    (hh : h ≤ 8) (htgt : targetLeaf < 2 ^ 16)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (h + 1))
    (ht0 : s.getReg t0 = BitVec.ofNat 64 targetLeaf)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSDir.res.toState s).pc = pcAt 410 ∧
    (blkXmssSDir.res.toState s).getReg t4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * h) ∧
    (blkXmssSDir.res.toState s).getReg t1 = BitVec.ofNat 64 ((targetLeaf / 2 ^ h) % 2) ∧
    (blkXmssSDir.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkXmssSDir.res.toState s).getReg a1 = s.getReg a1 ∧
    CalleeSavedEq s (blkXmssSDir.res.toState s) ∧
    (∀ a : Word, (blkXmssSDir.res.toState s).getMem a = s.getMem a) := by
  have hm1 : s.getReg s0 + 0xffffffffffffffff#64 = BitVec.ofNat 64 h := by
    rw [hs0]; exact add_allOnes_eq h (by omega)
  refine ⟨rfl, ?_, ?_, rfl, rfl,
    ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩, fun _ => rfl⟩
  · change ((s.getReg s0 + 0xffffffffffffffff#64) <<< 4) + 0x3000#64 = _
    rw [hm1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, SIGN_SCRATCH_BASE]; omega
  · change (s.getReg t0 >>> ((s.getReg s0 + 0xffffffffffffffff#64).toNat % 64)) &&& 1#64 = _
    rw [ht0, hm1]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1#64 : Word).toNat = 1 := rfl
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, h1, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show h < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show h < 64 by omega),
      Nat.mod_eq_of_lt (show targetLeaf < 2 ^ 64 by omega), Nat.and_one_is_mod]
    have hlt2 : (targetLeaf / 2 ^ h) % 2 < 2 := Nat.mod_lt _ (by omega)
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem blkXmssSPickR_spec (s : MachineState) (h : Nat) (hh : h ≤ 8)
    (ht4 : s.getReg t4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * h))
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSPickR.res.toState s).pc = pcAt IDX_xmssRecHash ∧
    (blkXmssSPickR.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkXmssSPickR.res.toState s).getReg a1 = s.getReg a1 ∧
    CalleeSavedEq s (blkXmssSPickR.res.toState s) ∧
    (blkXmssSPickR.res.toState s).getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h)) = s.getReg a0 ∧
    (blkXmssSPickR.res.toState s).getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8)) = s.getReg a1 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) →
      a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) →
      (blkXmssSPickR.res.toState s).getMem a = s.getMem a) := by
  have ha0 : (s.getReg t4 + 0x140#64).toNat = SIGN_SCRATCH_BASE + 0x140 + 16 * h := by
    rw [ht4, BitVec.toNat_add]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
  have ha8 : (s.getReg t4 + 0x148#64).toNat = SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8 := by
    rw [ht4, BitVec.toNat_add]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
  refine ⟨rfl, rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha0]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPickR.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)]; rfl
  · intro a hne0 hne1
    rw [Result_toState_getMem]; dsimp only [blkXmssSPickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; intro heq; exact hne1 (BitVec.eq_of_toNat_eq (by rw [heq]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega))),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha0]; intro heq; exact hne0 (BitVec.eq_of_toNat_eq (by rw [heq]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)))]
    rfl

private theorem blkXmssSPickL_spec (s : MachineState) (h : Nat) (hh : h ≤ 8)
    (ht4 : s.getReg t4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * h))
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSPickL.res.toState s).pc = pcAt IDX_xmssRecHash ∧
    (blkXmssSPickL.res.toState s).getReg a0 = s.getReg a0 ∧
    (blkXmssSPickL.res.toState s).getReg a1 = s.getReg a1 ∧
    CalleeSavedEq s (blkXmssSPickL.res.toState s) ∧
    (blkXmssSPickL.res.toState s).getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h)) = s.getMem (s.getReg sp + 24#64) ∧
    (blkXmssSPickL.res.toState s).getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8)) = s.getMem (s.getReg sp + 32#64) ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) →
      a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) →
      (blkXmssSPickL.res.toState s).getMem a = s.getMem a) := by
  have ha0 : (s.getReg t4 + 0x140#64).toNat = SIGN_SCRATCH_BASE + 0x140 + 16 * h := by
    rw [ht4, BitVec.toNat_add]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
  have ha8 : (s.getReg t4 + 0x148#64).toNat = SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8 := by
    rw [ht4, BitVec.toNat_add]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
  refine ⟨rfl, rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha0]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPickL.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)]; rfl
  · intro a hne0 hne1
    rw [Result_toState_getMem]; dsimp only [blkXmssSPickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha8]; intro heq; exact hne1 (BitVec.eq_of_toNat_eq (by rw [heq]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega))),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x29 = t4 from rfl, ha0]; intro heq; exact hne0 (BitVec.eq_of_toNat_eq (by rw [heq]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)))]
    rfl

private theorem blkXmssSPreHash_regs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkXmssSPreHash.res.toState s).pc = pcAt IDX_hashEcall ∧
    (blkXmssSPreHash.res.toState s).getReg .x5 = 0 ∧
    (blkXmssSPreHash.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkXmssSPreHash.res.toState s).getReg .x11 = 64#64 ∧
    (blkXmssSPreHash.res.toState s).getReg .x12 = 0x2180#64 ∧
    CalleeSavedEq s (blkXmssSPreHash.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩⟩

private theorem blkXmssSPreHash_mem (s : MachineState) :
    (blkXmssSPreHash.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 6#64) ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2008#64 = (((s.getReg s1 >>> ((s.getReg s0).toNat % 64)) <<< 16) ||| s.getReg s0) ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2010#64 = s.getMem (s.getReg sp + 24#64) ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2018#64 = s.getMem (s.getReg sp + 32#64) ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2020#64 = s.getReg a0 ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2028#64 = s.getReg a1 ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkXmssSPreHash.res.toState s).getMem 0x2038#64 = 0#64 ∧
    (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → (blkXmssSPreHash.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha; rw [Result_toState_getMem]; dsimp only [blkXmssSPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro heq; subst heq; simp only [BitVec.toNat_ofNat] at ha; omega)]
    rfl

private theorem blkXmssSPostHash_regs (s : MachineState) :
    (blkXmssSPostHash.res.toState s).pc = pcAt IDX_forsRecRet ∧
    (blkXmssSPostHash.res.toState s).getReg a0 = s.getMem 0x2180#64 ∧
    (blkXmssSPostHash.res.toState s).getReg a1 = s.getMem 0x2188#64 ∧
    (blkXmssSPostHash.res.toState s).getReg ra = s.getMem (s.getReg sp) ∧
    (blkXmssSPostHash.res.toState s).getReg s0 = s.getMem (s.getReg sp + 8#64) ∧
    (blkXmssSPostHash.res.toState s).getReg s1 = s.getMem (s.getReg sp + 16#64) ∧
    (blkXmssSPostHash.res.toState s).getReg sp = s.getReg sp + 48#64 ∧
    (blkXmssSPostHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkXmssSPostHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkXmssSPostHash.res.toState s).getReg s2 = s.getReg s2 ∧
    (blkXmssSPostHash.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkXmssSPostHash.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkXmssSPostHash.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkXmssSPostHash.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkXmssSPostHash.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkXmssSPostHash.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkXmssSPostHash.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkXmssSPostHash.res.toState s).getReg s10 = s.getReg s10 ∧
    (∀ a : Word, (blkXmssSPostHash.res.toState s).getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩


private theorem blkXmssSEnter_obl (s : MachineState)
    (h32 : accessValid (s.getReg sp + 0xffffffffffffffe0#64) 8 = true)
    (h40 : accessValid (s.getReg sp + 0xffffffffffffffd8#64) 8 = true)
    (h48 : accessValid (s.getReg sp + 0xffffffffffffffd0#64) 8 = true) :
    ∀ o ∈ blkXmssSEnter.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h32
  · exact h40
  · exact h48

private theorem blkXmssSMid_obl (s : MachineState)
    (h32 : accessValid (s.getReg sp + 32#64) 8 = true)
    (h24 : accessValid (s.getReg sp + 24#64) 8 = true) :
    ∀ o ∈ blkXmssSMid.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSMid.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact h32
  · exact h24

private theorem blkXmssSPickR_obl (s : MachineState)
    (h8 : accessValid (s.getReg t4 + 0x148#64) 8 = true)
    (h0 : accessValid (s.getReg t4 + 0x140#64) 8 = true) :
    ∀ o ∈ blkXmssSPickR.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSPickR.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact h8
  · exact h0

private theorem blkXmssSPickL_obl (s : MachineState)
    (h8 : accessValid (s.getReg t4 + 0x148#64) 8 = true)
    (h0 : accessValid (s.getReg t4 + 0x140#64) 8 = true)
    (hs32 : accessValid (s.getReg sp + 32#64) 8 = true)
    (hs24 : accessValid (s.getReg sp + 24#64) 8 = true) :
    ∀ o ∈ blkXmssSPickL.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSPickL.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact h8
  · exact h0
  · exact hs32
  · exact hs24

private theorem blkXmssSPreHash_obl (s : MachineState)
    (h1 : s.getReg sp + 32#64 ≠ 0x2000#64)
    (h2 : s.getReg sp + 32#64 ≠ 0x2008#64)
    (h3 : accessValid (s.getReg sp + 32#64) 8 = true)
    (h4 : s.getReg sp + 24#64 ≠ 0x2000#64)
    (h5 : s.getReg sp + 24#64 ≠ 0x2008#64)
    (h6 : accessValid (s.getReg sp + 24#64) 8 = true) :
    ∀ o ∈ blkXmssSPreHash.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

private theorem blkXmssSPostHash_obl (s : MachineState)
    (h16 : accessValid (s.getReg sp + 16#64) 8 = true)
    (h8 : accessValid (s.getReg sp + 8#64) 8 = true)
    (h0 : accessValid (s.getReg sp + 0#64) 8 = true) :
    ∀ o ∈ blkXmssSPostHash.res.st.obl, o.holds s := by
  intro o ho; simp only [blkXmssSPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h16
  · exact h8
  · exact h0


/-- Auth-path harvest branch (`idx 457..474`): top-level helper so `exec_xmssTreeSign` stays flat & fast. -/
private theorem steps_xmssHarvBranch (h startIdx targetLeaf : Nat)
    (leftRoot rightRoot : Bytes 16) (st5 : MachineState)
    (hh8 : h ≤ 8) (hstart : startIdx < 2 ^ 16) (htgt : targetLeaf < 2 ^ 16)
    (hdiv : startIdx % 2 ^ (h + 1) = 0)
    (h5_pc' : st5.pc = pcAt 401)
    (h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (h + 1))
    (h5_s1 : st5.getReg s1 = BitVec.ofNat 64 startIdx)
    (h5_a0 : st5.getReg a0 = lo64 rightRoot)
    (h5_a1 : st5.getReg a1 = hi64 rightRoot)
    (h5_tgt_m : st5.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf)
    (h5_left_lo : st5.getMem (st5.getReg sp + 24#64) = lo64 leftRoot)
    (h5_left_hi : st5.getMem (st5.getReg sp + 32#64) = hi64 leftRoot)
    (h5_av24 : accessValid (st5.getReg sp + 24#64) 8 = true)
    (h5_av32 : accessValid (st5.getReg sp + 32#64) 8 = true) :
    ∃ (dH cH : Nat) (st7 : MachineState),
      dH ≤ blkXmssSChk.res.steps + 1 + blkXmssSDir.res.steps + 1 + blkXmssSPickL.res.steps ∧
      cH ≤ blkXmssSChk.res.cycles + 1 + blkXmssSDir.res.cycles + 1 + blkXmssSPickL.res.cycles ∧
      Steps signImage st5 dH cH st7 ∧
      st7.pc = pcAt IDX_xmssRecHash ∧
      st7.getReg a0 = lo64 rightRoot ∧
      st7.getReg a1 = hi64 rightRoot ∧
      CalleeSavedEq st5 st7 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) →
        a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) →
        st7.getMem a = st5.getMem a) ∧
      (¬ (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ (h + 1)) →
        ∀ a : Word, st7.getMem a = st5.getMem a) ∧
      (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ (h + 1) →
        st7.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h)) =
          lo64 (if targetLeaf < startIdx + 2 ^ h then rightRoot else leftRoot) ∧
        st7.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8)) =
          hi64 (if targetLeaf < startIdx + 2 ^ h then rightRoot else leftRoot)) := by
  have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  have hblkChk := (pathRun_sound cfgNA signImage (pcAt 404) st5 10 (pcAt 401) stGpS11
    blkXmssSChk.res blkXmssSChk (fun _ h => nomatch h)).1
  rw [stGpS11_toState_eq st5 (pcAt 401) h5_pc' h5_gp h5_s11] at hblkChk
  set st6 := blkXmssSChk.res.toState st5
  have hr6 := blkXmssSChk_regs st5 h startIdx targetLeaf hh8 hstart htgt h5_s0 h5_s1 h5_tgt_m h5_gp h5_s11
  have hdiv_iff : targetLeaf / 2 ^ (h + 1) = startIdx / 2 ^ (h + 1) ↔
      (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ (h + 1)) := by
    have hpos : 0 < 2 ^ (h + 1) := Nat.two_pow_pos _
    have hmul : startIdx = (startIdx / 2 ^ (h + 1)) * 2 ^ (h + 1) := by
      have hda := Nat.div_add_mod startIdx (2 ^ (h + 1))
      rw [hdiv, Nat.add_zero, Nat.mul_comm] at hda; exact hda.symm
    constructor
    · intro heq
      have hda := Nat.div_add_mod targetLeaf (2 ^ (h + 1))
      have hml := Nat.mod_lt targetLeaf hpos
      rw [heq, Nat.mul_comm] at hda; omega
    · intro ⟨hlo, hhi⟩
      have h1 : startIdx / 2 ^ (h + 1) ≤ targetLeaf / 2 ^ (h + 1) := Nat.div_le_div_right hlo
      have h2 : targetLeaf < (startIdx / 2 ^ (h + 1) + 1) * 2 ^ (h + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : targetLeaf / 2 ^ (h + 1) < startIdx / 2 ^ (h + 1) + 1 :=
        (Nat.div_lt_iff_lt_mul hpos).2 h2
      omega
  have hf_bne6 : fetch signImage st6 = some (.base (.BNE t1 t2 0x38#13)) :=
    fetch_sign (i := 404) hr6.1 rfl
  by_cases hin : startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ (h + 1)
  · have ht12 : st6.getReg t1 = st6.getReg t2 := by
      rw [hr6.2.2.1, hr6.2.2.2.1, hdiv_iff.2 hin]
    have h460 : Steps signImage st6 1 1 (st6.setPC (pcAt 405)) :=
      (step_bne_not_taken hf_bne6 ht12).of_state_eq (by rfl)
    set st6a := st6.setPC (pcAt 405)
    have hblkDir := (pathRun_sound cfgNA signImage (pcAt 410) st6a 10 (pcAt 405) stGpS11
      blkXmssSDir.res blkXmssSDir (fun _ h => nomatch h)).1
    rw [stGpS11_toState_eq st6a (pcAt 405) rfl (hr6.2.2.2.2.2.2.1.2.1.trans h5_gp) (hr6.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)] at hblkDir
    set st6b := blkXmssSDir.res.toState st6a
    have hr6b := blkXmssSDir_regs st6a h targetLeaf hh8 htgt
      (hr6.2.2.2.2.2.2.1.2.2.1.trans h5_s0) hr6.2.1
      (hr6.2.2.2.2.2.2.1.2.1.trans h5_gp) (hr6.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)
    have hcs6b := calleeSaved_trans hr6.2.2.2.2.2.2.1 hr6b.2.2.2.2.2.1
    have hf_bne6b : fetch signImage st6b = some (.base (.BNE t1 zero 0x10#13)) :=
      fetch_sign (i := 410) hr6b.1 rfl
    have hdir_iff : (targetLeaf / 2 ^ h) % 2 = 0 ↔ targetLeaf < startIdx + 2 ^ h := by
      have hpos : 0 < 2 ^ h := Nat.two_pow_pos _
      have hq : startIdx = 2 * (startIdx / 2 ^ (h + 1)) * 2 ^ h := by
        have hda := Nat.div_add_mod startIdx (2 ^ (h + 1)); rw [hdiv, Nat.add_zero] at hda
        calc startIdx = 2 ^ (h + 1) * (startIdx / 2 ^ (h + 1)) := hda.symm
          _ = 2 * (startIdx / 2 ^ (h + 1)) * 2 ^ h := by rw [hpow2]; ring
      set q := startIdx / 2 ^ (h + 1)
      have hlt_lo : 2 * q ≤ targetLeaf / 2 ^ h := by
        have : (2 * q) * 2 ^ h ≤ targetLeaf := by omega
        exact (Nat.le_div_iff_mul_le hpos).2 this
      have hlt_hi : targetLeaf / 2 ^ h < 2 * q + 2 := by
        have : targetLeaf < (2 * q + 2) * 2 ^ h := by
          have : (2 * q + 2) * 2 ^ h = startIdx + 2 ^ (h + 1) := by rw [hq, hpow2]; ring
          omega
        exact (Nat.div_lt_iff_lt_mul hpos).2 this
      have hmid : targetLeaf / 2 ^ h = 2 * q ↔ targetLeaf < startIdx + 2 ^ h := by
        constructor
        · intro hdiv0
          have hda := Nat.div_add_mod targetLeaf (2 ^ h)
          have hml := Nat.mod_lt targetLeaf hpos
          rw [hdiv0, Nat.mul_comm] at hda; omega
        · intro hlt
          have : targetLeaf < (2 * q + 1) * 2 ^ h := by
            have : (2 * q + 1) * 2 ^ h = startIdx + 2 ^ h := by rw [hq]; ring
            omega
          have := (Nat.div_lt_iff_lt_mul hpos).2 this
          omega
      omega
    have ht4_valid : ∀ off : Nat, off ∈ [0x140, 0x148] →
        accessValid (st6b.getReg t4 + BitVec.ofNat 64 off) 8 = true := by
      intro off hoff; rw [hr6b.2.1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl <;>
      · apply accessValid_8_of_bounds <;>
        · rw [BitVec.toNat_add]; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat, MEMORY_BYTES]; omega
    by_cases hinL : targetLeaf < startIdx + 2 ^ h
    · have ht1_0 : st6b.getReg t1 = st6b.getReg zero := by
        rw [hr6b.2.2.1, hdir_iff.2 hinL, getReg_zero]
      have h466 : Steps signImage st6b 1 1 (st6b.setPC (pcAt 411)) :=
        (step_bne_not_taken hf_bne6b ht1_0).of_state_eq (by rfl)
      set st6c := st6b.setPC (pcAt 411)
      have hoblR : ∀ o ∈ blkXmssSPickR.res.st.obl, o.holds st6c :=
        blkXmssSPickR_obl st6c (ht4_valid 0x148 (by simp)) (ht4_valid 0x140 (by simp))
      have hblkR := (pathRun_sound cfgNA signImage (pcAt IDX_xmssRecHash) st6c 10 (pcAt 411) stGpS11
        blkXmssSPickR.res blkXmssSPickR hoblR).1
      rw [stGpS11_toState_eq st6c (pcAt 411) rfl (hcs6b.2.1.trans h5_gp) (hcs6b.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)] at hblkR
      have hspR := blkXmssSPickR_spec st6c h hh8 hr6b.2.1 (hcs6b.2.1.trans h5_gp) (hcs6b.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)
      refine ⟨blkXmssSChk.res.steps + 1 + blkXmssSDir.res.steps + 1 + blkXmssSPickR.res.steps,
        blkXmssSChk.res.cycles + 1 + blkXmssSDir.res.cycles + 1 + blkXmssSPickR.res.cycles,
        blkXmssSPickR.res.toState st6c,
        by have := blkXmssSPickR_sc.1; have := blkXmssSPickL_sc.1; omega,
        by have := blkXmssSPickR_sc.2; have := blkXmssSPickL_sc.2; omega,
        Steps.of_eq (Steps.trans hblkChk (Steps.trans h460 (Steps.trans hblkDir (Steps.trans h466 hblkR)))) (by omega) (by omega),
        hspR.1, hspR.2.1.trans (hr6b.2.2.2.1.trans (hr6.2.2.2.2.1.trans h5_a0)),
        hspR.2.2.1.trans (hr6b.2.2.2.2.1.trans (hr6.2.2.2.2.2.1.trans h5_a1)),
        calleeSaved_trans hcs6b hspR.2.2.2.1,
        fun a h0 h1 => (hspR.2.2.2.2.2.2 a h0 h1).trans ((hr6b.2.2.2.2.2.2 a).trans (hr6.2.2.2.2.2.2.2 a)),
        fun hnot => absurd hin hnot,
        fun _ => by
          simp only [hinL, ↓reduceIte]
          exact ⟨hspR.2.2.2.2.1.trans (hr6b.2.2.2.1.trans (hr6.2.2.2.2.1.trans h5_a0)),
            hspR.2.2.2.2.2.1.trans (hr6b.2.2.2.2.1.trans (hr6.2.2.2.2.2.1.trans h5_a1))⟩⟩
    · have ht1_ne : st6b.getReg t1 ≠ st6b.getReg zero := by
        rw [hr6b.2.2.1, getReg_zero]
        have hmod1 : (targetLeaf / 2 ^ h) % 2 = 1 := by
          have : (targetLeaf / 2 ^ h) % 2 ≠ 0 := fun h0 => hinL (hdir_iff.1 h0)
          omega
        rw [hmod1]; decide
      have h466 : Steps signImage st6b 1 1 (st6b.setPC (pcAt IDX_xmssPickLeft)) :=
        (step_bne_taken hf_bne6b ht1_ne).of_state_eq (by rfl)
      set st6c := st6b.setPC (pcAt IDX_xmssPickLeft)
      have hoblL : ∀ o ∈ blkXmssSPickL.res.st.obl, o.holds st6c :=
        blkXmssSPickL_obl st6c (ht4_valid 0x148 (by simp)) (ht4_valid 0x140 (by simp))
          (by change accessValid (st6b.getReg sp + 32#64) 8 = true; rw [hcs6b.1]; exact h5_av32)
          (by change accessValid (st6b.getReg sp + 24#64) 8 = true; rw [hcs6b.1]; exact h5_av24)
      have hblkL := (pathRun_sound cfgNA signImage (pcAt IDX_xmssRecHash) st6c 10 (pcAt IDX_xmssPickLeft) stGpS11
        blkXmssSPickL.res blkXmssSPickL hoblL).1
      rw [stGpS11_toState_eq st6c (pcAt IDX_xmssPickLeft) rfl (hcs6b.2.1.trans h5_gp) (hcs6b.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)] at hblkL
      have hspL := blkXmssSPickL_spec st6c h hh8 hr6b.2.1 (hcs6b.2.1.trans h5_gp) (hcs6b.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h5_s11)
      refine ⟨blkXmssSChk.res.steps + 1 + blkXmssSDir.res.steps + 1 + blkXmssSPickL.res.steps,
        blkXmssSChk.res.cycles + 1 + blkXmssSDir.res.cycles + 1 + blkXmssSPickL.res.cycles,
        blkXmssSPickL.res.toState st6c, le_refl _, le_refl _,
        Steps.of_eq (Steps.trans hblkChk (Steps.trans h460 (Steps.trans hblkDir (Steps.trans h466 hblkL)))) (by omega) (by omega),
        hspL.1, hspL.2.1.trans (hr6b.2.2.2.1.trans (hr6.2.2.2.2.1.trans h5_a0)),
        hspL.2.2.1.trans (hr6b.2.2.2.2.1.trans (hr6.2.2.2.2.2.1.trans h5_a1)),
        calleeSaved_trans hcs6b hspL.2.2.2.1,
        fun a h0 h1 => (hspL.2.2.2.2.2.2 a h0 h1).trans ((hr6b.2.2.2.2.2.2 a).trans (hr6.2.2.2.2.2.2.2 a)),
        fun hnot => absurd hin hnot,
        fun _ => by
          simp only [hinL, ↓reduceIte]
          exact ⟨hspL.2.2.2.2.1.trans ((hr6b.2.2.2.2.2.2 _).trans ((hr6.2.2.2.2.2.2.2 _).trans (by rw [show st6c.getReg sp = st5.getReg sp from hcs6b.1]; exact h5_left_lo))),
            hspL.2.2.2.2.2.1.trans ((hr6b.2.2.2.2.2.2 _).trans ((hr6.2.2.2.2.2.2.2 _).trans (by rw [show st6c.getReg sp = st5.getReg sp from hcs6b.1]; exact h5_left_hi)))⟩⟩
  · have ht12_ne : st6.getReg t1 ≠ st6.getReg t2 := by
      rw [hr6.2.2.1, hr6.2.2.2.1]; intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      have hlt1 : targetLeaf / 2 ^ (h + 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hlt2 : startIdx / 2 ^ (h + 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
      exact hin (hdiv_iff.1 this)
    have h460 : Steps signImage st6 1 1 (st6.setPC (pcAt IDX_xmssRecHash)) :=
      (step_bne_taken hf_bne6 ht12_ne).of_state_eq (by rfl)
    refine ⟨blkXmssSChk.res.steps + 1, blkXmssSChk.res.cycles + 1,
      st6.setPC (pcAt IDX_xmssRecHash), by omega, by omega, Steps.trans hblkChk h460,
      rfl, hr6.2.2.2.2.1.trans h5_a0, hr6.2.2.2.2.2.1.trans h5_a1,
      hr6.2.2.2.2.2.2.1, fun a _ _ => hr6.2.2.2.2.2.2.2 a,
      fun _ a => hr6.2.2.2.2.2.2.2 a, fun h => absurd h hin⟩

/-! #### `exec_xmssTreeSign` (`idx 440..499`) -/

theorem exec_xmssTreeSign {α : Type} (layer : Fin 5) (treeIdx targetLeaf : Nat)
    (sk : SecretKey) (digs : Fin 20 → BitVec 6) (htgt : targetLeaf < 2 ^ 9) (h : Nat) :
    ∀ (startIdx : Nat) (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : (Bytes 16 × (Fin h → Bytes 16) × Option (Fin 20 → Bytes 16)) → OracleComp HashSpec α),
      h ≤ 9 →
      startIdx + 2 ^ h ≤ 2 ^ 9 →
      startIdx % 2 ^ h = 0 →
      S_XMSS_S_MAX h ≤ fuel →
      s.pc = pcAt IDX_procXmssTreeSign →
      0xF00000 + 48 * h + 32 ≤ (s.getReg sp).toNat →
      (s.getReg sp).toNat ≤ MEMORY_BYTES →
      (s.getReg sp).toNat % 8 = 0 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s10 = w0Base layer treeIdx →
      s.getReg a0 = BitVec.ofNat 64 h →
      s.getReg a1 = BitVec.ofNat 64 startIdx →
      (s.getReg ra).toNat % 2 = 0 →
      SkLoaded sk s →
      s.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf →
      WotsDigitsMem digs s →
      (∀ root auth sigOpt s' steps cyc,
        steps ≤ S_XMSS_S_MAX h →
        cyc ≤ C_XMSS_S_MAX h →
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 root →
        s'.getReg a1 = hi64 root →
        CalleeSavedEq s s' →
        (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ h →
          XmssAuthMem auth s' ∧ ∃ wsig, sigOpt = some wsig ∧ WotsSigMem wsig 20 s') →
        (∀ a : Word, OutsideXmssSign (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
        (¬ (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ h) →
          ∀ a : Word, OutsideXmssNoHarv (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge cyc (xmssTreeCompressions h))) <$>
          Riscv.execute signImage (fuel - steps) s' = cont (root, auth, sigOpt)) →
      k <$> Riscv.execute signImage fuel s =
        xmssTree layer treeIdx sk targetLeaf (some digs) h startIdx >>= cont := by
  induction h with
  | zero =>
    intro startIdx s fuel k cont _ hbound _ hfuel hpc hsp_lo hsp_hi hsp_al hgp hs11 hs10 ha0 ha1 hra hsk htgt_m hdigs hcont
    have hf_bne : fetch signImage s = some (.base (.BNE a0 zero 0x8#13)) :=
      fetch_sign (i := IDX_procXmssTreeSign) hpc rfl
    have h440 : Steps signImage s 1 1 (s.setPC (pcAt 396)) :=
      (step_bne_not_taken hf_bne (by rw [ha0, getReg_zero])).of_state_eq (by congr 1; rw [hpc]; decide)
    have hf_j : fetch signImage (s.setPC (pcAt 396)) = some (.base (.JAL zero 0x98#21)) :=
      fetch_sign (i := 396) rfl rfl
    have h441 : Steps signImage (s.setPC (pcAt 396)) 1 1 (s.setPC (pcAt IDX_procWotsLeafSign)) :=
      (step_jal hf_j).of_state_eq (by
        simp only [setReg_zero, setPC_setPC]; congr 1)
    have hpre := Steps.trans h440 h441
    have hfuel1 : fuel = (fuel - 2) + 2 := by unfold S_XMSS_S_MAX at hfuel; omega
    rw [hfuel1, map_execute_steps hpre]
    conv_rhs => simp only [xmssTree, bind_assoc, pure_bind]
    exact exec_wotsLeafSign layer treeIdx startIdx targetLeaf sk digs (by omega) (by omega)
      (s.setPC (pcAt IDX_procWotsLeafSign)) (fuel - 2) _ (fun p => cont (p.1, Fin.elim0, p.2))
      (by unfold S_XMSS_S_MAX at hfuel; omega) rfl (by simpa using hsp_lo) (by simpa using hsp_hi)
      (by simpa using hsp_al) hgp hs11 hs10 ha1 hra hsk htgt_m hdigs
      (fun pk sigOpt s' stepsL cycL hstL hcyL hpc' ha0' ha1' hcs' hwsig' hfr' hno' => by
        have hsub : fuel - 2 - stepsL = fuel - (2 + stepsL) := by omega
        have hch : (fun r : Execution => k ((r.charge cycL WOTS_LEAF_COMPRESSIONS).charge 2 0)) =
            (fun r : Execution => k (r.charge (2 + cycL) (xmssTreeCompressions 0))) := by
          funext r; simp only [charge_charge, xmssTreeCompressions_zero, Nat.add_comm, Nat.add_zero]
        rw [hsub, hch]
        exact hcont pk Fin.elim0 sigOpt s' (2 + stepsL) (2 + cycL)
          (by unfold S_XMSS_S_MAX; omega) (by unfold C_XMSS_S_MAX; omega)
          hpc' ha0' ha1' hcs'
          (fun hin => ⟨fun j => j.elim0, hwsig' (by omega)⟩)
          hfr' (fun hnot => hno' (by omega)))
  | succ h ih =>
    intro startIdx s fuel k cont hh hbound hdiv hfuel hpc hsp_lo hsp_hi hsp_al hgp hs11 hs10 ha0 ha1 hra hsk htgt_m hdigs hcont
    have hh8 : h ≤ 8 := by omega
    have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
    have hdiv_h : startIdx % 2 ^ h = 0 := by
      have : 2 ^ h ∣ 2 ^ (h + 1) := ⟨2, by ring⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hdiv))
    have hdiv_r : (startIdx + 2 ^ h) % 2 ^ h = 0 := by
      rw [Nat.add_mod, hdiv_h, Nat.mod_self]; simp
    -- Step 440: bne a0 zero +8 -> 442 (TAKEN)
    have hf_bne : fetch signImage s = some (.base (.BNE a0 zero 0x8#13)) :=
      fetch_sign (i := IDX_procXmssTreeSign) hpc rfl
    have ha0_ne : s.getReg a0 ≠ s.getReg zero := by
      rw [ha0, getReg_zero]; intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
    have h440 : Steps signImage s 1 1 (s.setPC (pcAt IDX_xmssRec)) :=
      (step_bne_taken hf_bne ha0_ne).of_state_eq (by congr 1; rw [hpc]; decide)
    set st1 := s.setPC (pcAt IDX_xmssRec)
    have hsp_off : ∀ m : Nat, 0 < m → m ≤ 48 → m % 8 = 0 →
        (s.getReg sp + BitVec.ofInt 64 (-((m : Nat) : Int))).toNat = (s.getReg sp).toNat - m ∧
        accessValid (s.getReg sp + BitVec.ofInt 64 (-((m : Nat) : Int))) 8 = true := by
      intro m hm hle hal
      have hnat := sp_add_neg_toNat (s.getReg sp) (BitVec.ofInt 64 (-((m : Nat) : Int))) m
        (toNat_ofInt_neg m hm (by omega)) (by omega) hm
      refine ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
    have h48' : (0xffffffffffffffd0#64 : Word) = BitVec.ofInt 64 (-((48 : Nat) : Int)) := by decide
    have h40' : (0xffffffffffffffd8#64 : Word) = BitVec.ofInt 64 (-((40 : Nat) : Int)) := by decide
    have h32' : (0xffffffffffffffe0#64 : Word) = BitVec.ofInt 64 (-((32 : Nat) : Int)) := by decide
    have hoblE : ∀ o ∈ blkXmssSEnter.res.st.obl, o.holds st1 :=
      blkXmssSEnter_obl st1
        (by change accessValid (s.getReg sp + 0xffffffffffffffe0#64) 8 = true; rw [h32']; exact (hsp_off 32 (by omega) (by omega) (by omega)).2)
        (by change accessValid (s.getReg sp + 0xffffffffffffffd8#64) 8 = true; rw [h40']; exact (hsp_off 40 (by omega) (by omega) (by omega)).2)
        (by change accessValid (s.getReg sp + 0xffffffffffffffd0#64) 8 = true; rw [h48']; exact (hsp_off 48 (by omega) (by omega) (by omega)).2)
    have hblkE := (pathRun_sound cfgNA signImage (pcAt IDX_procXmssTreeSign) st1 15 (pcAt IDX_xmssRec) stGpS11
      blkXmssSEnter.res blkXmssSEnter hoblE).1
    rw [stGpS11_toState_eq st1 (pcAt IDX_xmssRec) rfl hgp hs11] at hblkE
    set st2 := blkXmssSEnter.res.toState st1
    have hr2 := blkXmssSEnter_regs st1
    have h2_stack := blkXmssSEnter_stack st1 (by change 0xF00000 + 48 ≤ (s.getReg sp).toNat; omega)
    have h2_sp_nat : (st2.getReg sp).toNat = (s.getReg sp).toNat - 48 := by
      rw [hr2.2.1]; change (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = _
      exact sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
    have h2_a0 : st2.getReg a0 = BitVec.ofNat 64 h := by
      rw [hr2.2.2.2.2.2.2.2.1]; change s.getReg a0 + 0xffffffffffffffff#64 = _
      rw [ha0]; exact add_allOnes_eq h (by omega)
    have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 (h + 1) := hr2.2.2.2.2.2.1.trans ha0
    have h2_s1 : st2.getReg s1 = BitVec.ofNat 64 startIdx := hr2.2.2.2.2.2.2.1.trans ha1
    have h2_s10 : st2.getReg s10 = w0Base layer treeIdx :=
      hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs10
    have h2_mem_low : ∀ a : Word, a.toNat < 0xF00000 → st2.getMem a = s.getMem a := fun a ha =>
      h2_stack.2.2.2 a (Or.inl (by change a.toNat < (s.getReg sp).toNat - 48; omega))
    have hfuel1 : fuel = (fuel - (1 + blkXmssSEnter.res.steps)) + (1 + blkXmssSEnter.res.steps) := by
      unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega
    rw [hfuel1, map_execute_steps (Steps.trans h440 hblkE)]
    conv_rhs => simp only [xmssTree, bind_assoc, pure_bind]
    -- Left recursive call
    exact ih startIdx st2 (fuel - (1 + blkXmssSEnter.res.steps)) _ _ (by omega) (by omega) hdiv_h
      (by unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega)
      hr2.1 (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega) (by rw [h2_sp_nat]; omega)
      hr2.2.2.1 hr2.2.2.2.1 h2_s10 h2_a0 (hr2.2.2.2.2.2.2.2.2.1.trans ha1) (by rw [hr2.2.2.2.2.1]; decide)
      ⟨(h2_mem_low _ (by decide)).trans hsk.1, (h2_mem_low _ (by decide)).trans hsk.2.1,
       (h2_mem_low _ (by decide)).trans hsk.2.2.1, (h2_mem_low _ (by decide)).trans hsk.2.2.2⟩
      ((h2_mem_low 0x3368#64 (by decide)).trans htgt_m)
      (WotsDigitsMem_of_mem_eq hdigs (fun a _ hhi => h2_mem_low a (by omega)))
      (fun leftRoot leftAuth leftSig st3 stepsL cycL hstL hcyL h3_pc h3_a0 h3_a1 h3_cs h3_in h3_fr h3_no => by
        have h3_pc' : st3.pc = pcAt 399 := h3_pc.trans hr2.2.2.2.2.1
        have h3_sp : st3.getReg sp = st2.getReg sp := h3_cs.1
        have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h3_cs.2.1.trans hr2.2.2.1
        have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 (h + 1) := h3_cs.2.2.1.trans h2_s0
        have h3_s1 : st3.getReg s1 = BitVec.ofNat 64 startIdx := h3_cs.2.2.2.1.trans h2_s1
        have h3_s10 : st3.getReg s10 = w0Base layer treeIdx := h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10
        have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h3_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.1
        have h3_sp_off : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
            (st3.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - 48 + off ∧
            accessValid (st3.getReg sp + BitVec.ofNat 64 off) 8 = true := by
          intro off hoff hal
          have hnat : (st3.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - 48 + off := by
            rw [BitVec.toNat_add, h3_sp, h2_sp_nat]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
          exact ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
        have hoblM : ∀ o ∈ blkXmssSMid.res.st.obl, o.holds st3 :=
          blkXmssSMid_obl st3 (h3_sp_off 32 (by omega) (by omega)).2 (h3_sp_off 24 (by omega) (by omega)).2
        have hblkM := (pathRun_sound cfgNA signImage (pcAt IDX_procXmssTreeSign) st3 15 (pcAt 399) stGpS11
          blkXmssSMid.res blkXmssSMid hoblM).1
        rw [stGpS11_toState_eq st3 (pcAt 399) h3_pc' h3_gp h3_s11] at hblkM
        set st4 := blkXmssSMid.res.toState st3
        have hr4 := blkXmssSMid_regs st3 h startIdx hh8 h3_s0 h3_s1 h3_gp h3_s11
        have hm4 := blkXmssSMid_mem st3 (by rw [h3_sp, h2_sp_nat]; omega)
        have h4_cs := calleeSaved_trans h3_cs hr4.2.2.2.2
        have h4_sp : st4.getReg sp = st2.getReg sp := h4_cs.1
        have h4_mem_low : ∀ a : Word, a.toNat < 0xF00000 → st4.getMem a = st3.getMem a := fun a ha =>
          hm4.2.2 a
            (by intro h0; subst h0; have := (h3_sp_off 24 (by omega) (by omega)).1; omega)
            (by intro h0; subst h0; have := (h3_sp_off 32 (by omega) (by omega)).1; omega)
        have hfuel2 : fuel - (1 + blkXmssSEnter.res.steps) - stepsL =
            (fuel - (1 + blkXmssSEnter.res.steps + stepsL + blkXmssSMid.res.steps)) + blkXmssSMid.res.steps := by
          unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega
        rw [hfuel2, map_execute_steps hblkM]
        -- Right recursive call
        exact ih (startIdx + 2 ^ h) st4 (fuel - (1 + blkXmssSEnter.res.steps + stepsL + blkXmssSMid.res.steps))
          _ _ (by omega) (by omega) hdiv_r
          (by unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega)
          hr4.1 (by rw [h4_sp, h2_sp_nat]; omega) (by rw [h4_sp, h2_sp_nat]; omega) (by rw [h4_sp, h2_sp_nat]; omega)
          (h4_cs.2.1.trans hr2.2.2.1) (h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.1)
          (h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10) hr4.2.2.1 hr4.2.2.2.1 (by rw [hr4.2.1]; decide)
          ⟨(h4_mem_low _ (by decide)).trans ((h3_fr _ ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans ((h2_mem_low _ (by decide)).trans hsk.1)),
           (h4_mem_low _ (by decide)).trans ((h3_fr _ ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans ((h2_mem_low _ (by decide)).trans hsk.2.1)),
           (h4_mem_low _ (by decide)).trans ((h3_fr _ ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans ((h2_mem_low _ (by decide)).trans hsk.2.2.1)),
           (h4_mem_low _ (by decide)).trans ((h3_fr _ ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans ((h2_mem_low _ (by decide)).trans hsk.2.2.2))⟩
          ((h4_mem_low 0x3368#64 (by decide)).trans ((h3_fr 0x3368#64 ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans ((h2_mem_low 0x3368#64 (by decide)).trans htgt_m)))
          (WotsDigitsMem_of_mem_eq hdigs (fun a hlo hhi =>
            (h4_mem_low a (by omega)).trans ((h3_fr a ⟨Or.inr (by omega), Or.inl (by omega),
              by intro he; subst he; simp at hhi, Or.inl (by omega)⟩).trans (h2_mem_low a (by omega)))))
          (fun rightRoot rightAuth rightSig st5 stepsR cycR hstR hcyR h5_pc h5_a0 h5_a1 h5_cs' h5_in h5_fr h5_no => by
            have h5_cs := calleeSaved_trans h4_cs h5_cs'
            have h5_pc' : st5.pc = pcAt 401 := h5_pc.trans hr4.2.1
            have h5_sp : st5.getReg sp = st2.getReg sp := h5_cs.1
            have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans hr2.2.2.1
            have h5_s0 : st5.getReg s0 = BitVec.ofNat 64 (h + 1) := h5_cs.2.2.1.trans h2_s0
            have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 startIdx := h5_cs.2.2.2.1.trans h2_s1
            have h5_s10 : st5.getReg s10 = w0Base layer treeIdx := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10
            have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.1
            have h5_tgt_m : st5.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf :=
              (h5_fr 0x3368#64 ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans
                ((h4_mem_low 0x3368#64 (by decide)).trans
                  ((h3_fr 0x3368#64 ⟨by decide, by decide, by decide, Or.inl (by decide)⟩).trans
                    ((h2_mem_low 0x3368#64 (by decide)).trans htgt_m)))
            have h5_left_lo : st5.getMem (st5.getReg sp + 24#64) = lo64 leftRoot := by
              rw [h5_sp, ← h3_sp]
              have hge : (st4.getReg sp).toNat ≤ (st3.getReg sp + 24#64).toNat := by
                rw [h4_sp, h2_sp_nat, (h3_sp_off 24 (by omega) (by omega)).1]; omega
              have hlo_f : 0x3380 ≤ (st3.getReg sp + 24#64).toNat := by
                rw [(h3_sp_off 24 (by omega) (by omega)).1]; omega
              rw [h5_fr _ ⟨Or.inr (by omega), Or.inr (by omega),
                by intro he; rw [he] at hlo_f; simp at hlo_f, Or.inr hge⟩, hm4.1, h3_a0]
            have h5_left_hi : st5.getMem (st5.getReg sp + 32#64) = hi64 leftRoot := by
              rw [h5_sp, ← h3_sp]
              have hge : (st4.getReg sp).toNat ≤ (st3.getReg sp + 32#64).toNat := by
                rw [h4_sp, h2_sp_nat, (h3_sp_off 32 (by omega) (by omega)).1]; omega
              have hlo_f : 0x3380 ≤ (st3.getReg sp + 32#64).toNat := by
                rw [(h3_sp_off 32 (by omega) (by omega)).1]; omega
              rw [h5_fr _ ⟨Or.inr (by omega), Or.inr (by omega),
                by intro he; rw [he] at hlo_f; simp at hlo_f, Or.inr hge⟩, hm4.2.1, h3_a1]
            -- Auth-path harvest block (idx 457..474)
            have hharv_branch := steps_xmssHarvBranch h startIdx targetLeaf leftRoot rightRoot st5
              hh8 (by omega) (by omega) hdiv h5_pc' h5_gp h5_s11 h5_s0 h5_s1 h5_a0 h5_a1
              h5_tgt_m h5_left_lo h5_left_hi
              (by rw [h5_sp, ← h3_sp]; exact (h3_sp_off 24 (by omega) (by omega)).2)
              (by rw [h5_sp, ← h3_sp]; exact (h3_sp_off 32 (by omega) (by omega)).2)
            rcases hharv_branch with ⟨dH, cH, st7, hdH, hcH, hst7, h7_pc, h7_a0, h7_a1, h7_cs', h7_fr, h7_no, h7_auth⟩
            have h7_cs := calleeSaved_trans h5_cs h7_cs'
            have h7_sp : st7.getReg sp = st2.getReg sp := h7_cs.1
            have h7_gp : st7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h7_cs.2.1.trans hr2.2.2.1
            have h7_s0 : st7.getReg s0 = BitVec.ofNat 64 (h + 1) := h7_cs.2.2.1.trans h2_s0
            have h7_s1 : st7.getReg s1 = BitVec.ofNat 64 startIdx := h7_cs.2.2.2.1.trans h2_s1
            have h7_s10 : st7.getReg s10 = w0Base layer treeIdx := h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10
            have h7_s11 : st7.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.1
            have h7_sp_ne_auth : ∀ off : Nat, off ≤ 40 → off % 8 = 0 →
                st7.getReg sp + BitVec.ofNat 64 off ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) ∧
                st7.getReg sp + BitVec.ofNat 64 off ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
              intro off hoff hal
              have hnat : (st7.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - 48 + off := by
                rw [h7_sp, ← h3_sp]; exact (h3_sp_off off hoff hal).1
              constructor <;> (intro heq; have := congrArg BitVec.toNat heq; rw [hnat] at this; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)
            have hoblH : ∀ o ∈ blkXmssSPreHash.res.st.obl, o.holds st7 :=
              blkXmssSPreHash_obl st7
                (by intro heq; have hnat := congrArg BitVec.toNat heq; rw [h7_sp, ← h3_sp, (h3_sp_off 32 (by omega) (by omega)).1] at hnat; simp only [BitVec.toNat_ofNat] at hnat; omega)
                (by intro heq; have hnat := congrArg BitVec.toNat heq; rw [h7_sp, ← h3_sp, (h3_sp_off 32 (by omega) (by omega)).1] at hnat; simp only [BitVec.toNat_ofNat] at hnat; omega)
                (by rw [h7_sp, ← h3_sp]; exact (h3_sp_off 32 (by omega) (by omega)).2)
                (by intro heq; have hnat := congrArg BitVec.toNat heq; rw [h7_sp, ← h3_sp, (h3_sp_off 24 (by omega) (by omega)).1] at hnat; simp only [BitVec.toNat_ofNat] at hnat; omega)
                (by intro heq; have hnat := congrArg BitVec.toNat heq; rw [h7_sp, ← h3_sp, (h3_sp_off 24 (by omega) (by omega)).1] at hnat; simp only [BitVec.toNat_ofNat] at hnat; omega)
                (by rw [h7_sp, ← h3_sp]; exact (h3_sp_off 24 (by omega) (by omega)).2)
            have hblkPre := (pathRun_sound cfgNA signImage (pcAt IDX_hashEcall) st7 25 (pcAt IDX_xmssRecHash) stGpS11
              blkXmssSPreHash.res blkXmssSPreHash hoblH).1
            rw [stGpS11_toState_eq st7 (pcAt IDX_xmssRecHash) h7_pc h7_gp h7_s11] at hblkPre
            set st8 := blkXmssSPreHash.res.toState st7
            have hr8 := blkXmssSPreHash_regs st7 h7_gp h7_s11
            have hm8 := blkXmssSPreHash_mem st7
            have h8_cs := calleeSaved_trans h7_cs hr8.2.2.2.2.2
            have h8_a0 : st8.getReg .x10 = 0x2000#64 := hr8.2.2.1
            have h8_a1 : st8.getReg .x11 = 64#64 := hr8.2.2.2.1
            have h8_a2 : st8.getReg .x12 = 0x2180#64 := hr8.2.2.2.2.1
            have hf_ec : fetch signImage st8 = some (.base .ECALL) := fetch_sign (i := IDX_hashEcall) hr8.1 rfl
            have hv : hashArgumentsValid st8 = true := by
              simp only [hashArgumentsValid, h8_a0, h8_a1, h8_a2]; decide
            have hq_eq : hashInput st8 = qXmssNode (layerByte layer) (addr48 treeIdx)
                (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) leftRoot rightRoot := by
              rw [hashInput_eq_words st8 0 h8_a1 (by decide) (by rw [h8_a0]; decide), h8_a0]
              have hw : st8.readWords 0x2000#64 8 =
                  [ hdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx),
                    hdrW1 (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) 0 0,
                    lo64 leftRoot, hi64 leftRoot, lo64 rightRoot, hi64 rightRoot, 0#64, 0#64 ] := by
                refine readWords_eq_of_getElem st8
                  [ hdrW0 TAG_XMSS_NODE (layerByte layer) (addr48 treeIdx),
                    hdrW1 (addr16 (h + 1)) (addr16 (startIdx / 2 ^ (h + 1))) 0 0,
                    lo64 leftRoot, hi64 leftRoot, lo64 rightRoot, hi64 rightRoot, 0#64, 0#64 ] 0x2000#64 ?_
                intro i hi
                match i with
                | 0 => exact hm8.1.trans (by rw [h7_s10]; exact w0Base_or_tag layer treeIdx TAG_XMSS_NODE)
                | 1 =>
                  exact hm8.2.1.trans (by
                    rw [h7_s1, h7_s0]
                    have hsrl : (BitVec.ofNat 64 startIdx >>> ((BitVec.ofNat 64 (h + 1)).toNat % 64)) =
                        BitVec.ofNat 64 (startIdx / 2 ^ (h + 1)) := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
                        Nat.mod_eq_of_lt (show h + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show h + 1 < 64 by omega),
                        Nat.mod_eq_of_lt (show startIdx < 2 ^ 64 by omega)]
                      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
                    rw [hsrl]
                    exact w1_2_eq (h + 1) (startIdx / 2 ^ (h + 1)) (by omega)
                      (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))
                | 2 =>
                  have hne := h7_sp_ne_auth 24 (by omega) (by omega)
                  exact hm8.2.2.1.trans ((h7_fr _ hne.1 hne.2).trans (by rw [h7_sp, ← h5_sp]; exact h5_left_lo))
                | 3 =>
                  have hne := h7_sp_ne_auth 32 (by omega) (by omega)
                  exact hm8.2.2.2.1.trans ((h7_fr _ hne.1 hne.2).trans (by rw [h7_sp, ← h5_sp]; exact h5_left_hi))
                | 4 => exact hm8.2.2.2.2.1.trans h7_a0
                | 5 => exact hm8.2.2.2.2.2.1.trans h7_a1
                | 6 => exact hm8.2.2.2.2.2.2.1
                | 7 => exact hm8.2.2.2.2.2.2.2.1
              rw [hw]; exact queryOfWords_qXmssNode ..
            set d_mid := 1 + blkXmssSEnter.res.steps + stepsL + blkXmssSMid.res.steps + stepsR
            have hfuel3 : fuel - (1 + blkXmssSEnter.res.steps + stepsL + blkXmssSMid.res.steps) - stepsR =
                (fuel - d_mid - (dH + blkXmssSPreHash.res.steps) - 1) + 1 + (dH + blkXmssSPreHash.res.steps) := by
              dsimp only [d_mid]; unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega
            rw [hfuel3, map_execute_steps (Steps.trans hst7 hblkPre), map_execute_hash _ hf_ec hr8.2.1 hv,
              hq_eq, blocks_qXmssNode, Nat.mul_one]
            conv_rhs => simp only [hashXmssNode, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
            refine bind_congr fun nodeAns => ?_
            set st9 := writeHash st8 nodeAns
            have hwh := getMem_writeHash_2180 st8 nodeAns h8_a2
            have h9_sp : st9.getReg sp = st2.getReg sp := by rw [show st9 = writeHash st8 nodeAns from rfl, getReg_writeHash]; exact h8_cs.1
            have h9_gp : st9.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [show st9 = writeHash st8 nodeAns from rfl, getReg_writeHash]; exact h8_cs.2.1.trans hr2.2.2.1
            have h9_s11 : st9.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := by rw [show st9 = writeHash st8 nodeAns from rfl, getReg_writeHash]; exact h8_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2.2.2.2.1
            have h9_pc : st9.pc = pcAt IDX_hashRet := by rw [show st9 = writeHash st8 nodeAns from rfl, pc_writeHash, hr8.1]; apply BitVec.eq_of_toNat_eq; decide
            have hoblP : ∀ o ∈ blkXmssSPostHash.res.st.obl, o.holds st9 :=
              blkXmssSPostHash_obl st9
                (by rw [h9_sp, ← h3_sp]; exact (h3_sp_off 16 (by omega) (by omega)).2)
                (by rw [h9_sp, ← h3_sp]; exact (h3_sp_off 8 (by omega) (by omega)).2)
                (by rw [h9_sp, ← h3_sp]; exact (h3_sp_off 0 (by omega) (by omega)).2)
            have hblkPost := (pathRun_sound cfgNA signImage (pcAt IDX_forsRecRet) st9 15 (pcAt IDX_hashRet) (stRet (pcAt 433))
              blkXmssSPostHash.res blkXmssSPostHash hoblP).1
            rw [stRet_toState_eq st9 (pcAt IDX_hashRet) (pcAt 433) h9_pc h9_gp h9_s11 (getReg_a5_writeHash _ _ _ rfl)] at hblkPost
            set st10 := blkXmssSPostHash.res.toState st9
            have hr10 := blkXmssSPostHash_regs st9
            have h9_post_fr : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x21A0 ≤ a.toNat) → st9.getMem a = st7.getMem a := fun a ha => by
              rw [getMem_writeHash_2180_frame st8 nodeAns a h8_a2 (by omega), hm8.2.2.2.2.2.2.2.2 a (by omega)]
            have h9_stack_save : ∀ off : Nat, off ∈ [0, 8, 16] →
                st9.getMem (st9.getReg sp + BitVec.ofNat 64 off) = st2.getMem (st2.getReg sp + BitVec.ofNat 64 off) := by
              intro off hoff
              have hoff_le : off ≤ 16 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl | rfl <;> omega
              have hoff_al : off % 8 = 0 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl | rfl <;> omega
              have hnat : (st9.getReg sp + BitVec.ofNat 64 off).toNat = (s.getReg sp).toNat - 48 + off := by
                rw [h9_sp, ← h3_sp]; exact (h3_sp_off off (by omega) hoff_al).1
              have hne_auth := h7_sp_ne_auth off (by omega) hoff_al
              rw [h9_post_fr _ (Or.inr (by omega)), h7_fr _ (by rw [h9_sp, ← h7_sp]; exact hne_auth.1) (by rw [h9_sp, ← h7_sp]; exact hne_auth.2),
                h5_fr _ ⟨Or.inr (by omega), Or.inr (by omega), by intro he; rw [he] at hnat; simp at hnat; omega, Or.inr (by rw [h4_sp, h2_sp_nat]; omega)⟩,
                hm4.2.2 _ (by intro he; have := congrArg BitVec.toNat he; rw [hnat, (h3_sp_off 24 (by omega) (by omega)).1] at this; omega)
                  (by intro he; have := congrArg BitVec.toNat he; rw [hnat, (h3_sp_off 32 (by omega) (by omega)).1] at this; omega),
                h3_fr _ ⟨Or.inr (by omega), Or.inr (by omega), by intro he; rw [he] at hnat; simp at hnat; omega, Or.inr (by rw [h2_sp_nat]; omega)⟩,
                h9_sp]
            have h10_ra : st10.getReg ra = s.getReg ra := by
              rw [hr10.2.2.2.1, ← BitVec.add_zero (st9.getReg sp), show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
                h9_stack_save 0 (by simp), BitVec.add_zero, hr2.2.1]; exact h2_stack.1
            have h10_s0 : st10.getReg s0 = s.getReg s0 := by
              rw [hr10.2.2.2.2.1, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, h9_stack_save 8 (by simp), hr2.2.1,
                BitVec.add_assoc, show (BitVec.ofInt 64 (-48) + 8#64 : Word) = BitVec.ofInt 64 (-40) by decide]
              exact h2_stack.2.1
            have h10_s1 : st10.getReg s1 = s.getReg s1 := by
              rw [hr10.2.2.2.2.2.1, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, h9_stack_save 16 (by simp), hr2.2.1,
                BitVec.add_assoc, show (BitVec.ofInt 64 (-48) + 16#64 : Word) = BitVec.ofInt 64 (-32) by decide]
              exact h2_stack.2.2.1
            have h10_sp : st10.getReg sp = s.getReg sp := by
              rw [hr10.2.2.2.2.2.2.1, h9_sp, hr2.2.1, BitVec.add_assoc, show (BitVec.ofInt 64 (-48) + 48#64 : Word) = 0#64 by decide, BitVec.add_zero]; rfl
            have hf_ret : fetch signImage st10 = some (.base (.JALR zero ra 0#12)) :=
              fetch_sign (i := IDX_forsRecRet) hr10.1 rfl
            have hstep_ret : Steps signImage st10 1 1 (st10.setPC (s.getReg ra)) :=
              (step_jalr hf_ret).of_state_eq (by simp only [setReg_zero, h10_ra, mask_even_ra _ hra])
            set st11 := st10.setPC (s.getReg ra)
            set d_tot := d_mid + dH + blkXmssSPreHash.res.steps + 1 + blkXmssSPostHash.res.steps + 1
            set c_tot := (1 + blkXmssSEnter.res.cycles) + cycL + blkXmssSMid.res.cycles + cycR +
              cH + blkXmssSPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkXmssSPostHash.res.cycles + 1
            have hfuel4 : fuel - d_mid - (dH + blkXmssSPreHash.res.steps) - 1 =
                (fuel - d_tot) + (blkXmssSPostHash.res.steps + 1) := by
              dsimp only [d_tot, d_mid]; unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD at hfuel; omega
            rw [hfuel4, map_execute_steps (Steps.trans hblkPost hstep_ret)]
            have hch : (fun r : Execution =>
                k (((((((r.charge (blkXmssSPostHash.res.cycles + 1) 0).charge
                  ORACLE_QUERY_RISCV_CYCLES 1).charge (cH + blkXmssSPreHash.res.cycles) 0).charge
                  cycR (xmssTreeCompressions h)).charge blkXmssSMid.res.cycles 0).charge
                  cycL (xmssTreeCompressions h)).charge (1 + blkXmssSEnter.res.cycles) 0)) =
                (fun r : Execution => k (r.charge c_tot (xmssTreeCompressions (h + 1)))) := by
              funext r; simp only [charge_charge, xmssTreeCompressions_succ]
              exact congrArg k (congr (congrArg r.charge (by dsimp only [c_tot]; ring)) (by ring))
            rw [hch]
            have h11_cs : CalleeSavedEq s st11 := by
              have h9_cs : ∀ r, r ∈ [s2, s3, s4, s5, s6, s7, s8, s9, s10] → st9.getReg r = st2.getReg r := by
                intro r hr; rw [show st9 = writeHash st8 nodeAns from rfl, getReg_writeHash]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact h8_cs.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.2.2.2.2.1
                · exact h8_cs.2.2.2.2.2.2.2.2.2.2.2.2.1
              exact ⟨h10_sp, hr10.2.2.2.2.2.2.2.1.trans hgp.symm, h10_s0, h10_s1,
                hr10.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s2 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s3 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s4 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s5 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s6 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s7 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s8 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s9 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
                hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((h9_cs s10 (by simp)).trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
                hr10.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
            have h11_mem : ∀ a : Word, st11.getMem a = st9.getMem a := fun a => hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a
            let inLeft := targetLeaf < startIdx + 2 ^ h
            let auth : Fin (h + 1) → Bytes 16 := fun j =>
              if hj : j.val < h then
                (if inLeft then leftAuth else rightAuth) ⟨j.val, hj⟩
              else
                if inLeft then rightRoot else leftRoot
            let sigOpt := if inLeft then leftSig else rightSig
            exact hcont (trunc128 nodeAns) auth sigOpt st11 d_tot c_tot
              (by dsimp only [d_tot, d_mid]; unfold S_XMSS_S_MAX S_XMSS_S_OVERHEAD; omega)
              (by dsimp only [c_tot]; unfold C_XMSS_S_MAX C_XMSS_S_OVERHEAD; omega)
              rfl
              (by change st10.getReg a0 = _; rw [hr10.2.1, hwh.1, lo64_trunc128])
              (by change st10.getReg a1 = _; rw [hr10.2.2.1, hwh.2.1, hi64_trunc128])
              h11_cs
              (fun hin => by
                by_cases hinL : targetLeaf < startIdx + 2 ^ h
                · have hL := h3_in ⟨hin.1, hinL⟩
                  have hnotR : ¬ (startIdx + 2 ^ h ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ h + 2 ^ h) := by omega
                  have h5_pres : ∀ a : Word, 0x3000 ≤ a.toNat → a.toNat < 0x31D0 → st5.getMem a = st3.getMem a := fun a hlo hhi =>
                    (h5_no hnotR a ⟨Or.inr (by omega), by intro he; subst he; simp at hhi, Or.inl (by omega)⟩).trans
                      (h4_mem_low a (by omega))
                  refine ⟨fun j => ?_, ?_⟩
                  · by_cases hj : j.val < h
                    · have hj_auth := hL.1 ⟨j.val, hj⟩
                      have hne_h0 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h1 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h2 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h3 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      simp only [auth, hj, ↓reduceDIte, inLeft, hinL, ↓reduceIte]
                      constructor
                      · rw [h11_mem, h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega)),
                          h7_fr _ hne_h0 hne_h1, h5_pres _ (by simp [SIGN_SCRATCH_BASE]; omega) (by simp [SIGN_SCRATCH_BASE]; omega)]
                        exact hj_auth.1
                      · rw [h11_mem, h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega)),
                          h7_fr _ hne_h2 hne_h3, h5_pres _ (by simp [SIGN_SCRATCH_BASE]; omega) (by simp [SIGN_SCRATCH_BASE]; omega)]
                        exact hj_auth.2
                    · have hjeq : j.val = h := by have := j.isLt; omega
                      simp only [auth, dif_neg hj, inLeft, hinL, ↓reduceIte, hjeq]
                      have ha7 := h7_auth hin; simp only [hinL, ↓reduceIte] at ha7
                      exact ⟨(h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ha7.1),
                        (h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ha7.2)⟩
                  · rcases hL.2 with ⟨wsig, hws_eq, hws_mem⟩
                    refine ⟨wsig, by simp only [sigOpt, inLeft, hinL, ↓reduceIte]; exact hws_eq, fun j hj => ?_⟩
                    have hlo0 : 0x3000 ≤ (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)).toNat := by simp [SIGN_SCRATCH_BASE]; omega
                    have hhi0 : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)).toNat < 0x3140 := by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega
                    have hlo1 : 0x3000 ≤ (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)).toNat := by simp [SIGN_SCRATCH_BASE]; omega
                    have hhi1 : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)).toNat < 0x3140 := by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega
                    constructor
                    · rw [h11_mem, h9_post_fr _ (Or.inr (by omega)),
                        h7_fr _ (by intro he; rw [he] at hhi0; simp [SIGN_SCRATCH_BASE] at hhi0; omega)
                          (by intro he; rw [he] at hhi0; simp [SIGN_SCRATCH_BASE] at hhi0; omega),
                        h5_pres _ hlo0 (by omega)]
                      exact (hws_mem j hj).1
                    · rw [h11_mem, h9_post_fr _ (Or.inr (by omega)),
                        h7_fr _ (by intro he; rw [he] at hhi1; simp [SIGN_SCRATCH_BASE] at hhi1; omega)
                          (by intro he; rw [he] at hhi1; simp [SIGN_SCRATCH_BASE] at hhi1; omega),
                        h5_pres _ hlo1 (by omega)]
                      exact (hws_mem j hj).2
                · have hR := h5_in ⟨by omega, by omega⟩
                  refine ⟨fun j => ?_, ?_⟩
                  · by_cases hj : j.val < h
                    · have hj_auth := hR.1 ⟨j.val, hj⟩
                      have hne_h0 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h1 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h2 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      have hne_h3 : BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8) ≠
                          BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
                        intro he; have := congrArg BitVec.toNat he; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
                      simp only [auth, hj, ↓reduceDIte, inLeft, hinL, ↓reduceIte]
                      exact ⟨(h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ((h7_fr _ hne_h0 hne_h1).trans hj_auth.1)),
                        (h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ((h7_fr _ hne_h2 hne_h3).trans hj_auth.2))⟩
                    · have hjeq : j.val = h := by have := j.isLt; omega
                      simp only [auth, dif_neg hj, inLeft, hinL, ↓reduceIte, hjeq]
                      have ha7 := h7_auth hin; simp only [hinL, ↓reduceIte] at ha7
                      exact ⟨(h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ha7.1),
                        (h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans ha7.2)⟩
                  · rcases hR.2 with ⟨wsig, hws_eq, hws_mem⟩
                    refine ⟨wsig, by simp only [sigOpt, inLeft, hinL, ↓reduceIte]; exact hws_eq, fun j hj => ?_⟩
                    have hhi0 : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)).toNat < 0x3140 := by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega
                    have hhi1 : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)).toNat < 0x3140 := by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega
                    exact ⟨(h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans
                        ((h7_fr _ (by intro he; rw [he] at hhi0; simp [SIGN_SCRATCH_BASE] at hhi0; omega)
                          (by intro he; rw [he] at hhi0; simp [SIGN_SCRATCH_BASE] at hhi0; omega)).trans (hws_mem j hj).1)),
                      (h11_mem _).trans ((h9_post_fr _ (Or.inr (by simp [SIGN_SCRATCH_BASE]; omega))).trans
                        ((h7_fr _ (by intro he; rw [he] at hhi1; simp [SIGN_SCRATCH_BASE] at hhi1; omega)
                          (by intro he; rw [he] at hhi1; simp [SIGN_SCRATCH_BASE] at hhi1; omega)).trans (hws_mem j hj).2))⟩)
              (fun a ha => by
                have ha_sp : a.toNat < 0xF00000 ∨ (st2.getReg sp).toNat ≤ a.toNat :=
                  ha.2.2.2.imp id (fun hge => by rw [h2_sp_nat]; omega)
                have hne_a0 : a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h) := by
                  intro he; subst he; rcases ha.2.1 with h0 | h0 <;> (simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at h0; omega)
                have hne_a1 : a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * h + 8) := by
                  intro he; subst he; rcases ha.2.1 with h0 | h0 <;> (simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at h0; omega)
                have hne_s24 : a ≠ st3.getReg sp + 24#64 := by
                  intro he; have := congrArg BitVec.toNat he; rw [(h3_sp_off 24 (by omega) (by omega)).1] at this; rcases ha.2.2.2 with h0 | h0 <;> omega
                have hne_s32 : a ≠ st3.getReg sp + 32#64 := by
                  intro he; have := congrArg BitVec.toNat he; rw [(h3_sp_off 32 (by omega) (by omega)).1] at this; rcases ha.2.2.2 with h0 | h0 <;> omega
                rw [h11_mem, h9_post_fr a (ha.1.imp id (fun h0 => by omega)), h7_fr a hne_a0 hne_a1,
                  h5_fr a ⟨ha.1, ha.2.1, ha.2.2.1, by rw [h4_sp]; exact ha_sp⟩,
                  hm4.2.2 a hne_s24 hne_s32,
                  h3_fr a ⟨ha.1, ha.2.1, ha.2.2.1, ha_sp⟩,
                  h2_stack.2.2.2 a (ha.2.2.2.imp (fun h0 => by change a.toNat < (s.getReg sp).toNat - 48; omega) id)]; rfl)
              (fun hnot a ha => by
                have hnotL : ¬ (startIdx ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ h) := by omega
                have hnotR : ¬ (startIdx + 2 ^ h ≤ targetLeaf ∧ targetLeaf < startIdx + 2 ^ h + 2 ^ h) := by omega
                have ha_sp : a.toNat < 0xF00000 ∨ (st2.getReg sp).toNat ≤ a.toNat :=
                  ha.2.2.imp id (fun hge => by rw [h2_sp_nat]; omega)
                have hne_s24 : a ≠ st3.getReg sp + 24#64 := by
                  intro he; have := congrArg BitVec.toNat he; rw [(h3_sp_off 24 (by omega) (by omega)).1] at this; rcases ha.2.2 with h0 | h0 <;> omega
                have hne_s32 : a ≠ st3.getReg sp + 32#64 := by
                  intro he; have := congrArg BitVec.toNat he; rw [(h3_sp_off 32 (by omega) (by omega)).1] at this; rcases ha.2.2 with h0 | h0 <;> omega
                rw [h11_mem, h9_post_fr a (ha.1.imp id (fun h0 => by omega)), h7_no hnot a,
                  h5_no hnotR a ⟨ha.1, ha.2.1, by rw [h4_sp]; exact ha_sp⟩,
                  hm4.2.2 a hne_s24 hne_s32,
                  h3_no hnotL a ⟨ha.1, ha.2.1, ha_sp⟩,
                  h2_stack.2.2.2 a (ha.2.2.imp (fun h0 => by change a.toNat < (s.getReg sp).toNat - 48; omega) id)]; rfl)))


end ShrincsGolfCandidate.W2.Ref.SignXmss
