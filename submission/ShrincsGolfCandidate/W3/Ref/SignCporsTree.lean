import ShrincsGolfCandidate.W3.Ref.SignCporsChain

namespace ShrincsGolfCandidate.W3.Ref.SignCpors
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 MachineState OracleComp
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.SignHt
open ShrincsGolfCandidate.W3.Ref.CporsMath
open ShrincsGolfCandidate.W3.Ref.SignHtDriver

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! #### 4a (cont.). Block accessors & `exec_cporsTree_base` (`t = 0`, `idx 284..365`) -/

private theorem hdrW1_pairIdx (p : Nat) (hp : p < 2 ^ 16) :
    BitVec.ofNat 64 p = hdrW1 (addr16 p) 0 0 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_hdrW1]
  simp only [addr16, BitVec.toNat_ofNat, show (0 : BitVec 16).toNat = 0 from rfl]
  rw [Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.mod_eq_of_lt hp]
  omega

private theorem blkCpBasePrf_regs (s : MachineState) :
    let st := blkCpBasePrf.res.toState s
    st.pc = pcAt 307 ∧
    st.getReg sp = s.getReg sp + BitVec.ofInt 64 (-48) ∧
    st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg s0 = s.getReg a1 ∧
    st.getReg s1 = s.getReg s1 ∧ st.getReg s2 = s.getReg s2 ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    st.getReg .x5 = 0#64 ∧ st.getReg .x10 = 0x2000#64 ∧
    st.getReg .x11 = 64#64 ∧ st.getReg .x12 = 0x2180#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBasePrf_obl (s : MachineState) (hsp_lo : 0xF00000 + 48 ≤ (s.getReg sp).toNat)
    (h32 : accessValid (s.getReg sp + 0xffffffffffffffe0#64) 8 = true)
    (h40 : accessValid (s.getReg sp + 0xffffffffffffffd8#64) 8 = true)
    (h48 : accessValid (s.getReg sp + 0xffffffffffffffd0#64) 8 = true) :
    ∀ o ∈ blkCpBasePrf.res.st.obl, o.holds s := by
  have h48n : (s.getReg sp + 0xffffffffffffffd0#64).toNat = (s.getReg sp).toNat - 48 :=
    sp_add_neg_toNat _ _ 48 (by decide) (by omega) (by omega)
  have h40n : (s.getReg sp + 0xffffffffffffffd8#64).toNat = (s.getReg sp).toNat - 40 :=
    sp_add_neg_toNat _ _ 40 (by decide) (by omega) (by omega)
  have h32n : (s.getReg sp + 0xffffffffffffffe0#64).toNat = (s.getReg sp).toNat - 32 :=
    sp_add_neg_toNat _ _ 32 (by decide) (by omega) (by omega)
  intro o ho
  simp only [blkCpBasePrf.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact h32
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact h40
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr => exact h48
  all_goals (dsimp only [Oblig.holds, Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, h32n, h40n, h48n] at this; omega)

private theorem blkCpBasePrf_mem (s : MachineState) (hsp_lo : 0xF00000 + 48 ≤ (s.getReg sp).toNat) :
    let st := blkCpBasePrf.res.toState s
    st.getMem 0x2000#64 = (s.getReg s10 ||| 8#64) ∧
    st.getMem 0x2008#64 = s.getReg a1 ∧
    st.getMem 0x2010#64 = s.getMem 0x20#64 ∧
    st.getMem 0x2018#64 = s.getMem 0x28#64 ∧
    st.getMem 0x2020#64 = s.getMem 0x30#64 ∧
    st.getMem 0x2028#64 = s.getMem 0x38#64 ∧
    st.getMem 0x2030#64 = 0#64 ∧
    st.getMem 0x2038#64 = 0#64 ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-48)) = s.getReg ra ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-40)) = s.getReg s0 ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-32)) = s.getReg s1 ∧
    (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
      (a.toNat < (s.getReg sp).toNat - 48 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      st.getMem a = s.getMem a) := by
  have h48 : (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = (s.getReg sp).toNat - 48 :=
    sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
  have h40 : (s.getReg sp + BitVec.ofInt 64 (-40)).toNat = (s.getReg sp).toNat - 40 :=
    sp_add_neg_toNat _ _ 40 (toNat_ofInt_neg 40 (by omega) (by omega)) (by omega) (by omega)
  have h32 : (s.getReg sp + BitVec.ofInt 64 (-32)).toNat = (s.getReg sp).toNat - 32 :=
    sp_add_neg_toNat _ _ 32 (toNat_ofInt_neg 32 (by omega) (by omega)) (by omega) (by omega)
  have h48' : (0xffffffffffffffd0#64 : Word) = BitVec.ofInt 64 (-48) := by decide
  have h40' : (0xffffffffffffffd8#64 : Word) = BitVec.ofInt 64 (-40) := by decide
  have h32' : (0xffffffffffffffe0#64 : Word) = BitVec.ofInt 64 (-32) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; have := congrArg BitVec.toNat h; rw [h48] at this; simp at this; omega)]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h48, h32]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h48, h40]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; have := congrArg BitVec.toNat h; rw [h40] at this; simp at this; omega)]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h40, h32]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; have := congrArg BitVec.toNat h; rw [h32] at this; simp at this; omega)]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32'])]; rfl
  · intro a ha1 ha2
    rw [Result_toState_getMem]; dsimp only [blkCpBasePrf.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha1; omega)]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h32]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h40]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48', h48]; omega)]
    rfl

private theorem blkCpBaseCall0_regs (s : MachineState) :
    let st := blkCpBaseCall0.res.toState s
    st.pc = pcAt IDX_procCporsChain2 ∧
    st.getReg ra = pcAt 316 ∧
    st.getReg a0 = (s.getReg s0 <<< ((1#64 : Word).toNat % 64)) ∧
    st.getReg a2 = s.getMem 0x2180#64 ∧
    st.getReg a3 = s.getMem 0x2188#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBaseCall0_mem (s : MachineState) :
    let st := blkCpBaseCall0.res.toState s
    st.getMem 0x21E0#64 = s.getMem 0x2190#64 ∧
    st.getMem 0x21E8#64 = s.getMem 0x2198#64 ∧
    (∀ a : Word, a ≠ 0x21E0#64 → a ≠ 0x21E8#64 → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, fun a h1 h2 => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseCall0.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseCall0.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseCall0.res]
    rw [memEval_const_ne _ _ _ _ _ h2, memEval_const_ne _ _ _ _ _ h1]; rfl

private theorem blkCpBaseCall1_regs (s : MachineState) :
    let st := blkCpBaseCall1.res.toState s
    st.pc = pcAt IDX_procCporsChain2 ∧
    st.getReg ra = pcAt 324 ∧
    st.getReg s1 = s.getReg a2 ∧
    st.getReg a0 = (s.getReg s0 <<< ((1#64 : Word).toNat % 64)) + 1#64 ∧
    st.getReg a2 = s.getMem 0x21E0#64 ∧
    st.getReg a3 = s.getMem 0x21E8#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s2 = s.getReg s2 ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBaseCall1_obl (s : MachineState)
    (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 48 ≤ MEMORY_BYTES)
    (h32 : accessValid (s.getReg sp + 32#64) 8 = true)
    (h24 : accessValid (s.getReg sp + 24#64) 8 = true) :
    ∀ o ∈ blkCpBaseCall1.res.st.obl, o.holds s := by
  have h24n : (s.getReg sp + 24#64).toNat = (s.getReg sp).toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h32n : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  simp only [blkCpBaseCall1.res, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
  repeat' constructor
  all_goals first
    | exact h32 | exact h24
    | (rw [show Reg.x2 = sp from rfl]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, h24n, h32n] at this; omega)

private theorem blkCpBaseCall1_mem (s : MachineState) (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 48 ≤ MEMORY_BYTES) :
    let st := blkCpBaseCall1.res.toState s
    st.getMem (s.getReg sp + 24#64) = s.getReg a0 ∧
    st.getMem (s.getReg sp + 32#64) = s.getReg a1 ∧
    (∀ a : Word, a ≠ s.getReg sp + 24#64 → a ≠ s.getReg sp + 32#64 → st.getMem a = s.getMem a) := by
  have h24 : (s.getReg sp + 24#64).toNat = (s.getReg sp).toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h32 : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseCall1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h24, h32]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBaseCall1.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · intro a h0 h1
    rw [Result_toState_getMem]; dsimp only [blkCpBaseCall1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h1 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h0 (BitVec.eq_of_toNat_eq h))]
    rfl

private theorem blkCpBasePreHash_regs (s : MachineState) :
    let st := blkCpBasePreHash.res.toState s
    st.pc = pcAt 357 ∧
    st.getReg s1 = (s.getReg s1 ||| s.getReg a2) ∧
    st.getReg .x5 = 0#64 ∧ st.getReg .x10 = 0x2000#64 ∧
    st.getReg .x11 = 64#64 ∧ st.getReg .x12 = 0x2180#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s2 = s.getReg s2 ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpBasePreHash_obl (s : MachineState)
    (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 48 ≤ MEMORY_BYTES)
    (h32 : accessValid (s.getReg sp + 32#64) 8 = true)
    (h24 : accessValid (s.getReg sp + 24#64) 8 = true) :
    ∀ o ∈ blkCpBasePreHash.res.st.obl, o.holds s := by
  have h24n : (s.getReg sp + 24#64).toNat = (s.getReg sp).toNat + 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h32n : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  simp only [blkCpBasePreHash.res, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
  repeat' constructor
  all_goals first
    | exact h32 | exact h24
    | (rw [show Reg.x2 = sp from rfl]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, h24n, h32n] at this; omega)

private theorem blkCpBasePreHash_mem (s : MachineState) :
    let st := blkCpBasePreHash.res.toState s
    st.getMem 0x2000#64 = (s.getReg s10 ||| 10#64) ∧
    st.getMem 0x2008#64 = ((s.getReg s0 <<< ((16#64 : Word).toNat % 64)) ||| 1#64) ∧
    st.getMem 0x2010#64 = s.getMem (s.getReg sp + 24#64) ∧
    st.getMem 0x2018#64 = s.getMem (s.getReg sp + 32#64) ∧
    st.getMem 0x2020#64 = s.getReg a0 ∧
    st.getMem 0x2028#64 = s.getReg a1 ∧
    st.getMem 0x2030#64 = 0#64 ∧
    st.getMem 0x2038#64 = 0#64 ∧
    (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha; rw [Result_toState_getMem]; dsimp only [blkCpBasePreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega)]
    rfl

private theorem blkCpBasePostHash_regs (s : MachineState) :
    let st := blkCpBasePostHash.res.toState s
    st.pc = pcAt 365 ∧
    st.getReg a0 = s.getMem 0x2180#64 ∧
    st.getReg a1 = s.getMem 0x2188#64 ∧
    st.getReg a2 = s.getReg s1 ∧
    st.getReg ra = s.getMem (s.getReg sp) ∧
    st.getReg s0 = s.getMem (s.getReg sp + 8#64) ∧
    st.getReg s1 = s.getMem (s.getReg sp + 16#64) ∧
    st.getReg sp = s.getReg sp + 48#64 ∧
    st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkCpBasePostHash_obl (s : MachineState)
    (h16 : accessValid (s.getReg sp + 16#64) 8 = true)
    (h8 : accessValid (s.getReg sp + 8#64) 8 = true)
    (h0 : accessValid (s.getReg sp) 8 = true) :
    ∀ o ∈ blkCpBasePostHash.res.st.obl, o.holds s := by
  intro o ho; simp only [blkCpBasePostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h16
  · exact h8
  · simpa [Oblig.holds, Addr.eval, E.eval] using h0

private theorem exec_cporsTree_base {α : Type} (pos : BitVec 43) (sk : SecretKey) (sorted : List Nat)
    (hlen : sorted.length = 9) (hbound : ∀ f ∈ sorted, f < 2 ^ 18)
    (hasc : ascStrict (sorted.map (· / 2)) = true)
    (spIdx : Nat) (hspIdx : spIdx + 1 ≤ 2 ^ 16)
    (lvlNodes : Nat → List (Bytes 16))
    (hcap : ∀ l : Fin 17, (lvlNodes l.val).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) 0 spIdx l.val).length ≤ 16)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Bytes 16 × CpTab) → OracleComp HashSpec α)
    (hfuel : S_CP_BASE_MAX ≤ fuel)
    (hpc : s.pc = pcAt IDX_procCporsTree)
    (hsp_lo : 0xF00000 + 48 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = posW0Base pos)
    (ha0 : s.getReg a0 = 0#64)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 spIdx)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hsk : SkLoaded sk s)
    (hkp : s.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * spIdx)))
    (hf : CporsFLoaded sorted s)
    (hlvl : OctLvlLoaded lvlNodes s)
    (hcont : ∀ (root : Bytes 16) (tab : CpTab) (s' : MachineState) (steps cyc : Nat),
      steps ≤ S_CP_BASE_MAX →
      cyc ≤ C_CP_BASE_MAX →
      (∀ n, tab.node 1 n = root) →
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 root →
      s'.getReg a1 = hi64 root →
      s'.getReg a2 = (if subHas 0 spIdx (sorted.map (· / 2)) then 1#64 else 0#64) →
      CalleeSavedEq s s' →
      s'.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * (spIdx + 1))) →
      CpChainRangeLoaded sorted tab (2 * spIdx) (2 * (spIdx + 1)) s' →
      OctLvlLoaded (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) 0 spIdx l) s' →
      (∀ a : Word, OutsideCpTree (s.getReg sp).toNat (kCount sorted (2 * spIdx)) a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge cyc 6)) <$> Riscv.execute signImage (fuel - steps) s' = cont (root, tab)) :
    k <$> Riscv.execute signImage fuel s = cpTree pos sk 0 spIdx >>= cont := by
  have hsp_sub48 : (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = (s.getReg sp).toNat - 48 :=
    sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
  have hsp_sub40 : (s.getReg sp + BitVec.ofInt 64 (-40)).toNat = (s.getReg sp).toNat - 40 :=
    sp_add_neg_toNat _ _ 40 (toNat_ofInt_neg 40 (by omega) (by omega)) (by omega) (by omega)
  have hsp_sub32 : (s.getReg sp + BitVec.ofInt 64 (-32)).toNat = (s.getReg sp).toNat - 32 :=
    sp_add_neg_toNat _ _ 32 (toNat_ofInt_neg 32 (by omega) (by omega)) (by omega) (by omega)
  have hsp_av : ∀ (m : Nat), m ∈ [48, 40, 32] → accessValid (s.getReg sp + BitVec.ofInt 64 (-(m : Int))) 8 = true := by
    intro m hm
    have hm_val : m = 48 ∨ m = 40 ∨ m = 32 := by simpa using hm
    have hnat : (s.getReg sp + BitVec.ofInt 64 (-(m : Int))).toNat = (s.getReg sp).toNat - m :=
      sp_add_neg_toNat _ _ m (toNat_ofInt_neg m (by omega) (by omega)) (by omega) (by omega)
    exact accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)
  -- 1. bne a0 zero (not taken) -> 285 -> blkCpBasePrf -> 307
  have hf284 : fetch signImage s = some (.base (.BNE a0 zero 0x148#13)) := fetch_sign (i := 284) hpc rfl
  have h284 : Steps signImage s 1 1 (s.setPC (pcAt 285)) :=
    (step_bne_not_taken hf284 (by rw [ha0, getReg_zero])).of_state_eq (by rw [hpc]; rfl)
  set st0 := s.setPC (pcAt 285)
  have hblkPrf := (pathRun_sound cfgNA signImage (pcAt 307) st0 30 (pcAt 285) stGpS11
    blkCpBasePrf.res blkCpBasePrf (blkCpBasePrf_obl st0 hsp_lo
      (hsp_av 32 (by simp)) (hsp_av 40 (by simp)) (hsp_av 48 (by simp)))).1
  rw [stGpS11_toState_eq st0 (pcAt 285) rfl hgp hs11] at hblkPrf
  set st1 := blkCpBasePrf.res.toState st0
  have hr1 := blkCpBasePrf_regs st0
  have hm1 := blkCpBasePrf_mem st0 hsp_lo
  have h1_sp : st1.getReg sp = s.getReg sp + BitVec.ofInt 64 (-48) := hr1.2.1
  have h1_sp_lo : 0xF00000 ≤ (st1.getReg sp).toNat := by rw [h1_sp, hsp_sub48]; omega
  have h1_sp_hi : (st1.getReg sp).toNat + 48 ≤ MEMORY_BYTES := by rw [h1_sp, hsp_sub48]; omega
  have h1_sp_al : (st1.getReg sp).toNat % 8 = 0 := by rw [h1_sp, hsp_sub48]; omega
  have hstep01 := Steps.trans h284 hblkPrf
  let fuel1 := fuel - (1 + blkCpBasePrf.res.steps) - 1
  rw [show fuel = (fuel1 + 1) + (1 + blkCpBasePrf.res.steps) by dsimp only [fuel1]; unfold S_CP_BASE_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hstep01]
  -- 2. ECALL: hashPrf2Cp pos spIdx sk
  conv_rhs => unfold cpTree hashPrf2Cp; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  have hf307 : fetch signImage st1 = some (.base .ECALL) := fetch_sign (i := 307) hr1.1 rfl
  have hv1 : hashArgumentsValid st1 = true := by
    dsimp only [st1]; unfold hashArgumentsValid
    rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; decide
  have hq1 : hashInput st1 = qPrf2Cp (pos48 pos) (addr16 spIdx) sk := by
    have h10 : (st1.getReg .x10).toNat % 8 = 0 := by dsimp only [st1]; rw [hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide
    rw [hashInput_eq_words st1 0 hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) h10,
        hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hrw : st1.readWords 0x2000#64 8 =
        [ hdrW0 TAG_PRF2_CP 0 (pos48 pos), hdrW1 (addr16 spIdx) 0 0 0,
          sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64,
          0#64, 0#64 ] := by
      simp only [MachineState.readWords,
        show (0x2000#64 + 8 : Word) = 0x2008#64 by decide, show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
        show (0x2010#64 + 8 : Word) = 0x2018#64 by decide, show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
        show (0x2020#64 + 8 : Word) = 0x2028#64 by decide, show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
        show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
      rw [hm1.1, show st0.getReg s10 = posW0Base pos from hs10,
          show (8#64 : Word) = TAG_PRF2_CP.zeroExtend 64 by decide, posW0Base_or_tag pos TAG_PRF2_CP,
          hm1.2.1, show st0.getReg a1 = BitVec.ofNat 64 spIdx from ha1, hdrW1_pairIdx spIdx (by omega),
          hm1.2.2.1, show st0.getMem 0x20#64 = sk.extractLsb' 0 64 from hsk.1,
          hm1.2.2.2.1, show st0.getMem 0x28#64 = sk.extractLsb' 64 64 from hsk.2.1,
          hm1.2.2.2.2.1, show st0.getMem 0x30#64 = sk.extractLsb' 128 64 from hsk.2.2.1,
          hm1.2.2.2.2.2.1, show st0.getMem 0x38#64 = sk.extractLsb' 192 64 from hsk.2.2.2,
          hm1.2.2.2.2.2.2.1, hm1.2.2.2.2.2.2.2.1]
    rw [hrw]; exact queryOfWords_qPrf2Cp ..
  rw [SignHt.map_execute_hash fuel1 hf307 hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv1,
      hq1, blocks_qPrf2Cp, Nat.mul_one]
  refine bind_congr fun prfRaw => ?_
  set sv0 := (splitPrf2 prfRaw).1
  set sv1 := (splitPrf2 prfRaw).2
  set st2 := writeHash st1 prfRaw
  have hwh1 := SignHt.getMem_writeHash_2180 st1 prfRaw hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h2_mem_fr : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) →
      (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) →
      (a.toNat < (s.getReg sp).toNat - 48 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      st2.getMem a = s.getMem a := fun a h1 h2 h3 =>
    (SignHt.getMem_writeHash_2180_frame st1 prfRaw a hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2).trans
      (hm1.2.2.2.2.2.2.2.2.2.2.2 a h1 h3)
  -- 3. blkCpBaseCall0 (308 -> 315 -> IDX_procCporsChain2)
  have hblkC0 := (pathRun_sound cfgNA signImage (pcAt IDX_procCporsChain2) st2 15 (pcAt 308) stGpS11
    blkCpBaseCall0.res blkCpBaseCall0 (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt 308)
    (by rw [show st2 = writeHash st1 prfRaw from rfl, pc_writeHash, hr1.1]; rfl)
    (by rw [show st2 = writeHash st1 prfRaw from rfl, getReg_writeHash]; exact hr1.2.2.1)
    (by rw [show st2 = writeHash st1 prfRaw from rfl, getReg_writeHash]; exact hr1.2.2.2.1)] at hblkC0
  set st3 := blkCpBaseCall0.res.toState st2
  have hr3 := blkCpBaseCall0_regs st2
  have hm3 := blkCpBaseCall0_mem st2
  let fuel3 := fuel1 - blkCpBaseCall0.res.steps
  rw [show fuel1 = fuel3 + blkCpBaseCall0.res.steps by dsimp only [fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hblkC0]
  have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 spIdx := by
    rw [hr3.2.2.2.2.2.2.2.1, show st2 = writeHash st1 prfRaw from rfl, getReg_writeHash]; exact hr1.2.2.2.2.1.trans ha1
  have h3_a0 : st3.getReg a0 = BitVec.ofNat 64 (2 * spIdx) := by
    rw [hr3.2.2.1, show st2 = writeHash st1 prfRaw from rfl, getReg_writeHash, hr1.2.2.2.2.1,
        show st0.getReg a1 = BitVec.ofNat 64 spIdx from ha1]
    change BitVec.ofNat 64 spIdx <<< 1 = _
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have h3_s10 : st3.getReg s10 = posW0Base pos := by
    rw [hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, show st2 = writeHash st1 prfRaw from rfl, getReg_writeHash]
    exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10
  have h3_mem_fr : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2200 ≤ a.toNat) →
      (a.toNat < (s.getReg sp).toNat - 48 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      st3.getMem a = s.getMem a := fun a h1 h2 =>
    (hm3.2.2 a (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)).trans
      (h2_mem_fr a (by omega) (by omega) h2)
  have h3_s1v : st3.getMem 0x21E0#64 = lo64 sv1 ∧ st3.getMem 0x21E8#64 = hi64 sv1 :=
    ⟨hm3.1.trans (hwh1.2.2.1.trans (lo64_splitPrf2_snd prfRaw).symm),
     hm3.2.1.trans (hwh1.2.2.2.trans (hi64_splitPrf2_snd prfRaw).symm)⟩
  -- 4. exec_cporsChain2 for leaf 2 * spIdx
  refine exec_cporsChain2 pos sorted hlen hbound hasc (2 * spIdx) (by omega) sv0 st3 fuel3 _ _
    (by dsimp only [fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega)
    hr3.1 hr3.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h3_s10 h3_a0
    (hr3.2.2.2.1.trans (hwh1.1.trans (lo64_splitPrf2_fst prfRaw).symm))
    (hr3.2.2.2.2.1.trans (hwh1.2.1.trans (hi64_splitPrf2_fst prfRaw).symm))
    (by rw [hr3.2.1]; decide)
    ((h3_mem_fr 0x3370#64 (Or.inr (by decide)) (Or.inl (by simp; omega))).trans hkp)
    (fun j => (h3_mem_fr _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hf j)) ?_
  intro l0 c0 st4 steps4 cyc4 hst4 hcyc4 h4_pc h4_a0 h4_a1 h4_a2 h4_cs h4_kp h4_harv h4_out
  set h0 := (sorted.map (· / 2)).any (fun x => decide (x = 2 * spIdx))
  have h4_sp : st4.getReg sp = st1.getReg sp :=
    h4_cs.1.trans (hr3.2.2.2.2.2.1.trans (getReg_writeHash st1 prfRaw sp))
  have h4_gp : st4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h4_cs.2.1.trans hr3.2.2.2.2.2.2.1
  have h4_s11 : st4.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h4_s0 : st4.getReg s0 = BitVec.ofNat 64 spIdx := h4_cs.2.2.1.trans h3_s0
  have h4_s10 : st4.getReg s10 = posW0Base pos := h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h3_s10
  have h4_out_hi : ∀ a : Word, 0x21A0 ≤ a.toNat → a ≠ 0x3370#64 → st4.getMem a = st3.getMem a := fun a ha hne =>
    h4_out a ⟨by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; have := kCount_le_len sorted (2 * spIdx); omega,
              by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; have := kCount_le_len sorted (2 * spIdx); omega,
              Or.inr (by omega), Or.inr (by omega), hne⟩
  -- 5. blkCpBaseCall1 (316 -> 323 -> IDX_procCporsChain2)
  have hblkC1 := (pathRun_sound cfgNA signImage (pcAt IDX_procCporsChain2) st4 15 (pcAt 316) stGpS11
    blkCpBaseCall1.res blkCpBaseCall1 (blkCpBaseCall1_obl st4
      (by rw [h4_sp]; exact h1_sp_lo) (by rw [h4_sp]; exact h1_sp_hi)
      (by rw [h4_sp]; exact (sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).2)
      (by rw [h4_sp]; exact (sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).2))).1
  rw [stGpS11_toState_eq st4 (pcAt 316) (h4_pc.trans hr3.2.1) h4_gp h4_s11] at hblkC1
  set st5 := blkCpBaseCall1.res.toState st4
  have hr5 := blkCpBaseCall1_regs st4
  have hm5 := blkCpBaseCall1_mem st4 (by rw [h4_sp]; exact h1_sp_lo) (by rw [h4_sp]; exact h1_sp_hi)
  let fuel5 := fuel3 - steps4 - blkCpBaseCall1.res.steps
  rw [show fuel3 - steps4 = fuel5 + blkCpBaseCall1.res.steps by
    dsimp only [fuel5, fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hblkC1]
  have h5_a0 : st5.getReg a0 = BitVec.ofNat 64 (2 * spIdx + 1) := by
    rw [hr5.2.2.2.1, h4_s0]; change (BitVec.ofNat 64 spIdx <<< 1) + 1#64 = _
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  have h5_ne_sp : ∀ a : Word, a.toNat < 0xF00000 → a ≠ st4.getReg sp + 24#64 ∧ a ≠ st4.getReg sp + 32#64 := fun a ha => by
    constructor <;> (intro h; have := congrArg BitVec.toNat h; rw [h4_sp] at this
                     rw [(sp_off_add _ _ h1_sp_lo (by omega) h1_sp_al (by decide)).1] at this; omega)
  have h5_lo_mem : ∀ a : Word, a.toNat < 0xF00000 → st5.getMem a = st4.getMem a := fun a ha =>
    hm5.2.2 a (h5_ne_sp a ha).1 (h5_ne_sp a ha).2
  -- 6. exec_cporsChain2 for leaf 2 * spIdx + 1
  refine exec_cporsChain2 pos sorted hlen hbound hasc (2 * spIdx + 1) (by omega) sv1 st5 fuel5 _ _
    (by dsimp only [fuel5, fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega)
    hr5.1 hr5.2.2.2.2.2.2.2.1 hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h4_s10) h5_a0
    (hr5.2.2.2.2.1.trans ((h4_out_hi 0x21E0#64 (by decide) (by decide)).trans h3_s1v.1))
    (hr5.2.2.2.2.2.1.trans ((h4_out_hi 0x21E8#64 (by decide) (by decide)).trans h3_s1v.2))
    (by rw [hr5.2.1]; decide)
    ((h5_lo_mem 0x3370#64 (by decide)).trans h4_kp)
    (fun j => (h5_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans
      ((h4_out_hi _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).trans
        ((h3_mem_fr _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hf j)))) ?_
  intro l1 c1 st6 steps6 cyc6 hst6 hcyc6 h6_pc h6_a0 h6_a1 h6_a2 h6_cs h6_kp h6_harv h6_out
  set h1 := (sorted.map (· / 2)).any (fun x => decide (x = 2 * spIdx + 1))
  have h6_sp : st6.getReg sp = st1.getReg sp := h6_cs.1.trans (hr5.2.2.2.2.2.2.1.trans h4_sp)
  have h6_gp : st6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h6_cs.2.1.trans hr5.2.2.2.2.2.2.2.1
  have h6_s11 : st6.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    h6_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h6_s0 : st6.getReg s0 = BitVec.ofNat 64 spIdx := h6_cs.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.1.trans h4_s0)
  have h6_s1 : st6.getReg s1 = (if h0 then 1#64 else 0#64) :=
    h6_cs.2.2.2.1.trans (hr5.2.2.1.trans h4_a2)
  have h6_s10 : st6.getReg s10 = posW0Base pos :=
    h6_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h4_s10)
  have h6_out_hi : ∀ a : Word, 0x21A0 ≤ a.toNat → a ≠ 0x3370#64 → st6.getMem a = st5.getMem a := fun a ha hne =>
    h6_out a ⟨by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; have := kCount_le_len sorted (2 * spIdx + 1); omega,
              by intro h; subst h; simp [BitVec.toNat_ofNat] at ha; have := kCount_le_len sorted (2 * spIdx + 1); omega,
              Or.inr (by omega), Or.inr (by omega), hne⟩
  have h6_l0 : st6.getMem (st6.getReg sp + 24#64) = lo64 l0 ∧ st6.getMem (st6.getReg sp + 32#64) = hi64 l0 := by
    rw [h6_sp, ← h4_sp]
    have h24_nat : (st4.getReg sp + 24#64).toNat = (st1.getReg sp).toNat + 24 := by
      rw [h4_sp]; exact (sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).1
    have h32_nat : (st4.getReg sp + 32#64).toNat = (st1.getReg sp).toNat + 32 := by
      rw [h4_sp]; exact (sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).1
    exact ⟨(h6_out_hi _ (by omega) (by intro h; have := congrArg BitVec.toNat h; rw [h24_nat] at this; simp at this; omega)).trans (hm5.1.trans h4_a0),
           (h6_out_hi _ (by omega) (by intro h; have := congrArg BitVec.toNat h; rw [h32_nat] at this; simp at this; omega)).trans (hm5.2.1.trans h4_a1)⟩
  have h6_lvl : OctLvlLoaded lvlNodes st6 := by
    intro l; rcases hlvl l with ⟨hl_le, hl_cnt, hl_el⟩
    have hl_lt := l.isLt
    have hpres : ∀ a : Word, 0x3500 ≤ a.toNat → a.toNat < 0x5100 → st6.getMem a = s.getMem a := fun a hlo hhi =>
      (h6_out_hi a (by omega) (by intro h; subst h; simp at hlo)).trans
        ((h5_lo_mem a (by omega)).trans
          ((h4_out_hi a (by omega) (by intro h; subst h; simp at hlo)).trans
            (h3_mem_fr a (Or.inr (by omega)) (Or.inl (by omega)))))
    refine ⟨hl_le,
      (hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
               (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans hl_cnt,
      fun i hi => ⟨(hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hl_el i hi).1,
                   (hpres _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
                            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hl_el i hi).2⟩⟩
  -- 7. steps_cpBaseHarv (324 -> IDX_cpBaseHash = 339)
  have hcap0 : h0 ≠ h1 → (lvlNodes 0).length < 16 := by
    intro hne
    have h0' : (lvlNodes 0).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) 0 spIdx 0).length ≤ 16 :=
      hcap ⟨0, by decide⟩
    have hlen1 : (subOctLvl dummyCpTab (sorted.map (· / 2)) 0 spIdx 0).length = 1 := by
      simp only [subOctLvl, ite_true]
      change (if !h0 && h1 then _ else if h0 && !h1 then _ else []).length = 1
      cases hh0 : h0 <;> cases hh1 : h1
      · exact absurd (hh0.trans hh1.symm) hne
      · rfl
      · rfl
      · exact absurd (hh0.trans hh1.symm) hne
    omega
  obtain ⟨st7, n7, hn7, hstep7, h7_pc, h7_cs, h7_a0, h7_a1, h7_a2, h7_lvl, h7_mem⟩ :=
    steps_cpBaseHarv h0 h1 l0 l1 lvlNodes st6 (h6_pc.trans hr5.2.1)
      (by rw [h6_sp]; exact h1_sp_lo) (by rw [h6_sp]; exact h1_sp_hi) (by rw [h6_sp]; exact h1_sp_al)
      h6_gp h6_s11 h6_s1 h6_a0 h6_a1 h6_a2 h6_l0.1 h6_l0.2 h6_lvl hcap0
  have h7_sp : st7.getReg sp = st1.getReg sp := h7_cs.1.trans h6_sp
  have h7_gp : st7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h7_cs.2.1.trans h6_gp
  have h7_s11 : st7.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
    h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h6_s11
  -- 8. blkCpBasePreHash (339 -> 357)
  have hblkPH := (pathRun_sound cfgNA signImage (pcAt 357) st7 30 (pcAt IDX_cpBaseHash) stGpS11
    blkCpBasePreHash.res blkCpBasePreHash (blkCpBasePreHash_obl st7
      (by rw [h7_sp]; exact h1_sp_lo) (by rw [h7_sp]; exact h1_sp_hi)
      (by rw [h7_sp]; exact (sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).2)
      (by rw [h7_sp]; exact (sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).2))).1
  rw [stGpS11_toState_eq st7 (pcAt IDX_cpBaseHash) h7_pc h7_gp h7_s11] at hblkPH
  set st8 := blkCpBasePreHash.res.toState st7
  have hr8 := blkCpBasePreHash_regs st7
  have hm8 := blkCpBasePreHash_mem st7
  have hstep68 := Steps.trans hstep7 hblkPH
  let fuel8 := fuel5 - steps6 - (n7 + blkCpBasePreHash.res.steps) - 1
  rw [show fuel5 - steps6 = (fuel8 + 1) + (n7 + blkCpBasePreHash.res.steps) by
    dsimp only [fuel8, fuel5, fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hstep68]
  -- 9. ECALL: hashCpNode pos 1 spIdx l0 l1
  conv_rhs => unfold hashCpNode; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
  have hf357 : fetch signImage st8 = some (.base .ECALL) := fetch_sign (i := 357) hr8.1 rfl
  have hv8 : hashArgumentsValid st8 = true := by
    dsimp only [st8]; unfold hashArgumentsValid
    rw [hr8.2.2.2.1, hr8.2.2.2.2.1, hr8.2.2.2.2.2.1]; decide
  have hq8 : hashInput st8 = qCpNode (pos48 pos) (addr16 1) (addr16 spIdx) l0 l1 := by
    have h10 : (st8.getReg .x10).toNat % 8 = 0 := by dsimp only [st8]; rw [hr8.2.2.2.1]; decide
    rw [hashInput_eq_words st8 0 hr8.2.2.2.2.1 (by decide) h10, hr8.2.2.2.1]
    have h7_l0_lo : st7.getMem (st7.getReg sp + 24#64) = lo64 l0 := by
      rw [h7_sp, h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [(sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).1] at this; simp at this; omega)
            (Or.inr (by rw [(sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).1]; omega)), ← h6_sp]
      exact h6_l0.1
    have h7_l0_hi : st7.getMem (st7.getReg sp + 32#64) = hi64 l0 := by
      rw [h7_sp, h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [(sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).1] at this; simp at this; omega)
            (Or.inr (by rw [(sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).1]; omega)), ← h6_sp]
      exact h6_l0.2
    have hrw : st8.readWords 0x2000#64 8 =
        [ hdrW0 TAG_CP_NODE 0 (pos48 pos), hdrW1 (addr16 1) (addr16 spIdx) 0 0,
          lo64 l0, hi64 l0, lo64 l1, hi64 l1, 0#64, 0#64 ] := by
      simp only [MachineState.readWords,
        show (0x2000#64 + 8 : Word) = 0x2008#64 by decide, show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
        show (0x2010#64 + 8 : Word) = 0x2018#64 by decide, show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
        show (0x2020#64 + 8 : Word) = 0x2028#64 by decide, show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
        show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
      rw [hm8.1, h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h6_s10,
          show (10#64 : Word) = TAG_CP_NODE.zeroExtend 64 by decide, posW0Base_or_tag pos TAG_CP_NODE,
          hm8.2.1, h7_cs.2.2.1.trans h6_s0, hdrW1_cpNode 1 spIdx (by decide) (by omega),
          hm8.2.2.1, h7_l0_lo, hm8.2.2.2.1, h7_l0_hi,
          hm8.2.2.2.2.1, h7_a0, hm8.2.2.2.2.2.1, h7_a1, hm8.2.2.2.2.2.2.1, hm8.2.2.2.2.2.2.2.1]
    rw [hrw]; exact queryOfWords_qCpNode ..
  rw [SignHt.map_execute_hash fuel8 hf357 hr8.2.2.1 hv8, hq8, blocks_qCpNode, Nat.mul_one]
  refine bind_congr fun nodeRaw => ?_
  set p := trunc128 nodeRaw
  set st9 := writeHash st8 nodeRaw
  have hwh9 := SignHt.getMem_writeHash_2180 st8 nodeRaw hr8.2.2.2.2.2.1
  -- 10. blkCpBasePostHash (358 -> 365) + ret (365 -> ra)
  have h9_sp : st9.getReg sp = st1.getReg sp := (getReg_writeHash st8 nodeRaw sp).trans (hr8.2.2.2.2.2.2.1.trans h7_sp)
  have hblkPost := (pathRun_sound cfgNA signImage (pcAt 365) st9 15 (pcAt 358) stGpS11
    blkCpBasePostHash.res blkCpBasePostHash (blkCpBasePostHash_obl st9
      (by rw [h9_sp]; exact (sp_off_add _ 16 h1_sp_lo (by omega) h1_sp_al (by decide)).2)
      (by rw [h9_sp]; exact (sp_off_add _ 8 h1_sp_lo (by omega) h1_sp_al (by decide)).2)
      (by rw [h9_sp]; exact accessValid_8_of_bounds h1_sp_al (by omega)))).1
  rw [stGpS11_toState_eq st9 (pcAt 358)
    (by rw [show st9 = writeHash st8 nodeRaw from rfl, pc_writeHash, hr8.1]; rfl)
    (by rw [show st9 = writeHash st8 nodeRaw from rfl, getReg_writeHash]; exact hr8.2.2.2.2.2.2.2.1)
    (by rw [show st9 = writeHash st8 nodeRaw from rfl, getReg_writeHash]; exact hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)] at hblkPost
  set st10 := blkCpBasePostHash.res.toState st9
  have hr10 := blkCpBasePostHash_regs st9
  have h9_stk : ∀ a : Word, a.toNat < (s.getReg sp).toNat - 24 → (s.getReg sp).toNat - 48 ≤ a.toNat →
      st9.getMem a = st1.getMem a := by
    intro a hhi hlo
    have ha_ge : 0x2000 ≤ a.toNat := by omega
    have h24_ne : a ≠ st4.getReg sp + 24#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h4_sp, (sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub48] at this; omega
    have h32_ne : a ≠ st4.getReg sp + 32#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h4_sp, (sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub48] at this; omega
    rw [SignHt.getMem_writeHash_2180_frame st8 nodeRaw a hr8.2.2.2.2.2.1 (Or.inr (by omega)),
        hm8.2.2.2.2.2.2.2.2 a (Or.inr (by omega)),
        h7_mem a (by intro h; subst h; simp at hlo; omega) (Or.inr (by omega)),
        h6_out_hi a (by omega) (by intro h; subst h; simp at hlo; omega),
        hm5.2.2 a h24_ne h32_ne,
        h4_out_hi a (by omega) (by intro h; subst h; simp at hlo; omega),
        hm3.2.2 a (by intro h; subst h; simp at hlo; omega) (by intro h; subst h; simp at hlo; omega),
        SignHt.getMem_writeHash_2180_frame st1 prfRaw a hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Or.inr (by omega))]
  have h10_ra : st10.getReg ra = s.getReg ra := by
    rw [hr10.2.2.2.2.1, h9_sp, h1_sp, h9_stk _ (by omega) (by omega)]
    exact hm1.2.2.2.2.2.2.2.2.1
  have h10_s0 : st10.getReg s0 = s.getReg s0 := by
    have hsp40_eq : st1.getReg sp + 8#64 = s.getReg sp + BitVec.ofInt 64 (-40) := by
      rw [h1_sp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp_sub48, hsp_sub40, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hr10.2.2.2.2.2.1, h9_sp, hsp40_eq, h9_stk _ (by omega) (by omega)]
    exact hm1.2.2.2.2.2.2.2.2.2.1
  have h10_s1 : st10.getReg s1 = s.getReg s1 := by
    have hsp32_eq : st1.getReg sp + 16#64 = s.getReg sp + BitVec.ofInt 64 (-32) := by
      rw [h1_sp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp_sub48, hsp_sub32, show (16#64 : Word).toNat = 16 by decide, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hr10.2.2.2.2.2.2.1, h9_sp, hsp32_eq, h9_stk _ (by omega) (by omega)]
    exact hm1.2.2.2.2.2.2.2.2.2.2.1
  have h10_sp : st10.getReg sp = s.getReg sp := by
    rw [hr10.2.2.2.2.2.2.2.1, h9_sp, h1_sp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hsp_sub48, show (48#64 : Word).toNat = 48 by decide, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hsp_hi; omega)]; omega
  have hf365 : fetch signImage st10 = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 365) hr10.1 rfl
  have h365 : Steps signImage st10 1 1 (st10.setPC (s.getReg ra)) :=
    (step_jalr hf365).of_state_eq (by rw [setReg_zero, h10_ra, mask_even_ra _ hra])
  have hstep9E := Steps.trans hblkPost h365
  set stEnd := st10.setPC (s.getReg ra)
  let totalSteps := 1 + blkCpBasePrf.res.steps + 1 + blkCpBaseCall0.res.steps + steps4 +
    blkCpBaseCall1.res.steps + steps6 + n7 + blkCpBasePreHash.res.steps + 1 +
    blkCpBasePostHash.res.steps + 1
  let totalCyc := 1 + blkCpBasePrf.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpBaseCall0.res.cycles + cyc4 +
    blkCpBaseCall1.res.cycles + cyc6 + n7 + blkCpBasePreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
    blkCpBasePostHash.res.cycles + 1
  rw [show fuel8 = (fuel - totalSteps) + (blkCpBasePostHash.res.steps + 1) by
    dsimp only [totalSteps, fuel8, fuel5, fuel3, fuel1]; unfold S_CP_BASE_MAX at hfuel; omega]
  rw [SignHt.map_execute_steps hstep9E]
  have hch : (fun r : Execution => k (((((((((r.charge (blkCpBasePostHash.res.cycles + 1) 0).charge
      ORACLE_QUERY_RISCV_CYCLES 1).charge (n7 + blkCpBasePreHash.res.cycles) 0).charge
      cyc6 2).charge blkCpBaseCall1.res.cycles 0).charge cyc4 2).charge
      blkCpBaseCall0.res.cycles 0).charge ORACLE_QUERY_RISCV_CYCLES 1).charge
      (1 + blkCpBasePrf.res.cycles) 0)) = (fun r : Execution => k (r.charge totalCyc 6)) := by
    funext r; apply congrArg k
    cases r with | mk ex st cy co =>
    dsimp only [Execution.charge, totalCyc]
    exact congrArg₂ (Execution.mk ex st) (by omega) (by omega)
  rw [hch]
  -- Combine CalleeSavedEq, memory frame, CpChainRangeLoaded, OctLvlLoaded
  have hEnd_mem_st7 : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) →
      stEnd.getMem a = st7.getMem a := fun a h1 h2 => by
    rw [show stEnd.getMem a = st10.getMem a from rfl, hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a]
    rw [SignHt.getMem_writeHash_2180_frame st8 nodeRaw a hr8.2.2.2.2.2.1 h2, hm8.2.2.2.2.2.2.2.2 a h1]
  have hEnd_cs : CalleeSavedEq s stEnd := by
    have h67_s : ∀ r, r ∈ [s2, s3, s4, s5, s6, s7, s8, s9, s10] → st7.getReg r = s.getReg r := by
      intro r hr; rcases by simpa using hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h7_cs.2.2.2.2.1.trans (h6_cs.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s2).trans hr1.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s3).trans hr1.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s4).trans hr1.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s5).trans hr1.2.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s6).trans hr1.2.2.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s7).trans hr1.2.2.2.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s8).trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (h6_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st1 prfRaw s9).trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))
      · exact h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h6_s10.trans hs10.symm)
    exact ⟨h10_sp, hr10.2.2.2.2.2.2.2.2.1.trans hgp.symm, h10_s0, h10_s1,
      hr10.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s2).trans (hr8.2.2.2.2.2.2.2.2.2.1.trans (h67_s s2 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s3).trans (hr8.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s3 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s4).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s4 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s5).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s5 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s6).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s6 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s7).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s7 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s8).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s8 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s9).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s9 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st8 nodeRaw s10).trans (hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h67_s s10 (by simp)))),
      hr10.2.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
  let tab : CpTab :=
    { chain := fun g h => if g = 2 * spIdx then c0 h else c1 h
      node := fun l n => if l = 0 then (if n = 2 * spIdx then l0 else l1) else p }
  have h10_a2 : stEnd.getReg a2 = (if subHas 0 spIdx (sorted.map (· / 2)) then 1#64 else 0#64) := by
    rw [show stEnd.getReg a2 = st10.getReg a2 from rfl, hr10.2.2.2.1,
        show st9 = writeHash st8 nodeRaw from rfl, getReg_writeHash, hr8.2.1,
        h7_cs.2.2.2.1.trans h6_s1, h7_a2, subHas_zero]
    change _ = if h0 || h1 then 1#64 else 0#64
    cases h0 <;> cases h1 <;> decide
  have hEnd_kp : stEnd.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * (spIdx + 1))) := by
    rw [hEnd_mem_st7 0x3370#64 (Or.inr (by decide)) (Or.inr (by decide)),
        h7_mem 0x3370#64 (by decide) (Or.inl (by decide)), h6_kp,
        show 2 * spIdx + 1 + 1 = 2 * (spIdx + 1) by omega]
  have hEnd_ch : CpChainRangeLoaded sorted tab (2 * spIdx) (2 * (spIdx + 1)) stEnd := by
    intro j hj_lo hj_hi
    have hj_lt : j.val < sorted.length := by rw [hlen]; exact j.isLt
    have haddr_lo : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val)).toNat = 0x90 + 16 * j.val := by
      unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haddr_hi : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8)).toNat = 0x90 + 16 * j.val + 8 := by
      unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haddr_eq0 : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val) = BitVec.ofNat 64 (0x90 + 16 * j.val) := rfl
    have haddr_eq8 : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8) = BitVec.ofNat 64 (0x90 + 16 * j.val + 8) := rfl
    by_cases hj0 : (sorted.getD j.val 0) / 2 = 2 * spIdx
    · have ⟨hjk, hmat0⟩ := eq_kCount_of_div_eq sorted hasc j.val hj_lt (2 * spIdx) hj0
      have hkp1 : kCount sorted (2 * spIdx + 1) = j.val + 1 := by
        have := (kCount_step_hit sorted hasc (2 * spIdx) (by omega) (by rw [← hjk]; exact hj0)).1; omega
      have hpres_lo : stEnd.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val)) = st4.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val)) := by
        rw [hEnd_mem_st7 _ (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega)) (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega)),
            h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq0, haddr_lo] at this; simp at this; omega)
                     (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega)),
            h6_out _ ⟨by intro h; have := congrArg BitVec.toNat h; rw [hkp1] at this; simp [BitVec.toNat_ofNat] at this; omega,
                      by intro h; have := congrArg BitVec.toNat h; rw [hkp1] at this; simp [BitVec.toNat_ofNat] at this; omega,
                      Or.inl (by rw [← haddr_eq0, haddr_lo]; omega), Or.inl (by rw [← haddr_eq0, haddr_lo]; omega),
                      by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq0, haddr_lo] at this; simp at this; omega⟩,
            h5_lo_mem _ (by rw [← haddr_eq0, haddr_lo]; omega)]
      have hpres_hi : stEnd.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val + 8)) = st4.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val + 8)) := by
        rw [hEnd_mem_st7 _ (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega)) (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega)),
            h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq8, haddr_hi] at this; simp at this; omega)
                     (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega)),
            h6_out _ ⟨by intro h; have := congrArg BitVec.toNat h; rw [hkp1] at this; simp [BitVec.toNat_ofNat] at this; omega,
                      by intro h; have := congrArg BitVec.toNat h; rw [hkp1] at this; simp [BitVec.toNat_ofNat] at this; omega,
                      Or.inl (by rw [← haddr_eq8, haddr_hi]; omega), Or.inl (by rw [← haddr_eq8, haddr_hi]; omega),
                      by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq8, haddr_hi] at this; simp at this; omega⟩,
            h5_lo_mem _ (by rw [← haddr_eq8, haddr_hi]; omega)]
      dsimp only [tab]; rw [if_pos hj0, haddr_eq0, haddr_eq8, hpres_lo, hpres_hi, hjk]
      exact h4_harv hmat0
    · have hj1 : (sorted.getD j.val 0) / 2 = 2 * spIdx + 1 := by omega
      have ⟨hjk, hmat1⟩ := eq_kCount_of_div_eq sorted hasc j.val hj_lt (2 * spIdx + 1) hj1
      have hpres_lo : stEnd.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val)) = st6.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val)) := by
        rw [hEnd_mem_st7 _ (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega)) (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega)),
            h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq0, haddr_lo] at this; simp at this; omega)
                     (Or.inl (by rw [← haddr_eq0, haddr_lo]; omega))]
      have hpres_hi : stEnd.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val + 8)) = st6.getMem (BitVec.ofNat 64 (0x90 + 16 * j.val + 8)) := by
        rw [hEnd_mem_st7 _ (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega)) (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega)),
            h7_mem _ (by intro h; have := congrArg BitVec.toNat h; rw [← haddr_eq8, haddr_hi] at this; simp at this; omega)
                     (Or.inl (by rw [← haddr_eq8, haddr_hi]; omega))]
      dsimp only [tab]; rw [if_neg (by omega), haddr_eq0, haddr_eq8, hpres_lo, hpres_hi, hjk]
      exact h6_harv hmat1
  have hEnd_lvl : OctLvlLoaded (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) 0 spIdx l) stEnd := by
    have hfun : (fun l => if l = 0 then lvlNodes 0 ++ (if !h0 && h1 then [l0] else if h0 && !h1 then [l1] else []) else lvlNodes l) =
        (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) 0 spIdx l) := by
      funext l
      by_cases hl0 : l = 0
      · subst hl0
        have hne : ¬ (2 * spIdx + 1 = 2 * spIdx) := by omega
        have hn0 : tab.node 0 (2 * spIdx) = l0 := by simp [tab]
        have hn1 : tab.node 0 (2 * spIdx + 1) = l1 := by dsimp only [tab]; rw [if_pos rfl, if_neg hne]
        simp only [ite_true, subOctLvl, hn0, hn1]; rfl
      · simp only [hl0, ite_false, subOctLvl, List.append_nil]
    rw [← hfun]
    intro l; rcases h7_lvl l with ⟨hl_le, hl_cnt, hl_el⟩
    have hl_lt := l.isLt
    refine ⟨hl_le,
      (hEnd_mem_st7 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                      (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans hl_cnt,
      fun i hi => ⟨(hEnd_mem_st7 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                                   (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hl_el i hi).1,
                   (hEnd_mem_st7 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                                   (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hl_el i hi).2⟩⟩
  have hEnd_out : ∀ a : Word, OutsideCpTree (s.getReg sp).toNat (kCount sorted (2 * spIdx)) a → stEnd.getMem a = s.getMem a := by
    intro a ha
    rcases ha with ⟨ha_ch, ha_sc, ha_kp, ha_c35, ha_c40, ha_sp⟩
    have hk0_le : kCount sorted (2 * spIdx) ≤ 9 := by rw [← hlen]; exact kCount_le_len sorted _
    have hk1_le : kCount sorted (2 * spIdx + 1) ≤ 9 := by rw [← hlen]; exact kCount_le_len sorted _
    have hk_mono : kCount sorted (2 * spIdx) ≤ kCount sorted (2 * spIdx + 1) := kCount_mono sorted hasc (by omega)
    have ha_out4 : OutsideCpChain (kCount sorted (2 * spIdx)) a :=
      ⟨by intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha_ch; omega,
       by intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha_ch; omega,
       by omega, by omega, ha_kp⟩
    have ha_out6 : OutsideCpChain (kCount sorted (2 * spIdx + 1)) a :=
      ⟨by intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha_ch; omega,
       by intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha_ch; omega,
       by omega, by omega, ha_kp⟩
    have ha_ne_24 : a ≠ st4.getReg sp + 24#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h4_sp, (sp_off_add _ 24 h1_sp_lo (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub48] at this; omega
    have ha_ne_32 : a ≠ st4.getReg sp + 32#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h4_sp, (sp_off_add _ 32 h1_sp_lo (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub48] at this; omega
    rw [hEnd_mem_st7 a (by omega) (by omega),
        h7_mem a (by intro h; subst h; change 0x3500 < 0x3500 ∨ 0x3588 ≤ 0x3500 at ha_c35; omega) ha_c40,
        h6_out a ha_out6, hm5.2.2 a ha_ne_24 ha_ne_32, h4_out a ha_out4,
        h3_mem_fr a ha_sc (by rcases ha_sp with h | h; exact Or.inl (by omega); exact Or.inr h)]
  exact hcont p tab stEnd totalSteps totalCyc
    (by dsimp only [totalSteps]; unfold S_CP_BASE_MAX; omega)
    (by dsimp only [totalCyc]; unfold C_CP_BASE_MAX; have hsc := blkCpBasePick_sc; omega)
    (fun _ => rfl) rfl
    (by rw [show stEnd.getReg a0 = st10.getReg a0 from rfl, hr10.2.1]; exact hwh9.1.trans (lo64_trunc128 nodeRaw).symm)
    (by rw [show stEnd.getReg a1 = st10.getReg a1 from rfl, hr10.2.2.1]; exact hwh9.2.1.trans (hi64_trunc128 nodeRaw).symm)
    h10_a2 hEnd_cs hEnd_kp hEnd_ch hEnd_lvl hEnd_out

/-! #### 4b. Recursive-level harvest (`steps_cpRecHarv`, `idx 383 -> 402`) -/

private theorem blkCpRecHarvPrep_regs (s : MachineState) :
    let st := blkCpRecHarvPrep.res.toState s
    st.pc = pcAt 394 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 ∧
    st.getReg t0 =
      (((s.getMem (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) <<< ((4#64 : Word).toNat % 64)) +
        (s.getReg s0 <<< ((8#64 : Word).toNat % 64))) + 0x4000#64) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpRecHarvPrep_obl (s : MachineState)
    (h : accessValid (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) 8 = true) :
    ∀ o ∈ blkCpRecHarvPrep.res.st.obl, o.holds s := by
  intro o ho; simp only [blkCpRecHarvPrep.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl; exact h

private theorem blkCpRecHarvPrep_mem (s : MachineState) (lvl : Nat) (_hlvl : lvl < 17)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 lvl) :
    let st := blkCpRecHarvPrep.res.toState s
    st.getMem (BitVec.ofNat 64 (0x3500 + 8 * lvl)) = s.getMem (BitVec.ofNat 64 (0x3500 + 8 * lvl)) + 1#64 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x3500 + 8 * lvl) → st.getMem a = s.getMem a) := by
  have had : BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64 = BitVec.ofNat 64 (0x3500 + 8 * lvl) := by
    rw [hs0]; change (BitVec.ofNat 64 lvl <<< 3) + 0x3500#64 = _
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecHarvPrep.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x8 = s0 from rfl, had])]
    dsimp only [E.eval, Addr.eval]; rw [show Reg.x8 = s0 from rfl]
    change s.getMem (BinOp.sll.eval (s.getReg s0) 3#64 + 13568#64) + 1#64 = _
    rw [had]
  · rw [Result_toState_getMem]; dsimp only [blkCpRecHarvPrep.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x8 = s0 from rfl, had]; exact fun h => ha (BitVec.eq_of_toNat_eq h))]
    rfl

private theorem blkCpRecPickR_regs (s : MachineState) :
    let st := blkCpRecPickR.res.toState s
    st.pc = pcAt IDX_cpRecHash ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpRecPickL_regs (s : MachineState) :
    let st := blkCpRecPickL.res.toState s
    st.pc = pcAt IDX_cpRecHash ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 ∧ st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg a0 = s.getReg a0 ∧ st.getReg a1 = s.getReg a1 ∧ st.getReg a2 = s.getReg a2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpRecPickR_mem (s : MachineState) (lvl cnt : Nat) (_hlvl : lvl < 17) (_hcnt : cnt < 16)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)) :
    let st := blkCpRecPickR.res.toState s
    st.getMem (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)) = s.getReg a0 ∧
    st.getMem (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8)) = s.getReg a1 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) →
      a ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg t0 + 0#64 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg t0 + 8#64 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPickR.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8])]; rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpRecPickR.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; exact fun h => hne8 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0]; exact fun h => hne0 (BitVec.eq_of_toNat_eq h))]; rfl

private theorem blkCpRecPickL_mem (s : MachineState) (lvl cnt : Nat) (_hlvl : lvl < 17) (_hcnt : cnt < 16)
    (ht0 : s.getReg t0 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)) :
    let st := blkCpRecPickL.res.toState s
    st.getMem (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)) = s.getMem (s.getReg sp + 32#64) ∧
    st.getMem (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8)) = s.getMem (s.getReg sp + 40#64) ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) →
      a ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8) → st.getMem a = s.getMem a) := by
  have h0 : s.getReg t0 + 0#64 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have h8 : s.getReg t0 + 8#64 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8) := by
    rw [ht0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; simp [BitVec.toNat_ofNat]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPickL.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8])]; rfl
  · intro a hne0 hne8
    rw [Result_toState_getMem]; dsimp only [blkCpRecPickL.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h8]; exact fun h => hne8 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x5 = t0 from rfl, h0]; exact fun h => hne0 (BitVec.eq_of_toNat_eq h))]; rfl

private theorem steps_cpRecHarv (lvl : Nat) (hlvl_lt : lvl < 17) (hl hr : Bool) (lr rr : Bytes 16)
    (lvlNodes : Nat → List (Bytes 16)) (s : MachineState)
    (hpc : s.pc = pcAt 383)
    (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 64 ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 lvl)
    (hs2 : s.getReg s2 = if hl then 1#64 else 0#64)
    (ha0 : s.getReg a0 = lo64 rr)
    (ha1 : s.getReg a1 = hi64 rr)
    (ha2 : s.getReg a2 = if hr then 1#64 else 0#64)
    (hlr_lo : s.getMem (s.getReg sp + 32#64) = lo64 lr)
    (hlr_hi : s.getMem (s.getReg sp + 40#64) = hi64 lr)
    (hlvl : OctLvlLoaded lvlNodes s)
    (hcap : hl ≠ hr → (lvlNodes lvl).length < 16) :
    let emitted := if !hl && hr then [lr] else if hl && !hr then [rr] else []
    ∃ (st' : MachineState) (n : Nat),
      n ≤ 1 + blkCpRecHarvPrep.res.steps + 1 + blkCpRecPickL.res.steps ∧
      Steps signImage s n n st' ∧
      st'.pc = pcAt IDX_cpRecHash ∧
      CalleeSavedEq s st' ∧
      st'.getReg a0 = lo64 rr ∧ st'.getReg a1 = hi64 rr ∧
      st'.getReg a2 = (if hr then 1#64 else 0#64) ∧
      OctLvlLoaded (fun l => if l = lvl then lvlNodes lvl ++ emitted else lvlNodes l) st' ∧
      (∀ a : Word, (a.toNat < 0x3500 ∨ 0x3588 ≤ a.toNat) → (a.toNat < 0x4000 ∨ 0x5100 ≤ a.toNat) → st'.getMem a = s.getMem a) := by
  intro emitted
  have hf383 : fetch signImage s = some (.base (.BEQ s2 a2 0x4C#13)) := fetch_sign (i := 383) hpc rfl
  by_cases heq : hl = hr
  · subst heq
    have h383 : Steps signImage s 1 1 (s.setPC (pcAt IDX_cpRecHash)) :=
      (step_beq_taken hf383 (by rw [hs2, ha2])).of_state_eq (by rw [hpc]; rfl)
    have hem : emitted = [] := by dsimp only [emitted]; cases hl <;> rfl
    refine ⟨s.setPC (pcAt IDX_cpRecHash), 1, by omega, h383, rfl, calleeSaved_setPC _ _,
      ha0, ha1, ha2, ?_, fun _ _ _ => rfl⟩
    have hlvl' : (fun l => if l = lvl then lvlNodes lvl ++ emitted else lvlNodes l) = lvlNodes := by
      funext l; simp only [hem, List.append_nil]; split_ifs with h <;> [rw [h]; rfl]
    rw [hlvl']; exact hlvl
  · have hne : s.getReg s2 ≠ s.getReg a2 := by
      rw [hs2, ha2]; cases hl <;> cases hr <;> first | exact absurd rfl heq | decide
    have h383 : Steps signImage s 1 1 (s.setPC (pcAt 384)) :=
      (step_beq_not_taken hf383 hne).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 384)
    have had : BinOp.sll.eval (st1.getReg s0) 3#64 + 13568#64 = BitVec.ofNat 64 (0x3500 + 8 * lvl) := by
      rw [show st1.getReg s0 = BitVec.ofNat 64 lvl from hs0]
      change (BitVec.ofNat 64 lvl <<< 3) + 0x3500#64 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have had_nat : (BitVec.ofNat 64 (0x3500 + 8 * lvl)).toNat = 0x3500 + 8 * lvl := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hblkP := (pathRun_sound cfgNA signImage (pcAt 394) st1 15 (pcAt 384) stGpS11
      blkCpRecHarvPrep.res blkCpRecHarvPrep (blkCpRecHarvPrep_obl st1 (by
        rw [had]; exact accessValid_8_of_bounds (by rw [had_nat]; omega) (by rw [had_nat]; unfold MEMORY_BYTES; omega)))).1
    rw [stGpS11_toState_eq st1 (pcAt 384) rfl hgp hs11] at hblkP
    set st2 := blkCpRecHarvPrep.res.toState st1
    have hr2 := blkCpRecHarvPrep_regs st1
    have hm2 := blkCpRecHarvPrep_mem st1 lvl hlvl_lt hs0
    have hcnt_lt : (lvlNodes lvl).length < 16 := hcap heq
    set cnt := (lvlNodes lvl).length
    have hs_cnt : s.getMem (BitVec.ofNat 64 (0x3500 + 8 * lvl)) = BitVec.ofNat 64 cnt := (hlvl ⟨lvl, hlvl_lt⟩).2.1
    have h2_cnt : st2.getMem (BitVec.ofNat 64 (0x3500 + 8 * lvl)) = BitVec.ofNat 64 (cnt + 1) := by
      rw [hm2.1, show st1.getMem _ = s.getMem _ from rfl, hs_cnt]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h2_t0 : st2.getReg t0 = BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) := by
      rw [hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, had, show st1.getMem _ = s.getMem _ from rfl, hs_cnt,
          show st1.getReg s0 = BitVec.ofNat 64 lvl from hs0]
      change ((BitVec.ofNat 64 cnt <<< 4) + (BitVec.ofNat 64 lvl <<< 8)) + 0x4000#64 = _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    have h2_cs : CalleeSavedEq s st2 :=
      ⟨hr2.2.1, hr2.2.2.1.trans hgp.symm, hr2.2.2.2.1, hr2.2.2.2.2.1, hr2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
    have hf394 : fetch signImage st2 = some (.base (.BEQ s2 zero 0x10#13)) := fetch_sign (i := 394) hr2.1 rfl
    have hsc := blkCpBasePick_sc
    have hnat0 : (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)).toNat = 0x4000 + 256 * lvl + 16 * cnt := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnat8 : (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) + 8#64).toNat = 0x4000 + 256 * lvl + 16 * cnt + 8 := by
      rw [BitVec.toNat_add, hnat0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
    have haddr_av : accessValid (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt)) 8 = true ∧
        accessValid (BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) + 8#64) 8 = true :=
      ⟨accessValid_8_of_bounds (by rw [hnat0]; omega) (by rw [hnat0]; unfold MEMORY_BYTES; omega),
       accessValid_8_of_bounds (by rw [hnat8]; omega) (by rw [hnat8]; unfold MEMORY_BYTES; omega)⟩
    have hne_cnt_40 : BitVec.ofNat 64 (0x3500 + 8 * lvl) ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt) ∧
        BitVec.ofNat 64 (0x3500 + 8 * lvl) ≠ BitVec.ofNat 64 (0x4000 + 256 * lvl + 16 * cnt + 8) :=
      ⟨by intro h; have := congrArg BitVec.toNat h; rw [had_nat, hnat0] at this; omega,
       by intro h; have := congrArg BitVec.toNat h
          rw [had_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega⟩
    cases hl with
    | false =>
      have hhr : hr = true := by cases hr <;> [exact absurd rfl heq; rfl]
      subst hhr
      have h394 : Steps signImage st2 1 1 (st2.setPC (pcAt IDX_cpRecPickLeft)) :=
        (step_beq_taken hf394 (by rw [hr2.2.2.2.2.2.1, show st1.getReg s2 = s.getReg s2 from rfl, hs2, getReg_zero]; rfl)).of_state_eq (by rw [hr2.1]; rfl)
      set st3 := st2.setPC (pcAt IDX_cpRecPickLeft)
      have hblkL := (pathRun_sound cfgNA signImage (pcAt IDX_cpRecHash) st3 10 (pcAt IDX_cpRecPickLeft) stGpS11
        blkCpRecPickL.res blkCpRecPickL (by
          intro o ho; simp only [blkCpRecPickL.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl
          · change accessValid (st3.getReg t0 + 8#64) 8 = true; rw [show st3.getReg t0 = _ from h2_t0]; exact haddr_av.2
          · change accessValid (st3.getReg t0 + 0#64) 8 = true; rw [show st3.getReg t0 = _ from h2_t0, BitVec.add_zero]; exact haddr_av.1
          · change accessValid (st3.getReg sp + 40#64) 8 = true; rw [show st3.getReg sp = s.getReg sp from hr2.2.1]
            exact (sp_off_add (s.getReg sp) 40 hsp_lo (by omega) hsp_al (by decide)).2
          · change accessValid (st3.getReg sp + 32#64) 8 = true; rw [show st3.getReg sp = s.getReg sp from hr2.2.1]
            exact (sp_off_add (s.getReg sp) 32 hsp_lo (by omega) hsp_al (by decide)).2)).1
      rw [stGpS11_toState_eq st3 (pcAt IDX_cpRecPickLeft) rfl hr2.2.2.1 hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hblkL
      set st4 := blkCpRecPickL.res.toState st3
      have hr4 := blkCpRecPickL_regs st3
      have hm4 := blkCpRecPickL_mem st3 lvl cnt hlvl_lt hcnt_lt h2_t0
      have h4_cs : CalleeSavedEq s st4 :=
        calleeSaved_trans h2_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr4.2.1, hr4.2.2.1.trans hr2.2.2.1.symm, hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)
      have hsp32_ne : s.getReg sp + 32#64 ≠ BitVec.ofNat 64 (0x3500 + 8 * lvl) := by
        intro h; have := congrArg BitVec.toNat h
        rw [(sp_off_add _ 32 hsp_lo (by omega) hsp_al (by decide)).1, had_nat] at this; omega
      have hsp40_ne : s.getReg sp + 40#64 ≠ BitVec.ofNat 64 (0x3500 + 8 * lvl) := by
        intro h; have := congrArg BitVec.toNat h
        rw [(sp_off_add _ 40 hsp_lo (by omega) hsp_al (by decide)).1, had_nat] at this; omega
      refine ⟨st4, 1 + blkCpRecHarvPrep.res.steps + 1 + blkCpRecPickL.res.steps, le_refl _,
        Steps.of_eq (Steps.trans h383 (Steps.trans hblkP (Steps.trans h394 hblkL))) (by omega) (by omega),
        hr4.1, h4_cs, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha2),
        ?_, fun a ha35 ha40 => by
          rw [hm4.2.2 a (by intro h; subst h; rw [hnat0] at ha40; omega)
                (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)]
          exact hm2.2 a (by intro h; subst h; rw [had_nat] at ha35; omega)⟩
      have hlvl_upd := octLvl_append_update lvlNodes ⟨lvl, hlvl_lt⟩ lr s st4 hlvl hcnt_lt
        (by rw [hm4.2.2 _ hne_cnt_40.1 hne_cnt_40.2]; exact h2_cnt)
        (by rw [hm4.1, show st3.getMem _ = st2.getMem _ from rfl, show st3.getReg sp = s.getReg sp from hr2.2.1, hm2.2 _ hsp32_ne]; exact hlr_lo)
        (by rw [hm4.2.1, show st3.getMem _ = st2.getMem _ from rfl, show st3.getReg sp = s.getReg sp from hr2.2.1, hm2.2 _ hsp40_ne]; exact hlr_hi)
        (fun a h1' h2' h3' => (hm4.2.2 a h2' h3').trans (hm2.2 a h1'))
      have hfun : (fun l => if l = lvl then lvlNodes l ++ [lr] else lvlNodes l) =
          (fun l => if l = lvl then lvlNodes lvl ++ emitted else lvlNodes l) := by
        funext l; by_cases h : l = lvl <;> simp [h, emitted]
      rw [← hfun]; exact hlvl_upd
    | true =>
      have hhr : hr = false := by cases hr <;> [rfl; exact absurd rfl heq]
      subst hhr
      have h394 : Steps signImage st2 1 1 (st2.setPC (pcAt 395)) :=
        (step_beq_not_taken hf394 (by rw [hr2.2.2.2.2.2.1, show st1.getReg s2 = s.getReg s2 from rfl, hs2, getReg_zero]; decide)).of_state_eq (by rw [hr2.1]; rfl)
      set st3 := st2.setPC (pcAt 395)
      have hblkR := (pathRun_sound cfgNA signImage (pcAt IDX_cpRecHash) st3 10 (pcAt 395) stGpS11
        blkCpRecPickR.res blkCpRecPickR (by
          intro o ho; simp only [blkCpRecPickR.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · change accessValid (st3.getReg t0 + 8#64) 8 = true; rw [show st3.getReg t0 = _ from h2_t0]; exact haddr_av.2
          · change accessValid (st3.getReg t0 + 0#64) 8 = true; rw [show st3.getReg t0 = _ from h2_t0, BitVec.add_zero]; exact haddr_av.1)).1
      rw [stGpS11_toState_eq st3 (pcAt 395) rfl hr2.2.2.1 hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hblkR
      set st4 := blkCpRecPickR.res.toState st3
      have hr4 := blkCpRecPickR_regs st3
      have hm4 := blkCpRecPickR_mem st3 lvl cnt hlvl_lt hcnt_lt h2_t0
      have h4_cs : CalleeSavedEq s st4 :=
        calleeSaved_trans h2_cs (calleeSaved_trans (calleeSaved_setPC _ _)
          ⟨hr4.2.1, hr4.2.2.1.trans hr2.2.2.1.symm, hr4.2.2.2.1, hr4.2.2.2.2.1, hr4.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩)
      refine ⟨st4, 1 + blkCpRecHarvPrep.res.steps + 1 + blkCpRecPickR.res.steps, by omega,
        Steps.of_eq (Steps.trans h383 (Steps.trans hblkP (Steps.trans h394 hblkR))) (by omega) (by omega),
        hr4.1, h4_cs, hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1),
        hr4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha2),
        ?_, fun a ha35 ha40 => by
          rw [hm4.2.2 a (by intro h; subst h; rw [hnat0] at ha40; omega)
                (by intro h; subst h; simp [BitVec.toNat_ofNat] at ha40; omega)]
          exact hm2.2 a (by intro h; subst h; rw [had_nat] at ha35; omega)⟩
      have hlvl_upd := octLvl_append_update lvlNodes ⟨lvl, hlvl_lt⟩ rr s st4 hlvl hcnt_lt
        (by rw [hm4.2.2 _ hne_cnt_40.1 hne_cnt_40.2]; exact h2_cnt)
        (by rw [hm4.1]; exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha0)
        (by rw [hm4.2.1]; exact hr2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ha1)
        (fun a h1' h2' h3' => (hm4.2.2 a h2' h3').trans (hm2.2 a h1'))
      have hfun : (fun l => if l = lvl then lvlNodes l ++ [rr] else lvlNodes l) =
          (fun l => if l = lvl then lvlNodes lvl ++ emitted else lvlNodes l) := by
        funext l; by_cases h : l = lvl <;> simp [h, emitted]
      rw [← hfun]; exact hlvl_upd

/-! #### 4c. Recursive blocks & `exec_cporsTree` (`idx 284..431`) -/

private theorem blkCpRecEnter_regs (s : MachineState) :
    let st := blkCpRecEnter.res.toState s
    st.pc = pcAt IDX_procCporsTree ∧
    st.getReg sp = s.getReg sp + BitVec.ofInt 64 (-64) ∧
    st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg ra = pcAt 375 ∧
    st.getReg s0 = s.getReg a0 ∧ st.getReg s1 = s.getReg a1 ∧
    st.getReg a0 = s.getReg a0 + 0xffffffffffffffff#64 ∧
    st.getReg a1 = s.getReg a1 ∧
    st.getReg s2 = s.getReg s2 ∧ st.getReg s3 = s.getReg s3 ∧
    st.getReg s4 = s.getReg s4 ∧ st.getReg s5 = s.getReg s5 ∧
    st.getReg s6 = s.getReg s6 ∧ st.getReg s7 = s.getReg s7 ∧
    st.getReg s8 = s.getReg s8 ∧ st.getReg s9 = s.getReg s9 ∧
    st.getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpRecEnter_obl (s : MachineState)
    (h40 : accessValid (s.getReg sp + 0xffffffffffffffd8#64) 8 = true)
    (h48 : accessValid (s.getReg sp + 0xffffffffffffffd0#64) 8 = true)
    (h56 : accessValid (s.getReg sp + 0xffffffffffffffc8#64) 8 = true)
    (h64 : accessValid (s.getReg sp + 0xffffffffffffffc0#64) 8 = true) :
    ∀ o ∈ blkCpRecEnter.res.st.obl, o.holds s := by
  intro o ho; simp only [blkCpRecEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact h40
  · exact h48
  · exact h56
  · exact h64

private theorem blkCpRecEnter_mem (s : MachineState) (hsp_lo : 0xF00000 + 64 ≤ (s.getReg sp).toNat) :
    let st := blkCpRecEnter.res.toState s
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-64)) = s.getReg ra ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-56)) = s.getReg s0 ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-48)) = s.getReg s1 ∧
    st.getMem (s.getReg sp + BitVec.ofInt 64 (-40)) = s.getReg s2 ∧
    (∀ a : Word, (a.toNat < (s.getReg sp).toNat - 64 ∨ (s.getReg sp).toNat ≤ a.toNat) → st.getMem a = s.getMem a) := by
  have h64 : (s.getReg sp + BitVec.ofInt 64 (-64)).toNat = (s.getReg sp).toNat - 64 :=
    sp_add_neg_toNat _ _ 64 (toNat_ofInt_neg 64 (by omega) (by omega)) (by omega) (by omega)
  have h56 : (s.getReg sp + BitVec.ofInt 64 (-56)).toNat = (s.getReg sp).toNat - 56 :=
    sp_add_neg_toNat _ _ 56 (toNat_ofInt_neg 56 (by omega) (by omega)) (by omega) (by omega)
  have h48 : (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = (s.getReg sp).toNat - 48 :=
    sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
  have h40 : (s.getReg sp + BitVec.ofInt 64 (-40)).toNat = (s.getReg sp).toNat - 40 :=
    sp_add_neg_toNat _ _ 40 (toNat_ofInt_neg 40 (by omega) (by omega)) (by omega) (by omega)
  have h64' : (0xffffffffffffffc0#64 : Word) = BitVec.ofInt 64 (-64) := by decide
  have h56' : (0xffffffffffffffc8#64 : Word) = BitVec.ofInt 64 (-56) := by decide
  have h48' : (0xffffffffffffffd0#64 : Word) = BitVec.ofInt 64 (-48) := by decide
  have h40' : (0xffffffffffffffd8#64 : Word) = BitVec.ofInt 64 (-40) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h64, h40]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48', h64, h48]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h56', h64, h56]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h64'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h56, h40]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48', h56, h48]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h56'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h48, h40]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecEnter.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40'])]; rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkCpRecEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h40', h40]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h48', h48]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h56', h56]; omega),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h64', h64]; omega)]; rfl

private theorem blkCpRecMid_regs (s : MachineState) (t spIdx : Nat) (ht : t ≤ 16)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (t + 1)) (hs1 : s.getReg s1 = BitVec.ofNat 64 spIdx) :
    let st := blkCpRecMid.res.toState s
    st.pc = pcAt IDX_procCporsTree ∧
    st.getReg ra = pcAt 383 ∧
    st.getReg s2 = s.getReg a2 ∧
    st.getReg a0 = BitVec.ofNat 64 t ∧
    st.getReg a1 = BitVec.ofNat 64 (spIdx + 2 ^ t) ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := by
  have ha0 : s.getReg s0 + 0xffffffffffffffff#64 = BitVec.ofNat 64 t := by
    rw [hs0]; exact add_allOnes_eq t (by omega)
  refine ⟨rfl, rfl, rfl, ha0, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change s.getReg s1 + (1#64 <<< ((s.getReg s0 + 0xffffffffffffffff#64).toNat % 64)) = _
  rw [hs1, ha0]
  apply BitVec.eq_of_toNat_eq
  have htlt : t < 64 := by omega
  have h1 : (1#64 : Word).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show t < 2 ^ 64 by omega), Nat.mod_eq_of_lt htlt, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt (show 2 ^ t < 2 ^ 64 from Nat.pow_lt_pow_right (by omega) htlt)]
  simp [Nat.add_mod]

private theorem blkCpRecMid_obl (s : MachineState)
    (h40 : accessValid (s.getReg sp + 40#64) 8 = true)
    (h32 : accessValid (s.getReg sp + 32#64) 8 = true) :
    ∀ o ∈ blkCpRecMid.res.st.obl, o.holds s := by
  intro o ho; simp only [blkCpRecMid.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact h40
  · exact h32

private theorem blkCpRecMid_mem (s : MachineState) (hsp_hi : (s.getReg sp).toNat + 64 ≤ MEMORY_BYTES) :
    let st := blkCpRecMid.res.toState s
    st.getMem (s.getReg sp + 32#64) = s.getReg a0 ∧
    st.getMem (s.getReg sp + 40#64) = s.getReg a1 ∧
    (∀ a : Word, a ≠ s.getReg sp + 32#64 → a ≠ s.getReg sp + 40#64 → st.getMem a = s.getMem a) := by
  have h32 : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h40 : (s.getReg sp + 40#64).toNat = (s.getReg sp).toNat + 40 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecMid.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32, h40]; omega),
        memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecMid.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval])]; rfl
  · intro a h0 h1
    rw [Result_toState_getMem]; dsimp only [blkCpRecMid.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h1 (BitVec.eq_of_toNat_eq h)),
        memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl]; intro h; exact h0 (BitVec.eq_of_toNat_eq h))]; rfl

private theorem blkCpRecPreHash_regs (s : MachineState) :
    let st := blkCpRecPreHash.res.toState s
    st.pc = pcAt 422 ∧
    st.getReg s2 = (s.getReg s2 ||| s.getReg a2) ∧
    st.getReg .x5 = 0#64 ∧ st.getReg .x10 = 0x2000#64 ∧
    st.getReg .x11 = 64#64 ∧ st.getReg .x12 = 0x2180#64 ∧
    st.getReg sp = s.getReg sp ∧ st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s0 = s.getReg s0 ∧ st.getReg s1 = s.getReg s1 ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkCpRecPreHash_obl (s : MachineState)
    (hsp_lo : 0xF00000 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat + 64 ≤ MEMORY_BYTES)
    (h40 : accessValid (s.getReg sp + 40#64) 8 = true)
    (h32 : accessValid (s.getReg sp + 32#64) 8 = true) :
    ∀ o ∈ blkCpRecPreHash.res.st.obl, o.holds s := by
  have h32n : (s.getReg sp + 32#64).toNat = (s.getReg sp).toNat + 32 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  have h40n : (s.getReg sp + 40#64).toNat = (s.getReg sp).toNat + 40 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, MEMORY_BYTES] at *; omega
  simp only [blkCpRecPreHash.res, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Oblig.holds, Addr.eval, E.eval]
  repeat' constructor
  all_goals first
    | exact h40 | exact h32
    | (rw [show Reg.x2 = sp from rfl]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, h32n, h40n] at this; omega)

private theorem blkCpRecPreHash_mem (s : MachineState) :
    let st := blkCpRecPreHash.res.toState s
    st.getMem 0x2000#64 = (s.getReg s10 ||| 10#64) ∧
    st.getMem 0x2008#64 = (((s.getReg s1 >>> ((s.getReg s0).toNat % 64)) <<< ((16#64 : Word).toNat % 64)) ||| (s.getReg s0 + 1#64)) ∧
    st.getMem 0x2010#64 = s.getMem (s.getReg sp + 32#64) ∧
    st.getMem 0x2018#64 = s.getMem (s.getReg sp + 40#64) ∧
    st.getMem 0x2020#64 = s.getReg a0 ∧
    st.getMem 0x2028#64 = s.getReg a1 ∧
    st.getMem 0x2030#64 = 0#64 ∧
    st.getMem 0x2038#64 = 0#64 ∧
    (∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → st.getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha; rw [Result_toState_getMem]; dsimp only [blkCpRecPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega)]
    rfl

private theorem blkCpRecPostHash_regs (s : MachineState) :
    let st := blkCpRecPostHash.res.toState s
    st.pc = pcAt 431 ∧
    st.getReg a0 = s.getMem 0x2180#64 ∧
    st.getReg a1 = s.getMem 0x2188#64 ∧
    st.getReg a2 = s.getReg s2 ∧
    st.getReg ra = s.getMem (s.getReg sp) ∧
    st.getReg s0 = s.getMem (s.getReg sp + 8#64) ∧
    st.getReg s1 = s.getMem (s.getReg sp + 16#64) ∧
    st.getReg s2 = s.getMem (s.getReg sp + 24#64) ∧
    st.getReg sp = s.getReg sp + 64#64 ∧
    st.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    st.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    st.getReg s3 = s.getReg s3 ∧ st.getReg s4 = s.getReg s4 ∧
    st.getReg s5 = s.getReg s5 ∧ st.getReg s6 = s.getReg s6 ∧
    st.getReg s7 = s.getReg s7 ∧ st.getReg s8 = s.getReg s8 ∧
    st.getReg s9 = s.getReg s9 ∧ st.getReg s10 = s.getReg s10 ∧
    (∀ a : Word, st.getMem a = s.getMem a) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem blkCpRecPostHash_obl (s : MachineState)
    (h24 : accessValid (s.getReg sp + 24#64) 8 = true)
    (h16 : accessValid (s.getReg sp + 16#64) 8 = true)
    (h8 : accessValid (s.getReg sp + 8#64) 8 = true)
    (h0 : accessValid (s.getReg sp) 8 = true) :
    ∀ o ∈ blkCpRecPostHash.res.st.obl, o.holds s := by
  intro o ho; simp only [blkCpRecPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact h24
  · exact h16
  · exact h8
  · simpa [Oblig.holds, Addr.eval, E.eval] using h0

/-- Exact refinement of `procCporsTree` (`idx 284..431`) matching `W3.Spec.cpTree` for all
heights `t ≤ 16`. -/
theorem exec_cporsTree {α : Type} (pos : BitVec 43) (sk : SecretKey) (sorted : List Nat)
    (hlen : sorted.length = 9) (hbound : ∀ f ∈ sorted, f < 2 ^ 18)
    (hasc : ascStrict (sorted.map (· / 2)) = true) :
    ∀ (t : Nat) (_ht : t ≤ 16) (spIdx : Nat) (_hspIdx : spIdx + 2 ^ t ≤ 2 ^ 16)
      (_hspIdx_al : spIdx % 2 ^ t = 0)
      (lvlNodes : Nat → List (Bytes 16))
      (_hcap : ∀ l : Fin 17, (lvlNodes l.val).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) t spIdx l.val).length ≤ 16)
      (s : MachineState) (fuel : Nat) (k : Execution → α)
      (cont : (Bytes 16 × CpTab) → OracleComp HashSpec α),
      S_CP_TREE_MAX t ≤ fuel →
      s.pc = pcAt IDX_procCporsTree →
      0xF00000 + 64 * t + 48 ≤ (s.getReg sp).toNat →
      (s.getReg sp).toNat ≤ MEMORY_BYTES →
      (s.getReg sp).toNat % 8 = 0 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s10 = posW0Base pos →
      s.getReg a0 = BitVec.ofNat 64 t →
      s.getReg a1 = BitVec.ofNat 64 spIdx →
      (s.getReg ra).toNat % 2 = 0 →
      SkLoaded sk s →
      s.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * spIdx)) →
      CporsFLoaded sorted s →
      OctLvlLoaded lvlNodes s →
      (∀ (root : Bytes 16) (tab : CpTab) (s' : MachineState) (steps cyc : Nat),
        steps ≤ S_CP_TREE_MAX t →
        cyc ≤ C_CP_TREE_MAX t →
        (∀ n, tab.node (t + 1) n = root) →
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 root →
        s'.getReg a1 = hi64 root →
        s'.getReg a2 = (if subHas t spIdx (sorted.map (· / 2)) then 1#64 else 0#64) →
        CalleeSavedEq s s' →
        s'.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * (spIdx + 2 ^ t))) →
        CpChainRangeLoaded sorted tab (2 * spIdx) (2 * (spIdx + 2 ^ t)) s' →
        OctLvlLoaded (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) t spIdx l) s' →
        (∀ a : Word, OutsideCpTree (s.getReg sp).toNat (kCount sorted (2 * spIdx)) a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge cyc (cpTreeCompressions t))) <$> Riscv.execute signImage (fuel - steps) s' = cont (root, tab)) →
      k <$> Riscv.execute signImage fuel s = cpTree pos sk t spIdx >>= cont
  | 0, _, spIdx, hspIdx, _, lvlNodes, hcap, s, fuel, k, cont,
      hfuel, hpc, hsp_lo, hsp_hi, hsp_al, hgp, hs11, hs10, ha0, ha1, hra, hsk, hkp, hf, hlvl, hcont =>
    exec_cporsTree_base pos sk sorted hlen hbound hasc spIdx (by simpa using hspIdx) lvlNodes hcap
      s fuel k cont hfuel hpc (by omega) hsp_hi hsp_al hgp hs11 hs10 ha0 ha1 hra hsk hkp hf hlvl hcont
  | t + 1, ht, spIdx, hspIdx, hspIdx_al, lvlNodes, hcap, s, fuel, k, cont,
      hfuel, hpc, hsp_lo, hsp_hi, hsp_al, hgp, hs11, hs10, ha0, ha1, hra, hsk, hkp, hf, hlvl, hcont => by
    have hpow_succ : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
    have hsp_t : spIdx % 2 ^ t = 0 := by
      have hd : 2 ^ t ∣ 2 ^ (t + 1) := Nat.pow_dvd_pow 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_trans hd (Nat.dvd_of_mod_eq_zero hspIdx_al))
    have hsp_r : (spIdx + 2 ^ t) % 2 ^ t = 0 := by rw [Nat.add_mod_right]; exact hsp_t
    have hsp_sub64 : (s.getReg sp + BitVec.ofInt 64 (-64)).toNat = (s.getReg sp).toNat - 64 :=
      sp_add_neg_toNat _ _ 64 (toNat_ofInt_neg 64 (by omega) (by omega)) (by omega) (by omega)
    have hsp_sub56 : (s.getReg sp + BitVec.ofInt 64 (-56)).toNat = (s.getReg sp).toNat - 56 :=
      sp_add_neg_toNat _ _ 56 (toNat_ofInt_neg 56 (by omega) (by omega)) (by omega) (by omega)
    have hsp_sub48 : (s.getReg sp + BitVec.ofInt 64 (-48)).toNat = (s.getReg sp).toNat - 48 :=
      sp_add_neg_toNat _ _ 48 (toNat_ofInt_neg 48 (by omega) (by omega)) (by omega) (by omega)
    have hsp_sub40 : (s.getReg sp + BitVec.ofInt 64 (-40)).toNat = (s.getReg sp).toNat - 40 :=
      sp_add_neg_toNat _ _ 40 (toNat_ofInt_neg 40 (by omega) (by omega)) (by omega) (by omega)
    have hsp_av : ∀ (m : Nat), m ∈ [64, 56, 48, 40] → accessValid (s.getReg sp + BitVec.ofInt 64 (-(m : Int))) 8 = true := by
      intro m hm
      have hm_val : m = 64 ∨ m = 56 ∨ m = 48 ∨ m = 40 := by simpa using hm
      have hnat : (s.getReg sp + BitVec.ofInt 64 (-(m : Int))).toNat = (s.getReg sp).toNat - m :=
        sp_add_neg_toNat _ _ m (toNat_ofInt_neg m (by omega) (by omega)) (by omega) (by omega)
      exact accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)
    -- 1. bne a0 zero (taken) -> 366 -> blkCpRecEnter -> 284
    have hf284 : fetch signImage s = some (.base (.BNE a0 zero 0x148#13)) := fetch_sign (i := 284) hpc rfl
    have h284 : Steps signImage s 1 1 (s.setPC (pcAt IDX_cpTreeRec)) :=
      (step_bne_taken hf284 (by
        rw [ha0, getReg_zero]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega)).of_state_eq
        (by rw [hpc]; rfl)
    set st0 := s.setPC (pcAt IDX_cpTreeRec)
    have hblkEnt := (pathRun_sound cfgNA signImage (pcAt IDX_procCporsTree) st0 15 (pcAt IDX_cpTreeRec) stGpS11
      blkCpRecEnter.res blkCpRecEnter (blkCpRecEnter_obl st0
        (hsp_av 40 (by simp)) (hsp_av 48 (by simp)) (hsp_av 56 (by simp)) (hsp_av 64 (by simp)))).1
    rw [stGpS11_toState_eq st0 (pcAt IDX_cpTreeRec) rfl hgp hs11] at hblkEnt
    set st1 := blkCpRecEnter.res.toState st0
    have hr1 := blkCpRecEnter_regs st0
    have hm1 := blkCpRecEnter_mem st0 (by change 0xF00000 + 64 ≤ (s.getReg sp).toNat; omega)
    have h1_sp : st1.getReg sp = s.getReg sp + BitVec.ofInt 64 (-64) := hr1.2.1
    have h1_sp_lo : 0xF00000 + 64 * t + 48 ≤ (st1.getReg sp).toNat := by rw [h1_sp, hsp_sub64]; omega
    have h1_sp_hi : (st1.getReg sp).toNat + 64 ≤ MEMORY_BYTES := by rw [h1_sp, hsp_sub64]; omega
    have h1_sp_al : (st1.getReg sp).toNat % 8 = 0 := by rw [h1_sp, hsp_sub64]; omega
    have h1_a0 : st1.getReg a0 = BitVec.ofNat 64 t := by
      rw [hr1.2.2.2.2.2.2.2.1, show st0.getReg a0 = BitVec.ofNat 64 (t + 1) from ha0]; exact add_allOnes_eq t (by omega)
    have h1_lo_mem : ∀ a : Word, a.toNat < 0xF00000 → st1.getMem a = s.getMem a := fun a ha =>
      hm1.2.2.2.2 a (Or.inl (by change a.toNat < (s.getReg sp).toNat - 64; omega))
    have hstep01 := Steps.trans h284 hblkEnt
    let fuel1 := fuel - (1 + blkCpRecEnter.res.steps)
    rw [show fuel = fuel1 + (1 + blkCpRecEnter.res.steps) by
      dsimp only [fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega]
    rw [SignHt.map_execute_steps hstep01]
    -- 2. Left recursive call: cpTree pos sk t spIdx
    conv_rhs => unfold cpTree; simp only [bind_assoc]
    have hcapL : ∀ l : Fin 17, (lvlNodes l.val).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) t spIdx l.val).length ≤ 16 := by
      intro l; have hc := hcap l
      by_cases hlt : l.val < t + 1
      · simp only [subOctLvl, hlt, ite_true, List.length_append] at hc; omega
      · rw [subOctLvl_eq_nil_of_gt dummyCpTab _ t spIdx l.val (by omega), List.length_nil]; omega
    refine exec_cporsTree pos sk sorted hlen hbound hasc t (by omega) spIdx (by omega) hsp_t lvlNodes hcapL
      st1 fuel1 _ _ (by dsimp only [fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega)
      hr1.1 h1_sp_lo (by omega) h1_sp_al hr1.2.2.1 hr1.2.2.2.1
      (hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs10) h1_a0 (hr1.2.2.2.2.2.2.2.2.1.trans ha1)
      (by rw [hr1.2.2.2.2.1]; decide)
      ⟨(h1_lo_mem 0x20#64 (by decide)).trans hsk.1, (h1_lo_mem 0x28#64 (by decide)).trans hsk.2.1,
       (h1_lo_mem 0x30#64 (by decide)).trans hsk.2.2.1, (h1_lo_mem 0x38#64 (by decide)).trans hsk.2.2.2⟩
      ((h1_lo_mem 0x3370#64 (by decide)).trans hkp)
      (fun j => (h1_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hf j))
      (by intro l; rcases hlvl l with ⟨hle, hcnt, hel⟩; have := l.isLt
          exact ⟨hle, (h1_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans hcnt,
            fun i hi => ⟨(h1_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hel i hi).1,
                         (h1_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hel i hi).2⟩⟩) ?_
    intro lr lt st2 steps2 cyc2 hst2 hcyc2 hlt_top h2_pc h2_a0 h2_a1 h2_a2 h2_cs h2_kp h2_ch h2_lvl h2_out
    set hl := subHas t spIdx (sorted.map (· / 2))
    have h2_sp : st2.getReg sp = st1.getReg sp := h2_cs.1
    have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h2_cs.2.1.trans hr1.2.2.1
    have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
      h2_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr1.2.2.2.1
    have h2_s0 : st2.getReg s0 = BitVec.ofNat 64 (t + 1) := h2_cs.2.2.1.trans (hr1.2.2.2.2.2.1.trans ha0)
    have h2_s1 : st2.getReg s1 = BitVec.ofNat 64 spIdx := h2_cs.2.2.2.1.trans (hr1.2.2.2.2.2.2.1.trans ha1)
    have h2_s10 : st2.getReg s10 = posW0Base pos :=
      h2_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs10)
    -- 3. blkCpRecMid (375 -> 382 -> 284)
    have hblkMid := (pathRun_sound cfgNA signImage (pcAt IDX_procCporsTree) st2 15 (pcAt 375) stGpS11
      blkCpRecMid.res blkCpRecMid (blkCpRecMid_obl st2
        (by rw [h2_sp]; exact (sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).2)
        (by rw [h2_sp]; exact (sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).2))).1
    rw [stGpS11_toState_eq st2 (pcAt 375) (h2_pc.trans hr1.2.2.2.2.1) h2_gp h2_s11] at hblkMid
    set st3 := blkCpRecMid.res.toState st2
    have hr3 := blkCpRecMid_regs st2 t spIdx (by omega) h2_s0 h2_s1
    have hm3 := blkCpRecMid_mem st2 (by rw [h2_sp]; exact h1_sp_hi)
    let fuel3 := fuel1 - steps2 - blkCpRecMid.res.steps
    rw [show fuel1 - steps2 = fuel3 + blkCpRecMid.res.steps by
      dsimp only [fuel3, fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega]
    rw [SignHt.map_execute_steps hblkMid]
    have h3_lo_mem : ∀ a : Word, a.toNat < 0xF00000 → st3.getMem a = st2.getMem a := fun a ha =>
      hm3.2.2 a
        (by intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1] at this; omega)
    -- 4. Right recursive call: cpTree pos sk t (spIdx + 2 ^ t)
    let lvlL : Nat → List (Bytes 16) := fun l => lvlNodes l ++ subOctLvl lt (sorted.map (· / 2)) t spIdx l
    have hcapR : ∀ l : Fin 17, (lvlL l.val).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) t (spIdx + 2 ^ t) l.val).length ≤ 16 := by
      intro l; have hc := hcap l
      simp only [lvlL, List.length_append, subOctLvl_length_indep lt dummyCpTab _ t spIdx l.val]
      by_cases hlt : l.val < t + 1
      · simp only [subOctLvl, hlt, ite_true, List.length_append] at hc; omega
      · rw [subOctLvl_eq_nil_of_gt dummyCpTab _ t spIdx l.val (by omega),
            subOctLvl_eq_nil_of_gt dummyCpTab _ t (spIdx + 2 ^ t) l.val (by omega), List.length_nil]; omega
    have h2_out_lo : ∀ a : Word, a.toNat < 0x90 → st2.getMem a = s.getMem a := fun a ha =>
      (h2_out a ⟨Or.inl (by omega), Or.inl (by omega), by intro h; subst h; simp at ha,
                 Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩).trans (h1_lo_mem a (by omega))
    have h2_out_f : ∀ j : Fin 9, st2.getMem (BitVec.ofNat 64 (0x3380 + 8 * j.val)) = BitVec.ofNat 64 (sorted.getD j.val 0) := fun j => by
      have hnat : (BitVec.ofNat 64 (0x3380 + 8 * j.val)).toNat = 0x3380 + 8 * j.val := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := j.isLt
      rw [h2_out _ ⟨Or.inr (by omega), Or.inr (by omega), by intro h; have := congrArg BitVec.toNat h; rw [hnat] at this; simp at this; omega,
                    Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩, h1_lo_mem _ (by omega)]
      exact hf j
    refine exec_cporsTree pos sk sorted hlen hbound hasc t (by omega) (spIdx + 2 ^ t) (by omega) hsp_r lvlL hcapR
      st3 fuel3 _ _ (by dsimp only [fuel3, fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega)
      hr3.1 (by rw [hr3.2.2.2.2.2.1, h2_sp]; exact h1_sp_lo) (by rw [hr3.2.2.2.2.2.1, h2_sp]; omega)
      (by rw [hr3.2.2.2.2.2.1, h2_sp]; exact h1_sp_al)
      hr3.2.2.2.2.2.2.1 hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10) hr3.2.2.2.1 hr3.2.2.2.2.1
      (by rw [hr3.2.1]; decide)
      ⟨(h3_lo_mem 0x20#64 (by decide)).trans ((h2_out_lo 0x20#64 (by decide)).trans hsk.1),
       (h3_lo_mem 0x28#64 (by decide)).trans ((h2_out_lo 0x28#64 (by decide)).trans hsk.2.1),
       (h3_lo_mem 0x30#64 (by decide)).trans ((h2_out_lo 0x30#64 (by decide)).trans hsk.2.2.1),
       (h3_lo_mem 0x38#64 (by decide)).trans ((h2_out_lo 0x38#64 (by decide)).trans hsk.2.2.2)⟩
      ((h3_lo_mem 0x3370#64 (by decide)).trans h2_kp)
      (fun j => (h3_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (h2_out_f j))
      (by intro l; rcases h2_lvl l with ⟨hle, hcnt, hel⟩; have := l.isLt
          exact ⟨hle, (h3_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans hcnt,
            fun i hi => by
              have hi' : i < 16 := lt_of_lt_of_le hi hle
              exact ⟨(h3_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hel i hi).1,
                     (h3_lo_mem _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (hel i hi).2⟩⟩) ?_
    intro rr rt st4 steps4 cyc4 hst4 hcyc4 hrt_top h4_pc h4_a0 h4_a1 h4_a2 h4_cs h4_kp h4_ch h4_lvl h4_out
    set hr := subHas t (spIdx + 2 ^ t) (sorted.map (· / 2))
    have h4_sp : st4.getReg sp = st1.getReg sp := h4_cs.1.trans (hr3.2.2.2.2.2.1.trans h2_sp)
    have h4_gp : st4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h4_cs.2.1.trans hr3.2.2.2.2.2.2.1
    have h4_s11 : st4.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
      h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h4_s0 : st4.getReg s0 = BitVec.ofNat 64 (t + 1) := h4_cs.2.2.1.trans (hr3.2.2.2.2.2.2.2.1.trans h2_s0)
    have h4_s1 : st4.getReg s1 = BitVec.ofNat 64 spIdx := h4_cs.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.1.trans h2_s1)
    have h4_s2 : st4.getReg s2 = (if hl then 1#64 else 0#64) := h4_cs.2.2.2.2.1.trans (hr3.2.2.1.trans h2_a2)
    have h4_s10 : st4.getReg s10 = posW0Base pos :=
      h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h2_s10)
    have h4_stk : ∀ a : Word, (st1.getReg sp).toNat ≤ a.toNat → st4.getMem a = st3.getMem a := fun a ha =>
      h4_out a ⟨Or.inr (by omega), Or.inr (by omega), by intro h; subst h; simp at ha; omega,
                Or.inr (by omega), Or.inr (by omega), Or.inr (by rw [hr3.2.2.2.2.2.1, h2_sp]; exact ha)⟩
    have h4_lr : st4.getMem (st4.getReg sp + 32#64) = lo64 lr ∧ st4.getMem (st4.getReg sp + 40#64) = hi64 lr := by
      rw [h4_sp]
      have h32_ge : (st1.getReg sp).toNat ≤ (st1.getReg sp + 32#64).toNat := by
        rw [(sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1]; omega
      have h40_ge : (st1.getReg sp).toNat ≤ (st1.getReg sp + 40#64).toNat := by
        rw [(sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1]; omega
      exact ⟨(h4_stk _ h32_ge).trans (by rw [← h2_sp]; exact hm3.1.trans h2_a0),
             (h4_stk _ h40_ge).trans (by rw [← h2_sp]; exact hm3.2.1.trans h2_a1)⟩
    -- 5. steps_cpRecHarv (383 -> 402)
    let lvlR : Nat → List (Bytes 16) := fun l => lvlL l ++ subOctLvl rt (sorted.map (· / 2)) t (spIdx + 2 ^ t) l
    have hcap_cur : hl ≠ hr → (lvlR (t + 1)).length < 16 := by
      intro hne
      have hc : (lvlNodes (t + 1)).length + (subOctLvl dummyCpTab (sorted.map (· / 2)) (t + 1) spIdx (t + 1)).length ≤ 16 :=
        hcap ⟨t + 1, by omega⟩
      have hlen1 : (subOctLvl dummyCpTab (sorted.map (· / 2)) (t + 1) spIdx (t + 1)).length = 1 := by
        simp only [subOctLvl, lt_irrefl, ite_false, ite_true]
        change (if !hl && hr then _ else if hl && !hr then _ else []).length = 1
        cases hhl : hl <;> cases hhr : hr
        · exact absurd (hhl.trans hhr.symm) hne
        · rfl
        · rfl
        · exact absurd (hhl.trans hhr.symm) hne
      have hnilL := subOctLvl_eq_nil_of_gt lt (sorted.map (· / 2)) t spIdx (t + 1) (by omega)
      have hnilR := subOctLvl_eq_nil_of_gt rt (sorted.map (· / 2)) t (spIdx + 2 ^ t) (t + 1) (by omega)
      simp only [lvlR, lvlL, hnilL, hnilR, List.append_nil]
      omega
    obtain ⟨st5, n5, hn5, hstep5, h5_pc, h5_cs, h5_a0, h5_a1, h5_a2, h5_lvl, h5_mem⟩ :=
      steps_cpRecHarv (t + 1) (by omega) hl hr lr rr lvlR st4 (h4_pc.trans hr3.2.1)
        (by rw [h4_sp]; omega) (by rw [h4_sp]; exact h1_sp_hi) (by rw [h4_sp]; exact h1_sp_al)
        h4_gp h4_s11 h4_s0 h4_s2 h4_a0 h4_a1 h4_a2 h4_lr.1 h4_lr.2 h4_lvl hcap_cur
    have h5_sp : st5.getReg sp = st1.getReg sp := h5_cs.1.trans h4_sp
    have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans h4_gp
    have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE :=
      h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h4_s11
    -- 6. blkCpRecPreHash (402 -> 422)
    have hblkPH := (pathRun_sound cfgNA signImage (pcAt 422) st5 30 (pcAt IDX_cpRecHash) stGpS11
      blkCpRecPreHash.res blkCpRecPreHash (blkCpRecPreHash_obl st5
        (by rw [h5_sp]; omega) (by rw [h5_sp]; exact h1_sp_hi)
        (by rw [h5_sp]; exact (sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).2)
        (by rw [h5_sp]; exact (sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).2))).1
    rw [stGpS11_toState_eq st5 (pcAt IDX_cpRecHash) h5_pc h5_gp h5_s11] at hblkPH
    set st6 := blkCpRecPreHash.res.toState st5
    have hr6 := blkCpRecPreHash_regs st5
    have hm6 := blkCpRecPreHash_mem st5
    have hstep46 := Steps.trans hstep5 hblkPH
    let fuel6 := fuel3 - steps4 - (n5 + blkCpRecPreHash.res.steps) - 1
    rw [show fuel3 - steps4 = (fuel6 + 1) + (n5 + blkCpRecPreHash.res.steps) by
      dsimp only [fuel6, fuel3, fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega]
    rw [SignHt.map_execute_steps hstep46]
    -- 7. ECALL: hashCpNode pos (t + 2) (spIdx / 2 ^ (t + 1)) lr rr
    conv_rhs => unfold hashCpNode; simp only [bind_assoc, map_eq_bind_pure_comp, Function.comp_def, pure_bind]
    have hf422 : fetch signImage st6 = some (.base .ECALL) := fetch_sign (i := 422) hr6.1 rfl
    have hv6 : hashArgumentsValid st6 = true := by
      dsimp only [st6]; unfold hashArgumentsValid
      rw [hr6.2.2.2.1, hr6.2.2.2.2.1, hr6.2.2.2.2.2.1]; decide
    have hq6 : hashInput st6 = qCpNode (pos48 pos) (addr16 (t + 2)) (addr16 (spIdx / 2 ^ (t + 1))) lr rr := by
      have h10 : (st6.getReg .x10).toNat % 8 = 0 := by dsimp only [st6]; rw [hr6.2.2.2.1]; decide
      rw [hashInput_eq_words st6 0 hr6.2.2.2.2.1 (by decide) h10, hr6.2.2.2.1]
      have h5_lr_lo : st5.getMem (st5.getReg sp + 32#64) = lo64 lr := by
        rw [h5_sp, h5_mem _ (Or.inr (by rw [(sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1]; omega))
              (Or.inr (by rw [(sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1]; omega)), ← h4_sp]
        exact h4_lr.1
      have h5_lr_hi : st5.getMem (st5.getReg sp + 40#64) = hi64 lr := by
        rw [h5_sp, h5_mem _ (Or.inr (by rw [(sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1]; omega))
              (Or.inr (by rw [(sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1]; omega)), ← h4_sp]
        exact h4_lr.2
      have hw1_eq : (((st5.getReg s1 >>> ((st5.getReg s0).toNat % 64)) <<< ((16#64 : Word).toNat % 64)) ||| (st5.getReg s0 + 1#64)) =
          hdrW1 (addr16 (t + 2)) (addr16 (spIdx / 2 ^ (t + 1))) 0 0 := by
        rw [h5_cs.2.2.2.1.trans h4_s1, h5_cs.2.2.1.trans h4_s0]
        have hsrl : (BitVec.ofNat 64 spIdx >>> ((BitVec.ofNat 64 (t + 1)).toNat % 64)) = BitVec.ofNat 64 (spIdx / 2 ^ (t + 1)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (show t + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show t + 1 < 64 by omega),
            Nat.mod_eq_of_lt (show spIdx < 2 ^ 64 by omega)]
          rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
        have hadd : BitVec.ofNat 64 (t + 1) + 1#64 = BitVec.ofNat 64 (t + 2) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [hsrl, hadd]
        exact hdrW1_cpNode (t + 2) (spIdx / 2 ^ (t + 1)) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have hrw : st6.readWords 0x2000#64 8 =
          [ hdrW0 TAG_CP_NODE 0 (pos48 pos), hdrW1 (addr16 (t + 2)) (addr16 (spIdx / 2 ^ (t + 1))) 0 0,
            lo64 lr, hi64 lr, lo64 rr, hi64 rr, 0#64, 0#64 ] := by
        simp only [MachineState.readWords,
          show (0x2000#64 + 8 : Word) = 0x2008#64 by decide, show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
          show (0x2010#64 + 8 : Word) = 0x2018#64 by decide, show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
          show (0x2020#64 + 8 : Word) = 0x2028#64 by decide, show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
          show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
        rw [hm6.1, h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h4_s10,
            show (10#64 : Word) = TAG_CP_NODE.zeroExtend 64 by decide, posW0Base_or_tag pos TAG_CP_NODE,
            hm6.2.1, hw1_eq, hm6.2.2.1, h5_lr_lo, hm6.2.2.2.1, h5_lr_hi,
            hm6.2.2.2.2.1, h5_a0, hm6.2.2.2.2.2.1, h5_a1, hm6.2.2.2.2.2.2.1, hm6.2.2.2.2.2.2.2.1]
      rw [hrw]; exact queryOfWords_qCpNode ..
    rw [SignHt.map_execute_hash fuel6 hf422 hr6.2.2.1 hv6, hq6, blocks_qCpNode, Nat.mul_one]
    refine bind_congr fun nodeRaw => ?_
    set p := trunc128 nodeRaw
    set st7 := writeHash st6 nodeRaw
    have hwh7 := SignHt.getMem_writeHash_2180 st6 nodeRaw hr6.2.2.2.2.2.1
    -- 8. blkCpRecPostHash (423 -> 431) + ret (431 -> ra)
    have h7_sp : st7.getReg sp = st1.getReg sp := (getReg_writeHash st6 nodeRaw sp).trans (hr6.2.2.2.2.2.2.1.trans h5_sp)
    have hblkPost := (pathRun_sound cfgNA signImage (pcAt 431) st7 15 (pcAt 423) stGpS11
      blkCpRecPostHash.res blkCpRecPostHash (blkCpRecPostHash_obl st7
        (by rw [h7_sp]; exact (sp_off_add _ 24 (by omega) (by omega) h1_sp_al (by decide)).2)
        (by rw [h7_sp]; exact (sp_off_add _ 16 (by omega) (by omega) h1_sp_al (by decide)).2)
        (by rw [h7_sp]; exact (sp_off_add _ 8 (by omega) (by omega) h1_sp_al (by decide)).2)
        (by rw [h7_sp]; exact accessValid_8_of_bounds h1_sp_al (by omega)))).1
    rw [stGpS11_toState_eq st7 (pcAt 423)
      (by rw [show st7 = writeHash st6 nodeRaw from rfl, pc_writeHash, hr6.1]; rfl)
      (by rw [show st7 = writeHash st6 nodeRaw from rfl, getReg_writeHash]; exact hr6.2.2.2.2.2.2.2.1)
      (by rw [show st7 = writeHash st6 nodeRaw from rfl, getReg_writeHash]; exact hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)] at hblkPost
    set st8 := blkCpRecPostHash.res.toState st7
    have hr8 := blkCpRecPostHash_regs st7
    have h7_stk : ∀ a : Word, (st1.getReg sp).toNat ≤ a.toNat → a.toNat < (st1.getReg sp).toNat + 32 →
        st7.getMem a = st1.getMem a := by
      intro a hlo hhi
      have h32_ne : a ≠ st2.getReg sp + 32#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1] at this; omega
      have h40_ne : a ≠ st2.getReg sp + 40#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1] at this; omega
      rw [SignHt.getMem_writeHash_2180_frame st6 nodeRaw a hr6.2.2.2.2.2.1 (Or.inr (by omega)),
          hm6.2.2.2.2.2.2.2.2 a (Or.inr (by omega)),
          h5_mem a (Or.inr (by omega)) (Or.inr (by omega)),
          h4_stk a hlo, hm3.2.2 a h32_ne h40_ne,
          h2_out a ⟨Or.inr (by omega), Or.inr (by omega), by intro h; subst h; simp at hlo; omega,
                    Or.inr (by omega), Or.inr (by omega), Or.inr hlo⟩]
    have h8_ra : st8.getReg ra = s.getReg ra := by
      rw [hr8.2.2.2.2.1, h7_sp, h7_stk _ (le_refl _) (by omega), h1_sp]
      exact hm1.1
    have h8_s0 : st8.getReg s0 = s.getReg s0 := by
      have heq : st1.getReg sp + 8#64 = s.getReg sp + BitVec.ofInt 64 (-56) := by
        rw [h1_sp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp_sub64, hsp_sub56, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hr8.2.2.2.2.2.1, h7_sp, h7_stk _ (by rw [(sp_off_add _ 8 (by omega) (by omega) h1_sp_al (by decide)).1]; omega)
            (by rw [(sp_off_add _ 8 (by omega) (by omega) h1_sp_al (by decide)).1]; omega), heq]
      exact hm1.2.1
    have h8_s1 : st8.getReg s1 = s.getReg s1 := by
      have heq : st1.getReg sp + 16#64 = s.getReg sp + BitVec.ofInt 64 (-48) := by
        rw [h1_sp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp_sub64, hsp_sub48, show (16#64 : Word).toNat = 16 by decide, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hr8.2.2.2.2.2.2.1, h7_sp, h7_stk _ (by rw [(sp_off_add _ 16 (by omega) (by omega) h1_sp_al (by decide)).1]; omega)
            (by rw [(sp_off_add _ 16 (by omega) (by omega) h1_sp_al (by decide)).1]; omega), heq]
      exact hm1.2.2.1
    have h8_s2 : st8.getReg s2 = s.getReg s2 := by
      have heq : st1.getReg sp + 24#64 = s.getReg sp + BitVec.ofInt 64 (-40) := by
        rw [h1_sp]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hsp_sub64, hsp_sub40, show (24#64 : Word).toNat = 24 by decide, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hr8.2.2.2.2.2.2.2.1, h7_sp, h7_stk _ (by rw [(sp_off_add _ 24 (by omega) (by omega) h1_sp_al (by decide)).1]; omega)
            (by rw [(sp_off_add _ 24 (by omega) (by omega) h1_sp_al (by decide)).1]; omega), heq]
      exact hm1.2.2.2.1
    have h8_sp : st8.getReg sp = s.getReg sp := by
      rw [hr8.2.2.2.2.2.2.2.2.1, h7_sp, h1_sp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hsp_sub64, show (64#64 : Word).toNat = 64 by decide, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hsp_hi; omega)]; omega
    have hf431 : fetch signImage st8 = some (.base (.JALR zero ra 0#12)) := fetch_sign (i := 431) hr8.1 rfl
    have h431 : Steps signImage st8 1 1 (st8.setPC (s.getReg ra)) :=
      (step_jalr hf431).of_state_eq (by rw [setReg_zero, h8_ra, mask_even_ra _ hra])
    have hstep7E := Steps.trans hblkPost h431
    set stEnd := st8.setPC (s.getReg ra)
    let totalSteps := 1 + blkCpRecEnter.res.steps + steps2 + blkCpRecMid.res.steps + steps4 +
      n5 + blkCpRecPreHash.res.steps + 1 + blkCpRecPostHash.res.steps + 1
    let totalCyc := 1 + blkCpRecEnter.res.cycles + cyc2 + blkCpRecMid.res.cycles + cyc4 +
      n5 + blkCpRecPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkCpRecPostHash.res.cycles + 1
    rw [show fuel6 = (fuel - totalSteps) + (blkCpRecPostHash.res.steps + 1) by
      dsimp only [totalSteps, fuel6, fuel3, fuel1]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD at hfuel; omega]
    rw [SignHt.map_execute_steps hstep7E]
    have hch : (fun r : Execution => k (((((((r.charge (blkCpRecPostHash.res.cycles + 1) 0).charge
        ORACLE_QUERY_RISCV_CYCLES 1).charge (n5 + blkCpRecPreHash.res.cycles) 0).charge
        cyc4 (cpTreeCompressions t)).charge blkCpRecMid.res.cycles 0).charge
        cyc2 (cpTreeCompressions t)).charge (1 + blkCpRecEnter.res.cycles) 0)) =
        (fun r : Execution => k (r.charge totalCyc (cpTreeCompressions (t + 1)))) := by
      funext r; apply congrArg k
      cases r with | mk ex st cy co =>
      dsimp only [Execution.charge, totalCyc, cpTreeCompressions]
      exact congrArg₂ (Execution.mk ex st) (by omega) (by omega)
    rw [hch]
    have hEnd_mem_st5 : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) → (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) →
        stEnd.getMem a = st5.getMem a := fun a h1 h2 => by
      rw [show stEnd.getMem a = st8.getMem a from rfl, hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a]
      rw [SignHt.getMem_writeHash_2180_frame st6 nodeRaw a hr6.2.2.2.2.2.1 h2, hm6.2.2.2.2.2.2.2.2 a h1]
    have hEnd_cs : CalleeSavedEq s stEnd := by
      have h45_s : ∀ r, r ∈ [s3, s4, s5, s6, s7, s8, s9, s10] → st5.getReg r = s.getReg r := by
        intro r hr'; rcases by simpa using hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h5_cs.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans (hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2_cs.2.2.2.2.2.2.2.2.2.2.2.1.trans hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
        · exact h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h4_s10.trans hs10.symm)
      exact ⟨h8_sp, hr8.2.2.2.2.2.2.2.2.2.1.trans hgp.symm, h8_s0, h8_s1, h8_s2,
        hr8.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s3).trans (hr6.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s3 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s4).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s4 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s5).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s5 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s6).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s6 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s7).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s7 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s8).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s8 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s9).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s9 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans ((getReg_writeHash st6 nodeRaw s10).trans (hr6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h45_s s10 (by simp)))),
        hr8.2.2.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
    let tab : CpTab :=
      { chain := fun g h => if g < 2 * (spIdx + 2 ^ t) then lt.chain g h else rt.chain g h
        node := fun l n =>
          if l = t + 2 then p
          else if n * 2 ^ l < 2 * (spIdx + 2 ^ t) then lt.node l n else rt.node l n }
    have hEnd_a2 : stEnd.getReg a2 = (if subHas (t + 1) spIdx (sorted.map (· / 2)) then 1#64 else 0#64) := by
      rw [show stEnd.getReg a2 = st8.getReg a2 from rfl, hr8.2.2.2.1,
          show st7 = writeHash st6 nodeRaw from rfl, getReg_writeHash, hr6.2.1,
          h5_cs.2.2.2.2.1.trans h4_s2, h5_a2, subHas_succ]
      change _ = if hl || hr then 1#64 else 0#64
      cases hl <;> cases hr <;> decide
    have hEnd_kp : stEnd.getMem 0x3370#64 = BitVec.ofNat 64 (kCount sorted (2 * (spIdx + 2 ^ (t + 1)))) := by
      rw [hEnd_mem_st5 0x3370#64 (Or.inr (by decide)) (Or.inr (by decide)),
          h5_mem 0x3370#64 (Or.inl (by decide)) (Or.inl (by decide)), h4_kp,
          show 2 * (spIdx + 2 ^ t + 2 ^ t) = 2 * (spIdx + 2 ^ (t + 1)) by omega]
    have hEnd_ch : CpChainRangeLoaded sorted tab (2 * spIdx) (2 * (spIdx + 2 ^ (t + 1))) stEnd := by
      intro j hj_lo hj_hi
      have hj_lt : j.val < sorted.length := by rw [hlen]; exact j.isLt
      have haddr_lo : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val)).toNat = 0x90 + 16 * j.val := by
        unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have haddr_hi : (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_CP_CHAIN + 16 * j.val + 8)).toNat = 0x90 + 16 * j.val + 8 := by
        unfold ADDR_SIGNATURE OFF_CP_CHAIN; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hmid : (sorted.getD j.val 0) / 2 < 2 * (spIdx + 2 ^ t)
      · have hj_k : j.val < kCount sorted (2 * (spIdx + 2 ^ t)) := (kCount_aux sorted hasc _ j.val hj_lt).mpr hmid
        have hpres : ∀ a : Word, a.toNat < 0x90 + 16 * kCount sorted (2 * (spIdx + 2 ^ t)) → stEnd.getMem a = st2.getMem a := fun a ha => by
          have hk_le : kCount sorted (2 * (spIdx + 2 ^ t)) ≤ 9 := by rw [← hlen]; exact kCount_le_len sorted _
          rw [hEnd_mem_st5 a (Or.inl (by omega)) (Or.inl (by omega)),
              h5_mem a (Or.inl (by omega)) (Or.inl (by omega)),
              h4_out a ⟨Or.inl ha, Or.inl (by omega), by intro h; subst h; simp at ha; omega,
                        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
              h3_lo_mem a (by omega)]
        dsimp only [tab]; rw [if_pos hmid, hpres _ (by rw [haddr_lo]; omega), hpres _ (by rw [haddr_hi]; omega)]
        exact h2_ch j hj_lo hmid
      · have hpres : ∀ a : Word, a.toNat < 0x120 → stEnd.getMem a = st4.getMem a := fun a ha =>
          (hEnd_mem_st5 a (Or.inl (by omega)) (Or.inl (by omega))).trans (h5_mem a (Or.inl (by omega)) (Or.inl (by omega)))
        dsimp only [tab]; rw [if_neg hmid, hpres _ (by rw [haddr_lo]; omega), hpres _ (by rw [haddr_hi]; omega)]
        exact h4_ch j (by omega) (by omega)
    have hEnd_lvl : OctLvlLoaded (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) (t + 1) spIdx l) stEnd := by
      have hsp_mul : spIdx / 2 ^ t * 2 ^ (t + 1) = 2 * spIdx := by
        have hq : spIdx / 2 ^ t * 2 ^ t = spIdx := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsp_t)
        rw [Nat.pow_succ, ← Nat.mul_assoc, hq, Nat.mul_comm]
      have hfun : (fun l => if l = t + 1 then lvlR (t + 1) ++ (if !hl && hr then [lr] else if hl && !hr then [rr] else []) else lvlR l) =
          (fun l => lvlNodes l ++ subOctLvl tab (sorted.map (· / 2)) (t + 1) spIdx l) := by
        funext l
        by_cases hlt : l < t + 1
        · have hne : l ≠ t + 1 := by omega
          rw [if_neg hne]
          dsimp only [lvlR, lvlL]
          conv_rhs => unfold subOctLvl
          rw [if_pos hlt, List.append_assoc]
          apply congrArg (lvlNodes l ++ ·)
          apply congrArg₂ List.append
          · exact subOctLvl_congr lt tab _ t spIdx l hsp_t (fun l' n hl' _ hhi => by
              dsimp only [tab]; rw [if_neg (by omega), if_pos hhi])
          · exact subOctLvl_congr rt tab _ t (spIdx + 2 ^ t) l hsp_r (fun l' n hl' hlo _ => by
              dsimp only [tab]; rw [if_neg (by omega), if_neg (by omega)])
        · by_cases heq : l = t + 1
          · subst heq
            have hnilL := subOctLvl_eq_nil_of_gt lt (sorted.map (· / 2)) t spIdx (t + 1) (by omega)
            have hnilR := subOctLvl_eq_nil_of_gt rt (sorted.map (· / 2)) t (spIdx + 2 ^ t) (t + 1) (by omega)
            have hpow_pos : 0 < 2 ^ t := by positivity
            have ht_lr : tab.node (t + 1) (spIdx / 2 ^ t) = lr := by
              dsimp only [tab]; rw [if_neg (by omega), hsp_mul, if_pos (by omega)]
              exact hlt_top _
            have ht_rr : tab.node (t + 1) (spIdx / 2 ^ t + 1) = rr := by
              have hge : ¬ ((spIdx / 2 ^ t + 1) * 2 ^ (t + 1) < 2 * (spIdx + 2 ^ t)) := by
                rw [Nat.add_mul, Nat.one_mul, hsp_mul, hpow_succ]; omega
              dsimp only [tab]; rw [if_neg (by omega), if_neg hge]
              exact hrt_top _
            rw [if_pos rfl]
            dsimp only [lvlR, lvlL]
            rw [hnilL, hnilR, List.append_nil, List.append_nil]
            conv_rhs => unfold subOctLvl
            rw [if_neg (lt_irrefl _), if_pos rfl, ht_lr, ht_rr]
          · have hgt : t + 1 < l := by omega
            have hnilL := subOctLvl_eq_nil_of_gt lt (sorted.map (· / 2)) t spIdx l (by omega)
            have hnilR := subOctLvl_eq_nil_of_gt rt (sorted.map (· / 2)) t (spIdx + 2 ^ t) l (by omega)
            rw [if_neg heq]
            dsimp only [lvlR, lvlL]
            rw [hnilL, hnilR, List.append_nil, List.append_nil]
            conv_rhs => unfold subOctLvl
            rw [if_neg hlt, if_neg heq, List.append_nil]
      rw [← hfun]
      intro l; rcases h5_lvl l with ⟨hl_le, hl_cnt, hl_el⟩
      have hl_lt := l.isLt
      refine ⟨hl_le,
        (hEnd_mem_st5 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                        (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans hl_cnt,
        fun i hi => ⟨(hEnd_mem_st5 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                                     (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hl_el i hi).1,
                     (hEnd_mem_st5 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
                                     (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))).trans (hl_el i hi).2⟩⟩
    have hEnd_out : ∀ a : Word, OutsideCpTree (s.getReg sp).toNat (kCount sorted (2 * spIdx)) a → stEnd.getMem a = s.getMem a := by
      intro a ha
      rcases ha with ⟨ha_ch, ha_sc, ha_kp, ha_c35, ha_c40, ha_sp⟩
      have hk_mono : kCount sorted (2 * spIdx) ≤ kCount sorted (2 * (spIdx + 2 ^ t)) := kCount_mono sorted hasc (by omega)
      have ha_out4 : OutsideCpTree (st3.getReg sp).toNat (kCount sorted (2 * (spIdx + 2 ^ t))) a :=
        ⟨by rcases ha_ch with h | h; exact Or.inl (by omega); exact Or.inr h,
         ha_sc, ha_kp, ha_c35, ha_c40,
         by rw [hr3.2.2.2.2.2.1, h2_sp, h1_sp, hsp_sub64]; rcases ha_sp with h | h; exact Or.inl h; exact Or.inr (by omega)⟩
      have ha_ne_32 : a ≠ st2.getReg sp + 32#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 32 (by omega) (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub64] at this; omega
      have ha_ne_40 : a ≠ st2.getReg sp + 40#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [h2_sp, (sp_off_add _ 40 (by omega) (by omega) h1_sp_al (by decide)).1, h1_sp, hsp_sub64] at this; omega
      have ha_out2 : OutsideCpTree (st1.getReg sp).toNat (kCount sorted (2 * spIdx)) a :=
        ⟨ha_ch, ha_sc, ha_kp, ha_c35, ha_c40,
         by rw [h1_sp, hsp_sub64]; rcases ha_sp with h | h; exact Or.inl h; exact Or.inr (by omega)⟩
      rw [hEnd_mem_st5 a (by omega) (by omega),
          h5_mem a ha_c35 ha_c40,
          h4_out a ha_out4, hm3.2.2 a ha_ne_32 ha_ne_40, h2_out a ha_out2,
          hm1.2.2.2.2 a (by change a.toNat < (s.getReg sp).toNat - 64 ∨ (s.getReg sp).toNat ≤ a.toNat
                            rcases ha_sp with h | h; exact Or.inl (by omega); exact Or.inr h)]
      rfl
    exact hcont p tab stEnd totalSteps totalCyc
      (by dsimp only [totalSteps]; unfold S_CP_TREE_MAX S_CP_REC_OVERHEAD; omega)
      (by dsimp only [totalCyc]; unfold C_CP_TREE_MAX C_CP_REC_OVERHEAD; have hsc := blkCpBasePick_sc; omega)
      (fun _ => by simp [tab]) rfl
      (by rw [show stEnd.getReg a0 = st8.getReg a0 from rfl, hr8.2.1]; exact hwh7.1.trans (lo64_trunc128 nodeRaw).symm)
      (by rw [show stEnd.getReg a1 = st8.getReg a1 from rfl, hr8.2.2.1]; exact hwh7.2.1.trans (hi64_trunc128 nodeRaw).symm)
      hEnd_a2 hEnd_cs hEnd_kp hEnd_ch hEnd_lvl hEnd_out

/-! ### 5. Top-level CPORS driver: `steps_octCntZero`, `steps_octEmit`, `steps_octPad`, `exec_signCpors` (`idx 177..213`) -/

end ShrincsGolfCandidate.W3.Ref.SignCpors
