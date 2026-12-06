import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers
import ShrincsGolfCandidate.F139_2846.Machine.RvPath
import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

abbrev stack : Word := VerifyStart.stack
abbrev localStack : Word := 0xfdedf0#64
abbrev digest : Word := 0xfdeec8#64
abbrev rankBase : Word := 0xfdedf8#64
abbrev frames : List (Nat × Nat) := [(0xfdedf0, 0xfdee80), (0xfdeec8, 0xfdef28)]

def startState : SymState :=
  { SymState.init with regs := (RegFile.init.set .x2 (.c stack)).set .x10 (.c digest) }

shrincs_block setupBlock := pathRun {} verifyImage 0x1c2c#64 150 verify_pc_decode_hmsg startState
shrincs_block restoreBlock := symRun {} verify_block_1d30 0x1d30#64 14

theorem setup_start (s : MachineState) (hp : s.pc = verify_pc_decode_hmsg)
    (hsp : s.getReg .x2 = stack) (ha : s.getReg .x10 = digest) :
    startState.toState s verify_pc_decode_hmsg = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm | exact ha.symm

theorem setup_steps (s : MachineState) (hp : s.pc = verify_pc_decode_hmsg)
    (hsp : s.getReg .x2 = stack) (ha : s.getReg .x10 = digest) :
    Steps verifyImage s setupBlock.res.steps setupBlock.res.cycles (setupBlock.res.toState s) := by
  have h := (pathRun_sound {} verifyImage 0x1c2c#64 s 150 verify_pc_decode_hmsg startState
    setupBlock.res setupBlock (by simp [setupBlock.res])).1
  rwa [setup_start s hp hsp ha] at h

theorem setup_frame (s : MachineState) : MemEqOutside frames s (setupBlock.res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hkv a ha he
  have h : setupBlock.res.st.mem.all (fun kv =>
      kv.1.base.isNone &&
        decide ((0xfdedf0 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0xfdee80) ∨
                (0xfdeec8 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0xfdef28))) = true := rfl
  have ht := List.all_eq_true.mp h kv hkv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have he' : a = kv.1.off := by
    have hn := Option.isNone_iff_eq_none.mp ht.1
    simpa [Addr.eval, hn] using he
  rw [he'] at ha
  have h₁ := ha (0xfdedf0, 0xfdee80) (by simp [frames])
  have h₂ := ha (0xfdeec8, 0xfdef28) (by simp [frames])
  omega

theorem setup_registers (s : MachineState) :
    let t := setupBlock.res.toState s
    t.pc = 0x1c2c#64 ∧ t.getReg .x2 = localStack ∧
    t.getReg .x11 = s.getMem 0x1188#64 ∧ t.getReg .x12 = 0#64 ∧
    t.getReg .x13 = digest + 24#64 ∧ t.getReg .x14 = digest + 12#64 ∧
    t.getReg .x15 = digest + 36#64 ∧ t.getReg .x16 = 12#64 ∧
    t.getReg .x17 = 0xfdf084#64 ∧ t.getReg .x5 = rankBase ∧
    t.getReg .x6 = 11#64 ∧ t.getReg .x7 = 170#64 ∧
    t.getReg .x28 = 0xfdf150#64 ∧ t.getReg .x10 = 34#64 ∧
    t.getReg .x30 = 5#64 := by
  repeat' constructor

theorem restore_steps (s : MachineState) (ra : Word)
    (hp : s.pc = 0x1d30#64) (hs : s.getReg .x2 = localStack)
    (hr : s.getReg .x1 = ra) (hal : ra &&& (~~~1#64) = ra) :
    let t := restoreBlock.res.toState s
    Steps verifyImage s 13 13 t ∧ t.pc = ra ∧ t.getReg .x2 = stack ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ho : restoreBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, restoreBlock.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hs]
  refine ⟨symRun_sound restoreBlock codeAt_verify_block_1d30 s hp ho, ?_, ?_, fun _ => rfl⟩
  · simpa [restoreBlock.res, E.eval, BinOp.eval, hr] using hal
  · change s.getReg .x2 + 144#64 = stack
    rw [hs]
    rfl

def rank (w2 w3 : Nat) (r : Nat) : Nat :=
  if r = 0 then w2 % 470
  else if r < 5 then (w2 / 470 / 240 ^ (r - 1)) % 240
  else if r = 5 then (w3 / 240 ^ 5) % 2353
  else if r < 11 then (w3 / 240 ^ (r - 6)) % 240
  else (w2 / 470 / 240 ^ 4) % 689

theorem rank_lt (w2 w3 r : Nat) : rank w2 w3 r < 2353 := by
  by_cases h0 : r = 0
  · simpa [rank, h0] using
      (Nat.mod_lt w2 (by decide : 0 < 470)).trans_le (by decide : 470 ≤ 2353)
  by_cases h4 : r < 5
  · simpa [rank, h0, h4] using
      (Nat.mod_lt (w2 / 470 / 240 ^ (r - 1)) (by decide : 0 < 240)).trans_le (by decide : 240 ≤ 2353)
  by_cases h5 : r = 5
  · rw [rank, if_neg h0, if_neg h4, if_pos h5]
    exact Nat.mod_lt _ (by decide)
  by_cases h11 : r < 11
  · simpa [rank, h0, h4, h5, h11] using
      (Nat.mod_lt (w3 / 240 ^ (r - 6)) (by decide : 0 < 240)).trans_le (by decide : 240 ≤ 2353)
  · simpa only [rank, h0, h4, h5, h11, ↓reduceIte] using
      (Nat.mod_lt (w2 / 470 / 240 ^ 4) (by decide : 0 < 689)).trans_le (by decide : 689 ≤ 2353)

def rankAt (s : MachineState) (r : Nat) : BitVec 32 :=
  extractWord32 (s.getMem (rankBase + BitVec.ofNat 64 (8 * (r / 2)))) (r % 2)

private theorem divWord (x : Word) (d : Nat) (hd : 0 < d) (hb : d < 2 ^ 64) :
    rv64_divu x (BitVec.ofNat 64 d) = BitVec.ofNat 64 (x.toNat / d) := by
  have he := bv_ofNat_toNat_of_lt hb
  apply BitVec.eq_of_toNat_eq
  rw [rv64_divu_toNat _ _ (by rw [he]; omega), he,
    bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)]

private theorem remWord (x : Word) (d : Nat) (hd : 0 < d) (hb : d < 2 ^ 64) :
    rv64_remu x (BitVec.ofNat 64 d) = BitVec.ofNat 64 (x.toNat % d) := by
  have he := bv_ofNat_toNat_of_lt hb
  apply BitVec.eq_of_toNat_eq
  rw [rv64_remu_toNat _ _ (by rw [he]; omega), he,
    bv_ofNat_toNat_of_lt ((Nat.mod_lt _ hd).trans hb)]

open private extract_replace from ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

theorem sign_extend_small (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  have hn32 : (BitVec.ofNat 32 n).toNat = n := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide, hn32]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, if_false, Nat.add_zero,
    BitVec.toNat_setWidth, hn32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]

private theorem truncWord (n : Nat) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

/-- Each multiply-subtract in the machine computes the ordinary remainder.
    The product is bounded by the dividend, so no limb is lost in RV64. -/
private theorem rem_from_div (x : Word) (d : Nat) (hd : 0 < d) (hd64 : d < 2 ^ 64) :
    x - rv64_divu x (BitVec.ofNat 64 d) * BitVec.ofNat 64 d = BitVec.ofNat 64 (x.toNat % d) := by
  have hdw := bv_ofNat_toNat_of_lt hd64
  have hdiv : rv64_divu x (BitVec.ofNat 64 d) = BitVec.ofNat 64 (x.toNat / d) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_divu_toNat _ _ (by rw [hdw]; omega), hdw,
      bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)]
  have he := Nat.div_add_mod x.toNat d
  rw [Nat.mul_comm d] at he
  have hp : x.toNat / d * d ≤ x.toNat := by omega
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  rw [hdiv, ← BitVec.ofNat_mul]
  conv_lhs => lhs; rw [← hx]
  rw [bv_ofNat_sub hp x.isLt, show x.toNat - x.toNat / d * d = x.toNat % d by omega]

theorem setup_rank (s : MachineState) (r : Fin 12) :
    rankAt (setupBlock.res.toState s) r.val =
      BitVec.ofNat 32 (rank (s.getMem 0x1190#64).toNat (s.getMem 0x1198#64).toNat r.val) := by
  have h2 := (s.getMem (0x1190#64 : Word)).isLt
  have h3 := (s.getMem (0x1198#64 : Word)).isLt
  fin_cases r <;>
    simp (config := {decide := true}) [rankAt, rank, Result.toState_getMem, setupBlock.res,
      memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge,
      extract_replace _ _ 0 0 (by decide) (by decide),
      extract_replace _ _ 0 1 (by decide) (by decide),
      extract_replace _ _ 1 0 (by decide) (by decide),
      extract_replace _ _ 1 1 (by decide) (by decide)] <;>
    simp (disch := omega) only [
      rem_from_div _ 470 (by decide) (by decide),
      rem_from_div _ 240 (by decide) (by decide),
      remWord _ 2353 (by decide) (by decide), remWord _ 689 (by decide) (by decide)] <;>
    simp (disch := omega) only [
      divWord _ 470 (by decide) (by decide), divWord _ 240 (by decide) (by decide),
      BitVec.truncate, truncWord, bv_ofNat_toNat_of_lt] <;>
    first | rfl | (congr 1; omega)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
