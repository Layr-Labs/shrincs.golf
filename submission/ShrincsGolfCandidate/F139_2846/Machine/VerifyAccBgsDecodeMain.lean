import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeLoop
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

abbrev callerClobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15,
  .x16, .x17, .x28, .x29, .x30, .x31]

private theorem u_word (w : Word) :
    (w <<< 12 >>> 59) = BitVec.ofNat 64 (w.toNat / 2 ^ 47 % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem entry_pos (s : MachineState) :
    (setupBlock.res.toState s).getMem digest =
      BitVec.ofNat 64 ((s.getMem 0x1180#64).toNat % BGS_POS) := by
  change s.getMem 0x1180#64 <<< 27 >>> 27 = _
  apply BitVec.eq_of_toNat_eq
  rw [bv_shl_shr_toNat _ _ (by decide), bv_ofNat_toNat_of_lt
    ((Nat.mod_lt _ (by decide : 0 < BGS_POS)).trans (by decide))]


open private extract_replace from ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory

private theorem byte_low32 (w : Word) (j : Fin 4) :
    extractByte w j.val = (extractWord32 w 0).extractLsb' (8 * j.val) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hj := j.isLt
  rw [extractByte_getLsbD]
  simp [extractWord32, hb, show 8 * j.val + b < 32 by omega, Nat.mul_comm j.val]

private theorem byte_slice (w : Word) (j : Nat) :
    extractByte w j = w.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [extractByte_getLsbD, BitVec.getLsbD_extractLsb']
  simp [hb, Nat.mul_comm j]

private theorem entry_u (s : MachineState) (j : Fin 4) :
    (setupBlock.res.toState s).getByte (digest + BitVec.ofNat 64 (8 + j.val)) =
      (BitVec.ofNat 64 ((s.getMem 0x1188#64).toNat / 2 ^ 47 % 32)).extractLsb' (8 * j.val) 8 := by
  let x := s.getMem 0x1188#64 <<< 12 >>> 59
  have he (k : Fin 4) (x old : Word) :
      extractByte (replaceWord32 old 0 (x.truncate 32)) k.val = x.extractLsb' (8 * k.val) 8 := by
    rw [byte_low32, extract_replace _ _ 0 0 (by decide) (by decide), if_pos rfl,
      ← show extractWord32 x 0 = x.truncate 32 by simp [extractWord32], ← byte_low32, byte_slice]
  rw [← u_word]
  have h (k : Fin 4) :
      (setupBlock.res.toState s).getByte (digest + BitVec.ofNat 64 (8 + k.val)) =
      extractByte (replaceWord32 (s.getMem 0xfdeed0#64) 0 (x.truncate 32)) k.val := by
    fin_cases k <;> rfl
  rw [h]
  exact he j _ _

private theorem entry_cursor (s : MachineState) (a : BitVec 256) (ha : AnswerAt s a)
    (hr : RodataAt verifyImage s) :
    Cursor (setupBlock.res.toState s) (a.extractLsb' 0 64) (a.extractLsb' 64 64)
      (a.extractLsb' 128 64) (a.extractLsb' 192 64) 0 := by
  obtain ⟨_, h1, h2, h3⟩ := ha
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, rfl, ?_, ?_⟩
  · change s.getMem 0x1188#64 <<< 12 >>> 59 =
      BitVec.ofNat 64 (bgsOwner (decodeHMsg a) ⟨0, by decide⟩).addr
    rw [bgsOwner_zero, initOwner_addr, h1]
    exact u_word _
  · exact h1
  · intro j
    rw [setup_rank s j, h2, h3]
  · intro i hi
    rw [← hr i hi, dataBase_verify]
    apply (setup_frame s).getByte (by simp [frames])
    intro rg hrg
    have hi' : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hi
    have hv : (BitVec.ofNat 64 (0xfdef90 + i)).toNat = 0xfdef90 + i :=
      bv_ofNat_toNat_of_lt (by omega)
    rw [hv]
    simp only [frames, List.mem_cons, List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl <;> right <;> omega

private theorem restore_frame (s v : MachineState)
    (hs : v.getReg .x2 = localStack)
    (hr : RegsPreserved roundClobbers (setupBlock.res.toState s) v)
    (hm : MemEqOutside outputFrame (setupBlock.res.toState s) v)
    (hsp : s.getReg .x2 = stack) :
    RegsPreserved callerClobbers s (restoreBlock.res.toState v) := by
  have saved (a : Word) (ha : a.toNat < 0xfdeed0) :
      v.getMem a = (setupBlock.res.toState s).getMem a :=
    hm a (by intro rg hrg; simp only [outputFrame, List.mem_singleton] at hrg; subst rg; exact Or.inl ha)
  have he₁ : v.getReg .x1 = s.getReg .x1 := hr .x1 (by decide)
  have he₃ : v.getReg .x3 = s.getReg .x3 := hr .x3 (by decide)
  have he₄ : v.getReg .x4 = s.getReg .x4 := hr .x4 (by decide)
  have he₂₇ : v.getReg .x27 = s.getReg .x27 := hr .x27 (by decide)
  intro reg hreg
  cases reg <;> simp [callerClobbers] at hreg
  all_goals first
    | rfl
    | exact he₁
    | exact he₃
    | exact he₄
    | exact he₂₇
    | (change v.getReg .x2 + 144#64 = s.getReg .x2; rw [hs, hsp]; rfl)
    | (simp only [Result.toState_getReg, restoreBlock.res, RegFile.get, E.eval, BinOp.eval, hs]
       simp (disch := decide) only [saved]
       rfl)

/-- The decoder reads the four HASH answer words and fills the HMsg object
in the verifier caller's frame. The bound includes all rank scans and return. -/
theorem decode_hmsg_spec (s : MachineState) (a : BitVec 256)
    (hp : s.pc = verify_pc_decode_hmsg) (hsp : s.getReg .x2 = stack)
    (hd : s.getReg .x10 = digest) (hAnswer : AnswerAt s a)
    (hdata : RodataAt verifyImage s) (hra : s.getReg .x1 &&& (~~~1#64) = s.getReg .x1) :
    ∃ t n c, Steps verifyImage s n c t ∧ c ≤ 4800 ∧ t.pc = s.getReg .x1 ∧
      At t (decodeHMsg a) ∧ RegsPreserved callerClobbers s t ∧ MemEqOutside frames s t := by
  let u := setupBlock.res.toState s
  have hsetup : Steps verifyImage s setupBlock.res.steps setupBlock.res.cycles u :=
    setup_steps s hp hsp hd
  have hinit := entry_cursor s a hAnswer hdata
  obtain ⟨v, n, c, hv, hc, hpc, hregs, hmem, hrows, hbytes⟩ :=
    rounds u (a.extractLsb' 0 64) (a.extractLsb' 64 64)
      (a.extractLsb' 128 64) (a.extractLsb' 192 64) 0 12 rfl rfl (fun _ => hinit)
  have hs : v.getReg .x2 = localStack := hregs .x2 (by decide)
  have hret : v.getReg .x1 = s.getReg .x1 := hregs .x1 (by decide)
  let t := restoreBlock.res.toState v
  obtain ⟨hfinal, htpc, _, hfinalMem⟩ := restore_steps v (s.getReg .x1) hpc hs hret hra
  have hcycleBound : setupBlock.res.cycles + 325 * 12 + 13 ≤ 4800 := by decide
  have hget (x : Word) : t.getMem x = v.getMem x := hfinalMem x
  have hbyte (x : Word) : t.getByte x = v.getByte x := by simp only [MachineState.getByte, hget]
  refine ⟨t, setupBlock.res.steps + n + 13, setupBlock.res.cycles + c + 13,
    (hsetup.trans hv).trans hfinal, by omega, htpc, ?_, restore_frame s v hs hregs hmem hsp, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hget, hmem digest (by simp [outputFrame]), entry_pos, hAnswer.1]
      rfl
    · intro j
      rw [hbyte, hbytes _ (fun r _ => ?_), entry_u, hAnswer.2.1]
      · rfl
      · refine ⟨?_, ?_, ?_⟩
        · fin_cases j <;> fin_cases r <;> decide
        · fin_cases j <;> fin_cases r <;> decide
        · intro k hk he
          have hr : r.val < 12 := r.isLt
          have hj : j.val < 4 := j.isLt
          have hw : width (shape r.val) ≤ 5 := by fin_cases r <;> decide
          have hh := congrArg BitVec.toNat he
          rw [VerifyAccBgsDecodeDigitLoop.addr_nat _ _ hr (by omega)] at hh
          unfold digest at hh
          rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hh
          omega
    · intro r
      have hh := hrows r (Nat.zero_le _)
      exact ⟨(hbyte _).trans hh.owner, (hbyte _).trans hh.leaf,
        fun j hj => (hbyte _).trans (hh.values j hj)⟩
  · intro x hx
    rw [hget, hmem x, setup_frame s x hx]
    intro rg hrg
    simp only [outputFrame, List.mem_singleton] at hrg
    subst rg
    have h := hx (0xfdeec8, 0xfdef28) (by simp [frames])
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeMain
