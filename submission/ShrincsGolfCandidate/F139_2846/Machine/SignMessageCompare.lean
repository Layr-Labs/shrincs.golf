import ShrincsGolfCandidate.F139_2846.Machine.SignMessageTrial

namespace ShrincsGolfCandidate.F139_2846.Machine.SignMessageCompare

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignMessageTrial

set_option maxRecDepth 8000

abbrev targetAddr : Word := 0xfff6b0#64

structure Targets (s : MachineState) (t₀ t₁ : Fin BGS_T_MSG) : Prop where
  address : s.getReg .x22 = targetAddr
  radix : s.getReg .x18 = BitVec.ofNat 64 BGS_T_MSG
  low : s.getWord32 targetAddr = BitVec.ofNat 32 t₀.val
  high : s.getWord32 (targetAddr + 4#64) = BitVec.ofNat 32 t₁.val

theorem Targets.of_frame {s t : MachineState} {t₀ t₁ : Fin BGS_T_MSG} (h : Targets s t₀ t₁)
    (hr : RegsPreserved clobbers s t) (hm : MemEqOutside ranges s t) : Targets t t₀ t₁ := by
  refine ⟨(hr _ (by decide)).trans h.address, (hr _ (by decide)).trans h.radix, ?_, ?_⟩
  · have hh := hm targetAddr (by decide)
    simpa only [MachineState.getWord32, show alignToDword targetAddr = targetAddr from rfl, hh] using h.low
  · have hh := hm targetAddr (by decide)
    simpa only [MachineState.getWord32, show alignToDword (targetAddr + 4#64) = targetAddr from rfl, hh] using h.high

shrincs_block validBranch := symRun {} sign_block_1174 0x1174#64 2
private def comparePrefix := sign_block_1178.take 6
private def compareSuffix := (sign_block_1178.drop 7).take 1

shrincs_block compareBlock := symRun {} comparePrefix 0x1178#64 7
shrincs_block compareBranch := symRun {} compareSuffix 0x1194#64 2

private theorem targetOffset (w : Word) :
    (w >>> 34) &&& 4#64 = if w.toNat / 2 ^ 36 % 2 = 0 then 0#64 else 4#64 := by
  have he : (w >>> 34) &&& 4#64 = ((w >>> 36) &&& 1#64) <<< 2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmask4 : (4#64).getLsbD i = decide (i = 2) := by interval_cases i <;> decide
    have hmask1 (j : Nat) (hj : j < 64) : (1#64).getLsbD j = decide (j = 0) := by
      interval_cases j <;> decide
    by_cases h : i = 2
    · subst i
      simp
    · have hsub : i - 2 < 64 := by omega
      by_cases hlt : i < 2
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hmask4, h, hlt]
      · have hn : i - 2 ≠ 0 := by omega
        simp [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          hmask4, hmask1 _ hsub, h, hn]
  have hb : (w >>> 36 &&& 1#64).toNat = w.toNat / 2 ^ 36 % 2 := by
    have hb := bv_and_mask_toNat (w >>> 36) 1 (by decide)
    change (w >>> 36 &&& 1#64).toNat = (w >>> 36).toNat % 2 at hb
    simpa only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hb
  rw [he]
  have hw : w.toNat / 2 ^ 36 % 2 < 2 := Nat.mod_lt _ (by decide)
  split <;> rename_i hh
  · have hz : (w >>> 36 &&& 1#64) = 0#64 := BitVec.eq_of_toNat_eq (hb.trans hh)
    rw [hz]; rfl
  · have ho : (w >>> 36 &&& 1#64) = 1#64 := BitVec.eq_of_toNat_eq (by change _ = 1; omega)
    rw [ho]; rfl

private theorem signExtend_target (d : Nat) (hd : d < BGS_T_MSG) :
    (BitVec.ofNat 32 d).signExtend 64 = BitVec.ofNat 64 d := by
  have h32 : d < 2 ^ 32 := by unfold BGS_T_MSG at hd; omega
  have h64 : d < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 32 d).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
    unfold BGS_T_MSG at hd
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, if_false, Nat.add_zero,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]

private theorem payloadWord (w : Word) :
    (wordResult .remu ((w >>> 37).truncate 32) (BitVec.ofNat 32 BGS_T_MSG)).signExtend 64 =
      BitVec.ofNat 64 (w.toNat / 2 ^ 37 % BGS_T_MSG) := by
  have hlt : w.toNat / 2 ^ 37 < 2 ^ 32 := by have := w.isLt; omega
  have hw : ((w >>> 37).truncate 32).toNat = w.toNat / 2 ^ 37 := by
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    omega
  have hrem : wordResult .remu ((w >>> 37).truncate 32) (BitVec.ofNat 32 BGS_T_MSG) =
      BitVec.ofNat 32 (w.toNat / 2 ^ 37 % BGS_T_MSG) := by
    apply BitVec.eq_of_toNat_eq
    rw [wordResult, if_neg (by decide), BitVec.toNat_umod, hw, BitVec.toNat_ofNat]
    change w.toNat / 2 ^ 37 % BGS_T_MSG = _
    have hl : w.toNat / 2 ^ 37 % BGS_T_MSG < BGS_T_MSG := Nat.mod_lt _ (by decide)
    change w.toNat / 2 ^ 37 % BGS_T_MSG = (w.toNat / 2 ^ 37 % BGS_T_MSG) % 2 ^ 32
    exact (Nat.mod_eq_of_lt (lt_trans hl (by decide : BGS_T_MSG < 2 ^ 32))).symm
  rw [hrem, signExtend_target _ (Nat.mod_lt _ (by decide))]

private theorem comparePc (a : BitVec 256) (t₀ t₁ : Fin BGS_T_MSG)
    {s : MachineState} (ht : Targets s t₀ t₁) :
    (if BitVec.ofNat 64 (hmsgPayload a) =
      (s.getWord32 (targetAddr + (if (a.extractLsb' 0 64).toNat / 2 ^ 36 % 2 = 0
        then 0#64 else 4#64))).signExtend 64 then (0x11a4#64 : Word) else 0x1198#64) =
      (if hmsgPayload a = hmsgTarget t₀ t₁ (a.extractLsb' 0 64).toNat
        then 0x11a4#64 else 0x1198#64) := by
  have hcast (d : Fin BGS_T_MSG) :
      BitVec.ofNat 64 (hmsgPayload a) = BitVec.ofNat 64 d.val ↔ hmsgPayload a = d.val := by
    have hd := d.isLt
    have hr : hmsgPayload a < BGS_T_MSG := Nat.mod_lt _ (by decide)
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold BGS_T_MSG at hr; omega : hmsgPayload a < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold BGS_T_MSG at hd; omega : d.val < 2 ^ 64)] using hh
    · intro he; rw [he]
  unfold hmsgTarget
  split
  · simp only [BitVec.add_zero, ht.low, signExtend_target _ t₀.isLt, hcast]
  · simp only [ht.high, signExtend_target _ t₁.isLt, hcast]

private theorem finishCompare (s : MachineState) (a : BitVec 256) (t₀ t₁ : Fin BGS_T_MSG)
    (hp : s.pc = 0x1178#64) (hptr : s.getReg .x8 = 0x1180#64)
    (ha : AnswerAt s a) (ht : Targets s t₀ t₁) :
    ∃ t, Steps signImage s 8 11 t ∧
      t.pc = (if hmsgPayload a = hmsgTarget t₀ t₁ (a.extractLsb' 0 64).toNat
        then 0x11a4#64 else 0x1198#64) ∧
      RegsPreserved [.x10, .x11] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  let u := compareBlock.res.toState s
  let w := a.extractLsb' 0 64
  have hload : s.getMem (s.getReg .x8) = w := by rw [hptr]; exact ha.1
  have ho : compareBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, compareBlock.res, Oblig.all, Oblig.holds,
      E.eval, Addr.eval, hptr]
  have hprefix : CodeAt signImage 0x1178#64 comparePrefix :=
    Base.CodeAt.sub codeAt_sign_block_1178 0 6 (by decide)
  have hsteps := symRun_sound compareBlock hprefix s hp ho
  have huPc : u.pc = 0x1190#64 := rfl
  have huA : u.getReg .x10 = targetAddr + (if w.toNat / 2 ^ 36 % 2 = 0 then 0#64 else 4#64) := by
    change s.getReg .x22 + ((s.getMem (s.getReg .x8) >>> 34) &&& 4#64) = _
    rw [hload, ht.address, targetOffset]
  have huP : u.getReg .x11 = BitVec.ofNat 64 (hmsgPayload a) := by
    change (wordResult .remu ((s.getMem (s.getReg .x8) >>> 37).truncate 32)
      ((s.getReg .x18).truncate 32)).signExtend 64 = _
    rw [hload, ht.radix]
    exact payloadWord w
  have hf : fetch signImage u = some (.base (.LW .x10 .x10 0#12)) :=
    (Base.CodeAt.fetch_at codeAt_sign_block_1178 6 _ rfl u huPc).trans rfl
  have hvalid : accessValid (u.getReg .x10) 4 = true := by
    rw [huA]; split <;> decide
  let v := (u.setReg .x10 ((u.getWord32 (u.getReg .x10)).signExtend 64)).setPC 0x1194#64
  have hOrd : ordinaryStep u (.base (.LW .x10 .x10 0#12)) = some v := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hvalid, execInstrBr, huPc, v, signExtend12]
  have hlw : Steps signImage u 1 1 v := Steps.step hf hOrd (Steps.refl _)
  have hcode : CodeAt signImage 0x1194#64 compareSuffix :=
    CodeAt.sub codeAt_sign_block_1178 7 1 (by decide)
  have hobl : compareBranch.res.obligs v := by simp [Result.obligs, compareBranch.res, Oblig.all]
  let t := compareBranch.res.toState v
  have hbeq := symRun_sound compareBranch hcode v rfl hobl
  refine ⟨t, (hsteps.trans hlw).trans hbeq, ?_, ?_, fun _ => rfl⟩
  · have hvA : v.getReg .x10 =
        (s.getWord32 (targetAddr + (if w.toNat / 2 ^ 36 % 2 = 0 then 0#64 else 4#64))).signExtend 64 := by
      change (u.getWord32 (u.getReg .x10)).signExtend 64 = _
      rw [huA]
      rfl
    have hvP : v.getReg .x11 = BitVec.ofNat 64 (hmsgPayload a) := huP
    simp only [t, compareBranch.res, Result.toState, SymState.toState, E.eval, CmpOp.eval,
      beq_iff_eq, hvA, hvP]
    exact comparePc a t₀ t₁ ht
  · have hru : RegsPreserved [.x10, .x11] s u :=
      SymState.regsPreserved (st := compareBlock.res.st) rfl s _
    have hrv : RegsPreserved [.x10, .x11] u v :=
      (setReg_regsPreserved (clob := [.x10, .x11]) (by decide) u _).trans
        (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hrt : RegsPreserved [.x10, .x11] v t :=
      SymState.regsPreserved (st := compareBranch.res.st) rfl v _
    exact (hru.trans hrv (fun _ h => h) (fun _ h => h)).trans hrt (fun _ h => h) (fun _ h => h)

structure Compared (s t : MachineState) (salt : Salt) (t₀ t₁ : Fin BGS_T_MSG)
    (a : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = (if hmsgAcceptFor t₀ t₁ a then 0x11a4#64 else 0x1198#64)
  answer : AnswerAt t a
  saltLow : t.getReg .x25 = saltLo salt
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside ranges s t
  cycles : cost.cycles ≤ 190
  blocks : cost.blocks = 1
  calls : cost.calls = 1

/-- Complete one folded-salt trial including the target comparison. -/
theorem round (s : MachineState) (sk : SecretKey) (msg : Message) (base : Salt) (i : Nat)
    (t₀ t₁ : Fin BGS_T_MSG) (hp : s.pc = 0x1150#64) (h : Trial s sk msg base i)
    (hptr : s.getReg .x8 = 0x1180#64) (htar : Targets s t₀ t₁) :
    SimRun signImage s (qQuery (reqHMsgFolded (foldSalt base i) msg)) 58
      (Compared s · (foldSalt base i) t₀ t₁ · ·) := by
  refine (checked s sk msg base i hp h).then_steps_var (M := 9) ?_
  intro t a c hc _
  let u := validBranch.res.toState t
  have ho : validBranch.res.obligs t := by simp [Result.obligs, validBranch.res, Oblig.all]
  have hstep := symRun_sound validBranch codeAt_sign_block_1174 t hc.pc ho
  have hpc : u.pc = if hmsgValid a then 0x1178#64 else 0x1198#64 := by
    simp only [u, validBranch.res, Result.toState, SymState.toState, E.eval, CmpOp.eval,
      beq_iff_eq, hc.valid]
    cases hval : hmsgValid a <;> rfl
  have huReg : ∀ r, u.getReg r = t.getReg r := by
    intro r; cases r <;> rfl
  have huMem (addr : Word) : u.getMem addr = t.getMem addr := rfl
  have huClob : RegsPreserved clobbers s u := fun r hr => (huReg r).trans (hc.regs r hr)
  have haEq : hmsgAcceptFor t₀ t₁ a = (hmsgValid a &&
      decide (hmsgPayload a = hmsgTarget t₀ t₁ (a.extractLsb' 0 64).toNat)) := rfl
  by_cases hv : hmsgValid a = true
  · rw [if_pos hv] at hpc
    obtain ⟨v, hst, hvPc, hvReg, hvMem⟩ := finishCompare u a t₀ t₁ hpc
      ((huClob _ (by decide)).trans hptr) hc.answer (htar.of_frame huClob hc.mem)
    refine ⟨9, 12, v, le_rfl, hstep.trans hst, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [haEq, hv, Bool.true_and, decide_eq_true_eq] using hvPc
    · simpa only [AnswerAt, hvMem, huMem] using hc.answer
    · exact (hvReg _ (by decide)).trans ((huReg _).trans hc.saltLow)
    · exact huClob.trans hvReg (fun _ hr => hr) (fun _ hh => reg_mem_of_subset (by decide) hh)
    · exact fun p hj => (hvMem p).trans (hc.mem p hj)
    · simp only [ExecCost.add]; have := hc.cycles; omega
    · simpa only [ExecCost.add, Nat.add_zero] using hc.blocks
    · simpa only [ExecCost.add, Nat.add_zero] using hc.calls
  · rw [if_neg hv] at hpc
    refine ⟨1, 1, u, by decide, hstep, ⟨?_, hc.answer, (huReg _).trans hc.saltLow, huClob, hc.mem, ?_, ?_, ?_⟩⟩
    · simpa only [haEq, Bool.eq_false_iff.mpr hv,
        Bool.false_and, Bool.false_eq_true, if_false] using hpc
    · simp only [ExecCost.add]; have := hc.cycles; omega
    · simpa only [ExecCost.add, Nat.add_zero] using hc.blocks
    · simpa only [ExecCost.add, Nat.add_zero] using hc.calls

end ShrincsGolfCandidate.F139_2846.Machine.SignMessageCompare
