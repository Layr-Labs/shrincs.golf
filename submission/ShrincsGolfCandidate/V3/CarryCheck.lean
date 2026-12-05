import ShrincsGolfCandidate.V3.CarryScan

namespace ShrincsGolfCandidate.V3.CarryScan

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv
open ShrincsGolfCandidate.R2a.Digits

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def Side.accept : Side → Word | .sign => 0x1c80 | .verify => 0x1a08
def Side.reject : Side → Word | .sign => 0x1c70 | .verify => 0x1c8c
def Side.jump : Side → Word | .sign => 0x2174 | .verify => 0x1d48

private abbrev slice (side : Side) := (side.image.code.drop ((side.stop.toNat-0x1000)/4)).take 22
private def checkEntry (l : Fin 4) := RvCommon.pin SymState.init .x28 (BitVec.ofNat 64 (lastAddr l))

shrincs_block signGuard0 := symRunAux {} (slice .sign) Side.sign.stop 22 (checkEntry 0)
shrincs_block signGuard1 := symRunAux {} (slice .sign) Side.sign.stop 22 (checkEntry 1)
shrincs_block signGuard2 := symRunAux {} (slice .sign) Side.sign.stop 22 (checkEntry 2)
shrincs_block signGuard3 := symRunAux {} (slice .sign) Side.sign.stop 22 (checkEntry 3)
shrincs_block verifyGuard0 := symRunAux {} (slice .verify) Side.verify.stop 22 (checkEntry 0)
shrincs_block verifyGuard1 := symRunAux {} (slice .verify) Side.verify.stop 22 (checkEntry 1)
shrincs_block verifyGuard2 := symRunAux {} (slice .verify) Side.verify.stop 22 (checkEntry 2)
shrincs_block verifyGuard3 := symRunAux {} (slice .verify) Side.verify.stop 22 (checkEntry 3)

def guardResult : Side → Fin 4 → Result
  | .sign => ![signGuard0.res, signGuard1.res, signGuard2.res, signGuard3.res]
  | .verify => ![verifyGuard0.res, verifyGuard1.res, verifyGuard2.res, verifyGuard3.res]

private theorem guardChecked (side : Side) (l : Fin 4) :
    symRunAux {} (slice side) side.stop 22 (checkEntry l) = some (guardResult side l) := by
  cases side <;> fin_cases l
  · exact signGuard0
  · exact signGuard1
  · exact signGuard2
  · exact signGuard3
  · exact verifyGuard0
  · exact verifyGuard1
  · exact verifyGuard2
  · exact verifyGuard3

private def flag (v : Bool) : Word := if v then 1 else 0
private theorem flagAnd (b c : Bool) : (flag b &&& flag c) = flag (b && c) := by cases b <;> cases c <;> rfl
private theorem flagNeg (b : Bool) : flag b ^^^ 1 = flag (!b) := by cases b <;> rfl
private theorem xorFlag (a b : Word) : (a ^^^ b).ult 1 = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, beq_iff_eq, show (1 : Word).toNat = 1 by decide, Nat.lt_one_iff,
    show (a ^^^ b).toNat = 0 ↔ (a ^^^ b) = 0#64 from BitVec.toNat_inj (x := a ^^^ b) (y := 0#64), BitVec.xor_eq_zero_iff]

private def pword (s : MachineState) : Word := s.getReg .x6 * s.getMem 0x10050 + s.getReg .x17
private def last (s : MachineState) : Word := s.getReg .x25 - s.getReg .x29
private def structural (s : MachineState) : Word :=
  (((flag ((s.getReg .x17).ult (s.getMem 0x10050)) &&& flag ((pword s).ult (s.getMem 0x10058))) &&&
     (flag ((s.getReg .x25).ult (s.getReg .x29)) ^^^ 1)) &&& flag ((last s).ult (s.getReg .x19)))

private def passWord (side : Side) (s : MachineState) : Word :=
  match side with
  | .verify => structural s
  | .sign => structural s &&& flag (((pword s) ^^^ (s.getMem 0x10060)).ult 1)

def accepts (side : Side) (l : Fin 4) (lo hi : Word) (target : Nat) : Bool :=
  match side with
  | .verify => wotsValidC l lo hi
  | .sign => wotsAcceptC l lo hi target

structure Params (l : Fin 4) (s : MachineState) : Prop where
  radix : s.getReg .x19 = BitVec.ofNat 64 (htW l)
  targetSum : s.getReg .x25 = BitVec.ofNat 64 (htTargetSum l)
  quotientRadix : s.getMem 0x10050 = BitVec.ofNat 64 (htR l)
  payloadLimit : s.getMem 0x10058 = BitVec.ofNat 64 (2^htP l)

private theorem pword_eq {s : MachineState} {l : Fin 4} {lo hi : Word}
    (h : Prefix l lo hi s) (p : Params l s) : pword s = BitVec.ofNat 64 (payloadC l lo hi) := by
  have word (r : Reg) (n : Nat) (eq : (s.getReg r).toNat = n) : s.getReg r = BitVec.ofNat 64 n :=
    (BitVec.ofNat_toNat 64 _).symm.trans (congrArg (BitVec.ofNat 64) eq)
  simp only [pword, p.quotientRadix, word _ _ h.high, word _ _ h.low, BitVec.ofNat_mul_ofNat,
    BitVec.ofNat_add_ofNat, payloadC, Nat.add_comm, Nat.mul_comm]

private theorem structural_eq {s : MachineState} {l : Fin 4} {lo hi : Word}
    (h : Prefix l lo hi s) (p : Params l s) : structural s = flag (wotsValidC l lo hi) := by
  have hr : htR l < 2^64 := by fin_cases l <;> decide
  have hp : 2^htP l < 2^64 := by fin_cases l <;> decide
  have hv : htTargetSum l < 2^64 := by fin_cases l <;> decide
  have hw : htW l < 2^64 := by fin_cases l <;> decide
  have hs := V3.Digits.prefixWordBound l lo hi
  simp only [structural, flagAnd, flagNeg, pword_eq h p, p.quotientRadix, p.payloadLimit, p.targetSum,
    p.radix, h.sum, BitVec.ult_eq_decide, h.low, word_toNat_of_lt _ hr, word_toNat_of_lt _ hp,
    word_toNat_of_lt _ hv, word_toNat_of_lt _ hw, word_toNat_of_lt _ hs, word_toNat_of_lt _ (V3.Digits.payloadWordBound l lo hi)]
  by_cases le : carryPrefix l lo hi ≤ htTargetSum l
  · have sub : (last s).toNat = htTargetSum l - carryPrefix l lo hi := by
      unfold last
      rw [p.targetSum, h.sum, BitVec.ofNat_sub_ofNat_of_le _ _ hs le, word_toNat_of_lt _ ((Nat.sub_le _ _).trans_lt hv)]
    simp [wotsValidC, le, Nat.not_lt_of_ge le, sub]
  · have gt := Nat.lt_of_not_ge le
    simp [wotsValidC, le, gt]

private theorem pass_eq {s : MachineState} {l : Fin 4} {lo hi : Word} (h : Prefix l lo hi s)
    (p : Params l s) (side : Side) :
    passWord side s = flag (accepts side l lo hi (s.getMem 0x10060).toNat) := by
  cases side
  · have eq : ((pword s) == s.getMem 0x10060) = decide (payloadC l lo hi = (s.getMem 0x10060).toNat) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, pword_eq h p, word_toNat_of_lt _ (V3.Digits.payloadWordBound l lo hi)]
    simp only [passWord, structural_eq h p, xorFlag, eq, flagAnd, accepts, wotsAcceptC]
  · exact structural_eq h p

def guardWrites (side : Side) (l : Fin 4) (a : Nat) : Prop :=
  a = lastAddr l ∨ (side = .verify ∧ a = 0x10060)

private instance (side : Side) (l : Fin 4) : DecidablePred (guardWrites side l) :=
  fun a => by unfold guardWrites; infer_instance

theorem guard (side : Side) (l : Fin 4) (lo hi : Word) (s : MachineState)
    (pc : s.pc = side.stop) (h : Prefix l lo hi s) (p : Params l s) :
    let r := guardResult side l
    let t := r.toState s
    let accept := accepts side l lo hi (s.getMem 0x10060).toNat
    Steps side.image s r.steps r.cycles t ∧ r.steps ≤ 21 ∧ r.cycles ≤ 26 ∧
      t.pc = (if accept then side.jump else side.reject) ∧ Frame s t (guardWrites side l) ∧
      (∀ reg ∈ keepRegs, t.getReg reg = s.getReg reg) ∧
      (side = .verify → t.getMem 0x10060 = BitVec.ofNat 64 (payloadC l lo hi)) ∧
      (accept = true → ∀ i : Fin (htL l), MemWord t (0x2320 + 8*i.val)
        (BitVec.ofNat 64 (extractDigitC l lo hi i))) := by
  dsimp only
  let r := guardResult side l
  let t := r.toState s
  have he := RvCommon.pin_entry (RvCommon.init_entry s pc) h.position
  have hb : r.obligs s := by cases side <;> fin_cases l <;> trivial
  have hc : CodeAt side.image side.stop (slice side) := by
    refine ⟨?_, ?_, ?_, List.take_prefix _ _⟩
    · cases side <;> decide
    · cases side <;> decide
    · have hlen : (slice side).length ≤ 22 := List.length_take_le _ _
      have small : side.stop.toNat ≤ 10000 := by cases side <;> decide
      omega
  have steps : Steps side.image s r.steps r.cycles t :=
    (he ▸ (symRunAux_sound {} side.image s _ _ _ _ _ (guardChecked side l) hc ((Oblig.all_iff s _).mp hb)).1)
  have frame : Frame s t (guardWrites side l) := by
    apply Frame.of_constant_writes
    cases side <;> fin_cases l <;> decide +kernel
  have pcr : t.pc = if passWord side s == 0 then side.reject else side.jump := by
    cases side <;> fin_cases l <;> rfl
  refine ⟨steps, ?_, ?_, ?_, frame, ?_, ?_, ?_⟩
  · cases side <;> fin_cases l <;> decide
  · cases side <;> fin_cases l <;> decide
  · rw [pcr, pass_eq h p]
    cases accepts side l lo hi (s.getMem 0x10060).toNat <;> rfl
  · intro reg mem
    cases side <;> fin_cases l <;> cases reg <;> first | rfl | (simp [keepRegs] at mem)
  · rintro rfl
    have e : t.getMem 0x10060 = pword s := by fin_cases l <;> rfl
    exact e.trans (pword_eq h p)
  · intro ha i
    have valid : wotsValidC l lo hi = true := by
      cases side with
      | sign => exact (Bool.and_eq_true_iff.mp ha).1
      | verify => exact ha
    have v := valid
    simp only [wotsValidC, Bool.and_eq_true, decide_eq_true_eq] at v
    have sl := v.1.2
    have hi' := i.isLt
    by_cases early : i.val < htL l-1
    · rw [extractDigitC, if_pos early]
      have word := h.digits ⟨i.val, early⟩
      have bound := htL_le_23 l
      exact (frame _ (by omega) (by simp only [guardWrites,lastAddr]; omega)).trans word
    · have idx : i.val = htL l-1 := by omega
      rw [extractDigitC, if_neg early, idx]
      have e : MemWord t (lastAddr l) (last s) := by cases side <;> fin_cases l <;> rfl
      have sub : last s = BitVec.ofNat 64 (htTargetSum l - carryPrefix l lo hi) := by
        unfold last
        rw [p.targetSum, h.sum, BitVec.ofNat_sub_ofNat_of_le _ _ (V3.Digits.prefixWordBound l lo hi) sl]
      exact e.trans sub

shrincs_block signAccepted := pathRun {} Images.signImage Side.sign.accept 2 Side.sign.jump SymState.init
shrincs_block verifyAccepted := pathRun {} Images.verifyImage Side.verify.accept 2 Side.verify.jump SymState.init

theorem jumpSteps (side : Side) (s : MachineState) (pc : s.pc = side.jump) :
    Steps side.image s 1 1 (s.setPC side.accept) := by
  cases side
  · have eq : signAccepted.res.toState s = s.setPC Side.sign.accept := by
      apply MachineState.ext' <;> try rfl
      funext reg; cases reg <;> rfl
    exact eq ▸ RvCommon.path_steps signAccepted trivial (RvCommon.init_entry s pc)
  · have eq : verifyAccepted.res.toState s = s.setPC Side.verify.accept := by
      apply MachineState.ext' <;> try rfl
      funext reg; cases reg <;> rfl
    exact eq ▸ RvCommon.path_steps verifyAccepted trivial (RvCommon.init_entry s pc)

end ShrincsGolfCandidate.V3.CarryScan
