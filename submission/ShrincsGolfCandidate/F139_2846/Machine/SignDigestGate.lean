import ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank (RankLimit)

set_option maxRecDepth 8000

shrincs_block payloadLimit := symRun {} sign_block_1438 0x1438#64 4
shrincs_block payloadTarget := symRun {} sign_block_1444 0x1444#64 3

structure PayloadLimit (s : MachineState) (p : Word) (l : Fin 4) (target : Nat) : Prop where
  address : s.getReg .x9 = p
  valid : accessValid p 8 = true
  limit : (s.getMem p).toNat = htKt l * htT l
  divisor : s.getReg .x24 = BitVec.ofNat 64 (htT l)
  targetWord : s.getReg .x15 = BitVec.ofNat 64 target

private theorem target_compare (s : MachineState) (l : Fin 4) (a : BitVec 256) (target : Nat)
    (hp : s.pc = 0x1444#64) (hx : s.getReg .x10 = a.extractLsb' 128 64)
    (hd : s.getReg .x24 = BitVec.ofNat 64 (htT l)) (ht : s.getReg .x15 = BitVec.ofNat 64 target)
    (htarget : target < htT l) :
    ∃ t, Steps signImage s 2 5 t ∧
      t.pc = (if wotsPayload l a = target then 0x1458#64 else 0x144c#64) ∧
      RegsPreserved [.x10, .x11] s t ∧ t.mem = s.mem := by
  let t := payloadTarget.res.toState s
  have ho : payloadTarget.res.obligs s := by simp [Result.obligs, payloadTarget.res, Oblig.all]
  have h64 : htT l < 2 ^ 64 := by fin_cases l <;> decide
  have hdiv : rv64_remu (a.extractLsb' 128 64) (BitVec.ofNat 64 (htT l)) =
      BitVec.ofNat 64 (wotsPayload l a) := by
    apply BitVec.eq_of_toNat_eq
    have hpos := htT_pos l
    have hlt : wotsPayload l a < 2 ^ 64 := (wotsPayload_lt l a).trans h64
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt h64]; exact hpos.ne'),
      bv_ofNat_toNat_of_lt hlt, bv_ofNat_toNat_of_lt h64]
    rfl
  have he : BitVec.ofNat 64 (wotsPayload l a) = BitVec.ofNat 64 target ↔ wotsPayload l a = target := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt ((wotsPayload_lt l a).trans h64), bv_ofNat_toNat_of_lt (htarget.trans h64)] at hh
    · intro he; rw [he]
  refine ⟨t, symRun_sound payloadTarget codeAt_sign_block_1444 s hp ho, ?_,
    SymState.regsPreserved (st := payloadTarget.res.st) rfl s _, rfl⟩
  simp only [t, payloadTarget.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval,
    beq_iff_eq, hx, hd, ht, hdiv, he]

private theorem payload (s : MachineState) (p : Word) (l : Fin 4) (a : BitVec 256) (target : Nat)
    (hp : s.pc = 0x1438#64) (hptr : s.getReg .x8 = 0x1180#64)
    (ha : AnswerAt s a) (hl : PayloadLimit s p l target) (htarget : target < htT l) :
    ∃ k cyc t, k ≤ 5 ∧ cyc ≤ 8 ∧ Steps signImage s k cyc t ∧
      t.pc = (if (a.extractLsb' 128 64).toNat < htKt l * htT l ∧ wotsPayload l a = target
        then 0x1458#64 else 0x144c#64) ∧ RegsPreserved [.x10, .x11] s t ∧ t.mem = s.mem := by
  let u := payloadLimit.res.toState s
  have ho : payloadLimit.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, payloadLimit.res, Oblig.all, Oblig.holds, E.eval,
      Addr.eval, hptr, hl.address, hl.valid]
  have hsu := symRun_sound payloadLimit codeAt_sign_block_1438 s hp ho
  have huReg : RegsPreserved [.x10, .x11] s u :=
    SymState.regsPreserved (st := payloadLimit.res.st) rfl s _
  have hx : u.getReg .x10 = a.extractLsb' 128 64 := by
    change s.getMem (s.getReg .x8 + 16#64) = _
    rw [hptr]
    exact ha.2.2.1
  have huPc : u.pc = if (a.extractLsb' 128 64).toNat < htKt l * htT l
      then 0x1444#64 else 0x144c#64 := by
    simp only [u, payloadLimit.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval,
      hptr, hl.address, show (0x1180#64 : Word) + 16#64 = 0x1190#64 from rfl,
      ha.2.2.1, bv_ult_eq, hl.limit]
    split <;> simp_all
  by_cases hv : (a.extractLsb' 128 64).toNat < htKt l * htT l
  · rw [if_pos hv] at huPc
    obtain ⟨t, hut, htPc, htReg, htMem⟩ := target_compare u l a target huPc hx hl.divisor hl.targetWord htarget
    exact ⟨5, 8, t, le_rfl, le_rfl, hsu.trans hut, by simpa only [hv, true_and] using htPc,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), htMem⟩
  · rw [if_neg hv] at huPc
    exact ⟨3, 3, u, by decide, by decide, hsu, by simpa only [hv, false_and, if_false] using huPc, huReg, rfl⟩

/-- Dispatch to acceptance exactly when the rank, payload limit and residue
    all satisfy the specification predicate. -/
theorem gate (s : MachineState) (rankTable payloadTable : Word) (l : Fin 4) (a : BitVec 256)
    (target : Nat) (hp : s.pc = 0x141c#64) (hptr : s.getReg .x8 = 0x1180#64)
    (ha : AnswerAt s a) (hr : RankLimit s rankTable l)
    (hl : PayloadLimit s payloadTable l target) (htarget : target < htT l) :
    ∃ k cyc t, k ≤ 12 ∧ cyc ≤ 15 ∧ Steps signImage s k cyc t ∧
      t.pc = (if wotsAcceptAns l a target then 0x1458#64 else 0x144c#64) ∧
      RegsPreserved [.x10, .x11] s t ∧ t.mem = s.mem := by
  obtain ⟨k, u, hk, hsu, huPc, huReg, huMem⟩ := SignDigestRank.rank s rankTable l a hp hptr ha hr
  by_cases hv : lo128 a < htKr l * layerCount l
  · rw [if_pos hv] at huPc
    have ha' : AnswerAt u a := by simpa only [AnswerAt, MachineState.getMem, huMem] using ha
    have hl' : PayloadLimit u payloadTable l target :=
      ⟨(huReg _ (by decide)).trans hl.address, hl.valid,
        by simpa only [MachineState.getMem, huMem] using hl.limit,
        (huReg _ (by decide)).trans hl.divisor, (huReg _ (by decide)).trans hl.targetWord⟩
    obtain ⟨j, c, t, hj, hc, hut, htPc, htReg, htMem⟩ :=
      payload u payloadTable l a target huPc ((huReg _ (by decide)).trans hptr) ha' hl' htarget
    refine ⟨k + j, k + c, t, by omega, by omega, hsu.trans hut, ?_,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), htMem.trans huMem⟩
    simpa [wotsAcceptAns, wotsValidAns, hv, Bool.and_eq_true] using htPc
  · rw [if_neg hv] at huPc
    refine ⟨k, k, u, by omega, by omega, hsu, ?_, huReg, huMem⟩
    simpa [wotsAcceptAns, wotsValidAns, hv] using huPc

end ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate
