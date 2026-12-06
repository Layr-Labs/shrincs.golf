import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsGuard
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLevel
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsRounds

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain (stack)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsGuard
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLevel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def levelQueries (d : HMsgDecoded) (r : Fin 12) : Nat → Nat
  | 0 => 0
  | n + 1 => levelCount d r n + levelQueries d r n

def roundQueries (d : HMsgDecoded) (r : Fin 12) : Nat :=
  guardCount d r + 1 + levelQueries d r (depth r)

def roundSum (d : HMsgDecoded) : Nat → Nat
  | 0 => 0
  | n + 1 => if h : n < 12 then roundQueries d ⟨n, h⟩ + roundSum d n else 0

private theorem climb_run (s : MachineState) (d : HMsgDecoded) (sig : Sig) (r : Fin 12)
    (n : Nat) (cur : NodeC) (hn : n ≤ depth r) (hs : Saved s)
    (hf : LevelRegs s d r n (leaf d r / 2 ^ (depth r - n)) cur)
    (hd : At s d) (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) :
    SimRun verifyImage s (climb d sig r n cur) (1050 * n)
      (fun t a c => Saved t ∧ LevelRegs t d r 0 (leaf d r / 2 ^ depth r) a ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 400 * n + 173 * levelQueries d r n ∧
        c.blocks = levelQueries d r n ∧ c.calls = levelQueries d r n) := by
  induction n generalizing s cur with
  | zero =>
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hs, by simpa using hf, MemEqOutside.refl _ _, Nat.zero_le _, rfl, rfl⟩
  | succ n ih =>
    let idx := leaf d r / 2 ^ (depth r - (n + 1))
    have hdepth : depth r ≤ 4 := by fin_cases r <;> decide
    let k : Fin 4 := ⟨n, by omega⟩
    have hidx : idx < 16 := (Nat.div_le_self ..).trans_lt (leaf_lt d r)
    have h := level_run s d sig r k idx cur hidx (by change n < depth r; omega) hs hf hd hw hr
    have hq : levelProgram d sig r k.val idx cur =
        VerifyBgsRound.level (tree d) r.val (owner d r) (leaf d r) n
          (digit d r n) (edgeNode sig r n) cur (depth r - (n + 1)) := rfl
    rw [hq] at h
    have hp : idx / 2 = leaf d r / 2 ^ (depth r - n) := by
      have hsub : depth r - (n + 1) + 1 = depth r - n := by omega
      simp only [idx, Nat.div_div_eq_div_mul, ← pow_succ, hsub]
    have hrun := h.bind (m₂ := 1050 * n) (ideal₂ := climb d sig r n) (by
      rintro u a c ⟨huS, huL, huM, _, _, _⟩ _
      rw [hp] at huL
      exact ih u a (by omega) huS huL (digest_frame hd (body_frame huM))
        (hw.of_frame huM (by decide)) (rodata_frame huM (by decide) (by decide) hr))
    refine hrun.conseq (by omega) ?_
    rintro t a c ⟨u, b, c₁, c₂, ⟨_, _, huM, hcy, hb, hc⟩, _,
      ⟨htS, htL, htM, htCy, htB, htC⟩, _, rfl⟩ _
    change c₁.cycles ≤ 400 + 173 * levelCount d r n at hcy
    change c₁.blocks = levelCount d r n at hb
    change c₁.calls = levelCount d r n at hc
    exact ⟨htS, htL, huM.trans htM, by simp only [levelQueries, ExecCost.add]; omega,
      by simp [levelQueries, ExecCost.add, hb, htB], by simp [levelQueries, ExecCost.add, hc, htC]⟩

private def finishState : SymState := seed [(.x2, stack)]
shrincs_block finish := symRunAux {} verify_block_2198 0x2198#64 5 finishState

structure RoundEnd (s : MachineState) (n : Nat) (cur : NodeC) : Prop where
  pc : s.pc = if n = 0 then 0x21a8#64 else 0x1df0#64
  count : s.getReg .x19 = lo n
  size : s.getReg .x15 = 24#64
  sigBase : s.getReg .x17 = 0x2000#64
  cur0 : s.getReg .x27 = (chainSlot cur).1
  cur1 : s.getReg .x23 = (chainSlot cur).2.1
  cur2 : s.getReg .x24 = (chainSlot cur).2.2

private theorem finish_round (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (idx : Nat) (cur : NodeC)
    (hs : Saved s) (h : LevelRegs s d r 0 idx cur) :
    ∃ t, Steps verifyImage s 4 4 t ∧ Saved t ∧ RoundEnd t r.val cur ∧
      MemEqOutside bodyRanges s t := by
  have he : finishState.toState s 0x2198#64 = s := by
    refine MachineState.ext' ?_ rfl rfl h.pc.symm rfl rfl rfl rfl
    funext j
    cases j <;> first | rfl | exact hs.sp.symm
  have hstep := (symRunAux_sound {} verifyImage s verify_block_2198 0x2198#64 5 finishState
    finish.res finish codeAt_verify_block_2198 (by simp [finish.res])).1
  rw [he] at hstep
  let t := finish.res.toState s
  have hm : MemEqOutside bodyRanges s t := fun _ _ => rfl
  refine ⟨t, hstep, hs.of_frame hm rfl, ⟨?_, h.roundSlot, rfl, rfl, h.cur0, h.cur1, h.cur2⟩, hm⟩
  change (if s.getMem (stack + 32#64) != 0#64 then 0x1df0#64 else 0x21a8#64) = _
  rw [h.roundSlot]
  fin_cases r <;> rfl

theorem round_run (s : MachineState) (d : HMsgDecoded) (sig : Sig) (r : Fin 12) (cur : NodeC)
    (hs : Saved s) (hf : Cursor s r cur) (hd : At s d)
    (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) :
    SimRun verifyImage s (roundProgram d sig r cur) 5000
      (fun t a c => Saved t ∧ RoundEnd t r.val a ∧ MemEqOutside bodyRanges s t ∧
        c.cycles ≤ 2200 + 173 * roundQueries d r ∧
        c.blocks = roundQueries d r ∧ c.calls = roundQueries d r) := by
  have hdepth : depth r ≤ 4 := by fin_cases r <;> decide
  let tail := fun g => VerifyBgsRound.leaf (tree d) r.val (owner d r) (leaf d r) g cur >>=
    climb d sig r (depth r)
  have h₁ := guard s d sig r cur hs hf hd hw hr
  have h := h₁.bind (ideal₂ := tail) (m₂ := 95 + 1050 * depth r) (by
    rintro t g c ⟨htPc, htS, htL, htG, htM, _, _, _⟩ _
    have hl := leaf_run t d r g cur htPc htS htL (digest_frame hd (body_frame htM)) htG
    apply hl.bind (m₂ := 1050 * depth r) (ideal₂ := climb d sig r (depth r))
    rintro u a c' ⟨huS, huL, huM, _, _, _⟩ _
    have hm := htM.trans huM
    have huL' : LevelRegs u d r (depth r) (leaf d r / 2 ^ (depth r - depth r)) a := by
      simpa using huL
    exact climb_run u d sig r _ a le_rfl huS huL' (digest_frame hd (body_frame hm))
      (hw.of_frame hm (by decide)) (rodata_frame hm (by decide) (by decide) hr))
  let Post := fun t a (c : ExecCost) =>
    Saved t ∧ RoundEnd t r.val a ∧ MemEqOutside bodyRanges s t ∧
      c.cycles ≤ 2200 + 173 * roundQueries d r ∧
      c.blocks = roundQueries d r ∧ c.calls = roundQueries d r
  refine (h.then_steps_var (M := 4) (Q := Post) ?_).conseq (by omega) ?_
  · rintro t a c ⟨u, g, c₁, _, ⟨_, _, _, _, hm₁, hcy₁, hb₁, hc₁⟩, _,
      ⟨v, x, c₂, c₃, ⟨_, _, hm₂, hcy₂, hb₂, hc₂⟩, _,
        ⟨htS, htL, hm₃, hcy₃, hb₃, hc₃⟩, _, rfl⟩, _, rfl⟩ _
    obtain ⟨z, hstep, hzS, hzR, hzM⟩ := finish_round t d r _ a htS htL
    refine ⟨4, 4, z, le_rfl, hstep, hzS, hzR, (hm₁.trans hm₂).trans (hm₃.trans hzM), ?_, ?_, ?_⟩ <;>
      simp only [ExecCost.add, roundQueries] <;> omega
  · exact fun _ _ _ hp _ => hp

private theorem rounds_count (d : HMsgDecoded) (sig : Sig) (h : Hash) (n : Nat) (hn : n ≤ 12) (cur : NodeC) :
    qBlocks h (rounds d sig n cur) = roundSum d n := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 12 := by omega
    simp only [rounds, roundSum, dif_pos hn', qBlocks_bind, ih (hn := by omega)]
    congr 1
    let r : Fin 12 := ⟨n, hn'⟩
    change qBlocks h (roundProgram d sig r cur) = roundQueries d r
    have hg : qBlocks h (guardProgram d sig r) = guardCount d r := by
      unfold guardProgram guardCount
      cases hg : guarded r with
      | false => simp
      | true =>
        simp only [hg, if_true, VerifyBgsRound.guard]
        exact (VerifyBgsRound.chain_cost h _ (fun _ _ => rfl) _ _ _).1
    have hl (g c : NodeC) : qBlocks h (VerifyBgsRound.leaf (tree d) r.val (owner d r) (leaf d r) g c) = 1 := rfl
    have hlvl (k : Nat) (a : NodeC) :
        qBlocks h (VerifyBgsRound.level (tree d) r.val (owner d r) (leaf d r) k
          (digit d r k) (edgeNode sig r k) a (depth r - (k + 1))) = levelCount d r k := by
      unfold VerifyBgsRound.level levelCount
      have hEdge (i st : Nat) (x : NodeC) (len : Nat) :
          qBlocks h (VerifyBgsRound.chain
            (fun j y => reqBgsEdge r.val (owner d r) k i j (tree d) y) st x len) = len :=
        (VerifyBgsRound.chain_cost h _ (fun _ _ => rfl) _ _ _).1
      simp only [qBlocks_bind, qBlocks_pure, qBlocks_qQuery, Nat.add_zero, hEdge]
      rfl
    have hClimb (k : Nat) (a : NodeC) : qBlocks h (climb d sig r k a) = levelQueries d r k := by
      induction k generalizing a with
      | zero => rfl
      | succ k ih => simp only [climb, levelQueries, qBlocks_bind, hlvl, ih]
    simp only [roundProgram, roundQueries, qBlocks_bind, hg, hl, hClimb, Nat.add_assoc]

theorem round_sum (d : HMsgDecoded) (sig : Sig) : roundSum d 12 = 535 := by
  let h : Hash := fun _ => 0#256
  have hcost := (VerifyBgsIdeal.verify_cost h d sig.toBgsSig).1
  rw [verify_eq, qBlocks_bind, rounds_count d sig h 12 le_rfl,
    (VerifyBgsIdeal.top_cost h _ _ _ _ _).1] at hcost
  omega

theorem run (s : MachineState) (d : HMsgDecoded) (sig : Sig) (n : Nat) (cur : NodeC) (hn : n ≤ 12)
    (hs : Saved s) (hf : RoundEnd s n cur) (hd : At s d)
    (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) :
    SimRun verifyImage s (rounds d sig n cur) (5000 * n)
      (fun t a c => Saved t ∧ RoundEnd t 0 a ∧ MemEqOutside bodyRanges s t ∧
        c.cycles ≤ 2200 * n + 173 * roundSum d n ∧ c.blocks = roundSum d n ∧ c.calls = roundSum d n) := by
  induction n generalizing s cur with
  | zero =>
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hs, hf, MemEqOutside.refl _ _, Nat.zero_le _, rfl, rfl⟩
  | succ n ih =>
    have hn' : n < 12 := by omega
    let r : Fin 12 := ⟨n, hn'⟩
    have he : Cursor s r cur :=
      ⟨by simpa using hf.pc, hf.count, hf.size, hf.sigBase, hf.cur0, hf.cur1, hf.cur2⟩
    simp only [rounds, roundSum, dif_pos hn']
    have h := (round_run s d sig r cur hs he hd hw hr).bind (m₂ := 5000 * n)
      (ideal₂ := rounds d sig n) (by
        rintro t a c ⟨htS, htR, htM, _, _, _⟩ _
        exact ih t a (by omega) htS htR (digest_frame hd (body_frame htM))
          (hw.of_frame htM (by decide)) (rodata_frame htM (by decide) (by decide) hr))
    refine h.conseq (by omega) ?_
    rintro u a c ⟨t, b, c₁, c₂, ⟨_, _, htM, hcy, hb, hc⟩, _,
      ⟨huS, huR, huM, huCy, huB, huC⟩, _, rfl⟩ _
    change c₁.cycles ≤ 2200 + 173 * roundQueries d ⟨n, hn'⟩ at hcy
    change c₁.blocks = roundQueries d ⟨n, hn'⟩ at hb
    change c₁.calls = roundQueries d ⟨n, hn'⟩ at hc
    exact ⟨huS, huR, htM.trans huM, by simp only [ExecCost.add]; omega,
      by simp [ExecCost.add, hb, huB], by simp [ExecCost.add, hc, huC]⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsRounds
