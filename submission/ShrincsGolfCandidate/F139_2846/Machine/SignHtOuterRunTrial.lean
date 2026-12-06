import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterLayerStart

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev trialFrame (l : Fin 4) : List (Nat × Nat) :=
  quotientRange l :: (divFrame ++ SignDigestTrial.ranges)

def digestSearch (a : Accepted) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (node : NodeM) : OracleComp HashSpec (Option (Nat × BitVec 256)) :=
  SignWotsSearch.search l (htLeafIdx (position a) l) (treeWord (position a) l)
    child (carryTarget l node) (digestLimit l used) 0

structure HitAt (t : MachineState) (a : Accepted) (l : Fin 4) (used : Nat)
    (node : NodeM) (j : Nat) (d : BitVec 256) : Prop where
  pc : t.pc = 0x1458#64
  bound : j < digestLimit l used
  accepted : wotsValidAns l d = true
  answer : AnswerAt t d
  counter : t.getReg .x21 = word j
  limit : t.getReg .x14 = word (digestLimit l used)
  stride : t.getReg .x7 = word (step l)
  offset : t.getReg .x13 = word (16 * l.val)
  layer : t.getReg .x23 = word l.val
  leaf : t.getReg .x22 = leafWord (position a) l
  tree : t.getReg .x19 = treeWord (position a) l
  len : t.getMem lengthSlot = word (htL l)
  last : t.getMem lastSlot = word (htW l - 1)
  authLow : t.getMem authLowSlot = (packNodeM node).1
  authHigh : t.getMem authHighSlot = (packNodeM node).2
  quot : QuotAt t (quotSlot l) (carryQuot l node).val

structure TrialPost (s t : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (node : NodeM) (child : BitVec 256) (r : Option (Nat × BitVec 256)) (c : ExecCost) : Prop where
  live : Persistent t seed a used
  rolled : ChildAt t child
  mem : MemEqOutside (trialFrame l) s t
  time : c.cycles ≤ 1_200_000_000
  hit : match r with
    | none => t.pc = 0x1564#64
    | some (j, d) => HitAt t a l used node j d

abbrev trialBudget : Nat := 220_000_000

theorem search_from (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (node : NodeM) (child : BitVec 256) (hu : used ≤ Kq)
    (h : BeforeDivide s seed a l used child node) :
    SimRun signImage s (digestSearch a l used child node) trialBudget
      (TrialPost s · seed a l used node child · ·) := by
  obtain ⟨u, hsu, huDiv, huSp, hu9, huReg, huMem⟩ :=
    divide_auth s l node h.pc h.live.sp h.selected.offset h.live.rodata h.low h.high
  have huLive := h.live.of_frame (widen huMem (by decide)) (StackKeep.of_frame huMem (by decide))
    huSp ((huReg _ (by decide)).trans h.live.answerPtr) ((huReg _ (by decide)).trans h.live.queryPtr)
  have hc := h.child.of_regs huReg (by decide) (by decide) (by decide) (by decide)
  have hl := (huReg _ (by decide)).trans h.selected.layer
  have hf := (huReg _ (by decide)).trans h.selected.leaf
  have ht := (huReg _ (by decide)).trans h.selected.tree
  obtain ⟨v, huv, hvReady, hvSp, hvLayer, hvReg, hvMem⟩ :=
    setup_search u l (position a) used node child hu huDiv huSp huLive.answerPtr
      huLive.queryPtr hl hu9 hf ht hc huLive.used huLive.quotPtr huLive.rodata
  have hvLive := huLive.of_frame (widen hvMem (by fin_cases l <;> decide))
    (StackKeep.of_frame hvMem (by fin_cases l <;> decide)) hvSp
    ((hvReg _ (by decide)).trans huLive.answerPtr) ((hvReg _ (by decide)).trans huLive.queryPtr)
  have hvChild := hc.of_regs hvReg (by decide) (by decide) (by decide) (by decide)
  have hb : digestLimit l used ≤ 7_067_620 := limit_bound l used
  have hn := limit_pos l used hu
  have hpc : v.pc = if digestLimit l used = 0 then 0x1564#64 else 0x13e0#64 := by
    rw [if_neg hn.ne']
    exact hvReady.pc
  have hr := SignHtOuterSearch.search l (htLeafIdx (position a) l) (digestLimit l used)
    (treeWord (position a) l) child (rankAddr l) (payloadAddr l) (carryTarget l node)
    (digestLimit l used) 0 v (leaf_bound _ _) (by omega) (carryTarget_lt _ _)
    (tables_outside l) (Nat.zero_add _) hpc hvReady.loop
  change SimRun signImage s (SignWotsSearch.search l (htLeafIdx (position a) l)
    (treeWord (position a) l) child (carryTarget l node) (digestLimit l used) 0) _ _
  refine (SimRun.steps_then (hsu.trans huv) hr).conseq (by unfold trialBudget; omega) ?_
  rintro t r c ⟨d, hdone, _, rfl⟩ _
  have mem := (widen huMem (by fin_cases l <;> decide : Covers divFrame (trialFrame l))).trans
    ((widen hvMem (by fin_cases l <;> decide : Covers [quotientRange l] (trialFrame l))).trans
      (widen hdone.mem (by fin_cases l <;> decide)))
  have live := hvLive.of_frame (widen hdone.mem (by decide)) (StackKeep.of_frame hdone.mem (by decide))
    ((hdone.regs _ (by decide)).trans hvLive.sp) ((hdone.regs _ (by decide)).trans hvLive.answerPtr)
    ((hdone.regs _ (by decide)).trans hvLive.queryPtr)
  refine ⟨live, hvChild.of_regs hdone.regs (by decide) (by decide) (by decide) (by decide),
    mem, ?_, ?_⟩
  · have := hdone.cycles
    simp only [ExecCost.add]
    omega
  · cases r with
    | none => exact hdone.resultState
    | some jans =>
      obtain ⟨j, dig⟩ := jans
      obtain ⟨_, hj, hpc, ha, hc, hgood⟩ := hdone.resultState
      have hv : wotsValidAns l dig = true := by
        rw [wotsAcceptAns, Bool.and_eq_true] at hgood
        exact hgood.1
      refine ⟨hpc, by omega, hv, ha, hc, (hdone.regs _ (by decide)).trans hvReady.limitReg,
        (hdone.regs _ (by decide)).trans hvReady.stepReg,
        (hdone.regs _ (by decide)).trans hvReady.rankOffset,
        (hdone.regs _ (by decide)).trans hvLayer,
        (hdone.regs _ (by decide)).trans ((hvReg _ (by decide)).trans hf),
        (hdone.regs _ (by decide)).trans ((hvReg _ (by decide)).trans ht),
        (mem _ (by fin_cases l <;> decide)).trans h.selected.len,
        (mem _ (by fin_cases l <;> decide)).trans h.selected.last, ?_, ?_,
        quotient_of_frame hvReady.quotient hdone.mem (by fin_cases l <;> decide) (by fin_cases l <;> decide)⟩
      · exact (hdone.mem _ (by decide)).trans ((hvMem _ (by fin_cases l <;> decide)).trans huDiv.savedLow)
      · exact (hdone.mem _ (by decide)).trans ((hvMem _ (by fin_cases l <;> decide)).trans huDiv.savedHigh)

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
