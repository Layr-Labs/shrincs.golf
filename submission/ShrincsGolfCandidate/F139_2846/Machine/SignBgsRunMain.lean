import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRows
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTop
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOutputs

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (prefixSlot prefixOffset)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection (selection owner_eq leaf_eq digit_eq)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunOutputs (idealOwner ideal_edge ideal_guard)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.WireSlots (chainAddr merkleAddr)

open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn (SavedAt savedReg)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (no_stores slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsIdeal (bgs eval_bgs_top)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (RowResult rows)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal (Top top)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option maxErrors 5

attribute [local irreducible] bgsSubtreeF bgsRoundRootC bgsEdgeChainF bgsGuardChainF

/-- BGS's portion of the unpacked signature buffer. The guard prefixes
occupy the first slots in the two guarded rounds. -/
structure SignatureAt (s : MachineState) (sig : BgsSig) : Prop where
  first : ∀ j : Fin 4, SlotAt s (prefixSlot 0 j.val) (sig.bgs0 j)
  high : ∀ (r : Fin 4) (j : Fin 4),
    SlotAt s (prefixSlot ⟨r.val + 1, by have := r.isLt; omega⟩ j.val) (sig.bgsHi r j)
  guard5 : SlotAt s (prefixSlot 5 0) sig.bgs5.guard
  edge5 : ∀ j : Fin 4, SlotAt s (prefixSlot 5 (j.val + 1)) (sig.bgs5.edges j)
  low : ∀ (r : Fin 5) (j : Fin 4),
    SlotAt s (prefixSlot ⟨r.val + 6, by have := r.isLt; omega⟩ j.val) (sig.bgsLo r j)
  guard11 : SlotAt s (prefixSlot 11 0) sig.bgsL.guard
  edge11 : ∀ j : Fin 3, SlotAt s (prefixSlot 11 (j.val + 1)) (sig.bgsL.edges j)
  siblingC : SlotAt s (chainAddr 49) sig.uPath0
  siblingsM : ∀ j : Fin 4,
    let p := merkleAddr ⟨j.val, by have := j.isLt; change _ < 36; omega⟩
    s.getMem p = (packNodeM (sig.uPath j)).1 ∧ s.getMem (p + 8#64) = (packNodeM (sig.uPath j)).2

/-- The selected edge and guard values are laid out in the same round and
level order as the slots written by the signer. -/
theorem signature_at (s : MachineState) (h : Hash) (seed : Node) (d : HMsgDecoded)
    (edges : ∀ (r : Fin 12) (j : Fin (rowDepth r.val)),
      SlotAt s (prefixSlot r (j.val + if rowHasGuard r.val then 1 else 0))
        ((idealOwner h seed (BitVec.ofNat 64 d.pos.val) (selection d) r.val).edgeNodes j))
    (guards : ∀ (r : Fin 12), rowHasGuard r.val = true →
      SlotAt s (prefixSlot r 0)
        ((idealOwner h seed (BitVec.ofNat 64 d.pos.val) (selection d) r.val).guardNode))
    (sibC : SlotAt s (chainAddr 49) (bgsSignUPath0F h seed (BitVec.ofNat 64 d.pos.val) d.uInit.val))
    (sibM : ∀ j : Fin 4,
      let p := merkleAddr ⟨j.val, by have := j.isLt; change _ < 36; omega⟩
      let x := bgsSignUPathF h seed (BitVec.ofNat 64 d.pos.val) d.uInit.val j
      s.getMem p = (packNodeM x).1 ∧ s.getMem (p + 8#64) = (packNodeM x).2) :
    SignatureAt s (bgsSignF h seed d) := by
  have slotEdge (r : Fin 12) (j : Fin (rowDepth r.val)) := edges r j
  have slotGuard (r : Fin 12) (hr : rowHasGuard r.val = true) := guards r hr
  simp only [ideal_edge, ideal_guard, owner_eq, leaf_eq, digit_eq] at slotEdge slotGuard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sibC, sibM⟩
  · intro j
    have hh := slotEdge (0 : Fin 12) j
    have ho : (bgsOwner d (0 : Fin 12)).addr = d.uInit.val := by
      change (bgsOwner d ⟨0, by decide⟩).addr = _
      rw [bgsOwner_zero, initOwner_addr]
    rw [ho] at hh
    exact hh
  · intro r j
    fin_cases r
    · have hh := slotEdge (1 : Fin 12) j
      exact hh
    · have hh := slotEdge (2 : Fin 12) j
      exact hh
    · have hh := slotEdge (3 : Fin 12) j
      exact hh
    · have hh := slotEdge (4 : Fin 12) j
      exact hh
  · exact slotGuard (5 : Fin 12) rfl
  · intro j
    exact slotEdge (5 : Fin 12) j
  · intro r j
    fin_cases r
    · have hh := slotEdge (6 : Fin 12) j
      exact hh
    · have hh := slotEdge (7 : Fin 12) j
      exact hh
    · have hh := slotEdge (8 : Fin 12) j
      exact hh
    · have hh := slotEdge (9 : Fin 12) j
      exact hh
    · have hh := slotEdge (10 : Fin 12) j
      exact hh
  · exact slotGuard (11 : Fin 12) rfl
  · intro j
    exact slotEdge (11 : Fin 12) j


abbrev frame : List (Nat × Nat) :=
  [(0xfff440, 0xfff5e0)] ++ SignBgsRunRows.frame ++ SignBgsRunTop.frame

private theorem top_prefix {s t : MachineState} {r : Fin 12} {x : SignBgsOwner.OwnerResult r.val}
    (hx : SignBgsRunTree.Prefixes s r x) (hm : MemEqOutside SignBgsRunTop.frame s t) :
    SignBgsRunTree.Prefixes t r x := by
  apply SignBgsRunTree.prefix_frame hx hm
  intro j hj rg hrg
  obtain ⟨_, hl, hh⟩ := SignBgsRunLevels.prefix_bounds r j hj
  simp only [SignBgsRunTop.frame, SignBgsRunTop.coreFrame, SignBgsRunQueries.hashFrame,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem keep_saved {s t caller : MachineState}
    (hs : SavedAt s caller SignStart.stack)
    (hm : MemEqOutside (SignBgsRunRows.frame ++ SignBgsRunTop.frame) s t) :
    SavedAt t caller SignStart.stack := by
  apply SavedAt.of_frame hs hm
  intro i
  fin_cases i <;> decide

def IdealOutput (t : MachineState) (seed : Node) (d : HMsgDecoded)
    (x : RowResult 11 × Top) : Prop :=
  ∀ h : Hash, evalWithAnswerFn h (bgs seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit) = x →
    SignatureAt t (bgsSignF h seed d) ∧
    AnswerAt t (bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val))

private theorem ideal_output (t : MachineState) (seed : Node) (d : HMsgDecoded)
    (xs : RowResult 11) (topResult : Top)
    (hprefix : ∀ (r : Fin 12) (v : SignBgsOwner.OwnerResult r.val),
      SignBgsRunOutputs.selected (selection d) 11 xs r.val = some v →
        SignBgsRunTree.Prefixes t r v)
    (hroot : AnswerAt t topResult.root)
    (hC : SlotAt t SignBgsRunTopStart.siblingSlot topResult.siblingC)
    (hM : ∀ j : Fin 4, SignBgsRunTopC.At t (SignBgsRunTopLevels.siblingSlot (3 - j.val))
      (topResult.siblingsM j)) : IdealOutput t seed d (xs, topResult) := by
  intro h hx
  have he := eval_bgs_top h seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
  rw [hx] at he
  change topResult = _ at he
  subst topResult
  have hrecords (r : Fin 12) : SignBgsRunTree.Prefixes t r
      (idealOwner h seed (BitVec.ofNat 64 d.pos.val) (selection d) r.val) := by
    have hr := SignBgsRunOutputs.eval_bgs_selected h seed d r
    dsimp only at hr
    rw [hx] at hr
    exact hprefix r _ hr
  refine ⟨signature_at t h seed d (fun r => (hrecords r).edges)
    (fun r => (hrecords r).guardNode) hC ?_, hroot⟩
  intro j
  fin_cases j <;> first | exact hM 0 | exact hM 1 | exact hM 2 | exact hM 3

attribute [local irreducible] bgs rows top

/-- Refine the RV64 signer with the same oracle program as the mathematical
    BGS construction, including its exact query counts and packed outputs. -/
theorem bgs_sign_spec (s : MachineState) (seed : Node) (d : HMsgDecoded)
    (hpc : s.pc = sign_pc_bgs_sign) (hsp : s.getReg .x2 = SignStart.stack)
    (harg : s.getReg .x10 = digest) (hra : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1)
    (hdata : SignBgsRunRows.Data s seed d) :
    let ideal := bgs seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
    AllQueriesBounded ideal ∧
      (∀ h : Hash, qBlocks h ideal = 655807 ∧ hashCalls h ideal = 655807) ∧
      SimRun signImage s ideal 172089653
        (fun t x c => t.pc = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
          (∀ i, t.getReg (savedReg i) = s.getReg (savedReg i)) ∧
          MemEqOutside frame s t ∧ c.cycles < 10000000000 ∧ c.blocks = 655807 ∧ c.calls = 655807 ∧
          IdealOutput t seed d x) := by
  dsimp only
  constructor
  · exact SignBgsIdeal.bgs_bounded seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
  constructor
  · intro h
    have hh := SignBgsRunQueries.ideal_budget h seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
    exact ⟨hh.1, hh.2.1⟩
  let u := signEntry.res.toState s
  obtain ⟨hstart, hupc, huSp, hu8, hu9, hu18, hu22, hu23, hu26, hu27, _, huMem⟩ :=
    enter_sign s hpc hsp harg
  have huReady : SignBgsRunRows.Begin u 11 0#64 :=
    ⟨hupc, ⟨huSp, hu8, hu9, hu18, rfl, hu22, hu26, hu27⟩, hu23⟩
  have huData := SignBgsRunRows.data_frame hdata (fun a ha => huMem a (by simp; omega))
  let ta := BitVec.ofNat 64 d.pos.val
  let sel := selection d
  have hrows := SignBgsRunRows.run u seed d 11 le_rfl huReady huData
  unfold bgs
  refine (SimRun.steps_then hstart hrows).bind_accumulate (m₂ := 2006) ?_
  rintro v xs co ⟨cr, ⟨hv, hvNodes, hprefix, hprevious, hvMem, hvcy, hvb, hva⟩, _, rfl⟩ _
  have hvData := SignBgsRunRows.keep_data huData hvMem
  have htop := SignBgsRunTop.run v d (fun i => (xs.entries i).root)
    hv.pc hv.stack hv.digestReg hv.answer hvData.decoded hvNodes
  change SimRun signImage v (top ta d.uInit (fun i => (xs.entries i).root) >>=
    pure ∘ (fun x => (xs, x))) _ _
  rw [← map_eq_bind_pure_comp]
  refine (htop.map (fun x => (xs, x))).then_steps_var (M := 15) ?_
  rintro w x c₂ ⟨y, ⟨⟨hwpc, hwsp, hwRoot, hwM⟩, hwC, hwMem, hwcy, hwb, hwa⟩, rfl⟩ _
  have hSaved := keep_saved (SignBgsRunReturn.sign_saved s) (hvMem.append hwMem)
  obtain ⟨hreturn, hpc, hsp, hregs, hm⟩ := SignBgsRunReturn.finish_sign w s hwpc hwsp hsp hSaved hra
  let t := SignBgsRunReturn.signReturn.res.toState w
  refine ⟨15, 15, t, le_rfl, hreturn, hpc, hsp, hregs,
    ((huMem.append hvMem).append hwMem).trans (no_stores hm _), ?_, ?_, ?_, ?_⟩
  · dsimp [ExecCost.add]; omega
  · have hc : SignBgsRows.rowCost 11 + 31 = 655807 := SignBgsRows.rows_and_top_cost
    simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hvb, hwb, hc]
  · have hc : SignBgsRows.rowCost 11 + 31 = 655807 := SignBgsRows.rows_and_top_cost
    simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hva, hwa, hc]
  · apply ideal_output t seed d xs y
    · intro r x hx
      have hh : SignBgsRunTree.Prefixes v r x := by
        by_cases hr : r.val = 0
        · have he : r = SignBgsRunRows.roundOf 11 := Fin.ext hr
          subst r
          simp only [SignBgsRunOutputs.selected, SignBgsRunRows.roundOf, Nat.sub_self, dite_true] at hx
          have he := Option.some.inj hx
          rw [← he]
          exact hprefix
        · have hn : 11 - 11 ≠ r.val := Ne.symm hr
          rw [SignBgsRunOutputs.selected, dif_neg hn] at hx
          exact (hprevious r x hx).2
      exact SignBgsRunTree.prefix_frame (top_prefix hh hwMem) (no_stores hm []) (by simp)
    · exact ⟨(hm _).trans hwRoot.1, (hm _).trans hwRoot.2.1, (hm _).trans hwRoot.2.2.1,
        (hm _).trans hwRoot.2.2.2⟩
    · exact ⟨(hm _).trans hwC.1, (hm _).trans hwC.2.1, (hm _).trans hwC.2.2⟩
    · intro j
      exact ⟨(hm _).trans (hwM j).1, (hm _).trans (hwM j).2⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMain
