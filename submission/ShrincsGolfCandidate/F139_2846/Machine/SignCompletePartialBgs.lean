import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMain
import ShrincsGolfCandidate.F139_2846.Machine.SignGlueHtCall

namespace ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartialBgs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open BgsCode OccOwner Requests Spec Rv Base Images
open SignBgsOwner (OwnerResult)
open SignBgsRows (RowResult owners rows)
open SignBgsRunRows (RowsPost Data Begin roundOf run_row keep_data owner_nat)
open SignBgsRunLayout (ownerSlot rowBase)
open SignBgsRunLevels (depth_le)
open SignBgsRunTree (Prefixes prefix_frame)
open SignBgsRunSelection (selection owner_eq leaf_eq digit_eq)
open SignBgsRunOutputs (selected idealOwner ideal_edge ideal_guard)
open SignBgsTopIdeal (Top top)
open SignBgsRunEntry (enter_sign)
open SignBgsRunReturn (savedReg)
open SignBgsRunMem (no_stores)
open SignBgsIdeal (bgs)
open KeygenMerkleAnswer (AnswerAt)
open SignGlue (BgsSlots)

open private ownerAt ownerRow from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows
open private row_wide keep_prefix owners_le from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunRows
open private top_prefix keep_saved from ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMain

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

private def selectedOwner (d : HMsgDecoded) (xs : RowResult 11) (r : Nat) : OwnerResult r :=
  (selected (selection d) 11 xs r).getD ⟨zeroNodeC, zeroNodeC, fun _ => zeroNodeC⟩

def collect (d : HMsgDecoded) (x : RowResult 11 × Top) : BgsSig × BitVec 256 :=
  let get := selectedOwner d x.1
  (⟨x.2.siblingC, x.2.siblingsM, (get 0).edgeNodes,
    fun r j => (get (r.val + 1)).edgeNodes ⟨j.val, by
      have := r.isLt
      simpa only [rowDepth, if_neg (show r.val + 1 ≠ 11 by omega)] using j.isLt⟩,
    ⟨(get 5).guardNode, (get 5).edgeNodes⟩,
    fun r j => (get (r.val + 6)).edgeNodes ⟨j.val, by
      have := r.isLt
      simpa only [rowDepth, if_neg (show r.val + 6 ≠ 11 by omega)] using j.isLt⟩,
    ⟨(get 11).guardNode, (get 11).edgeNodes⟩⟩, x.2.root)

attribute [local irreducible] bgsSubtreeF bgsRoundRootC bgsEdgeChainF bgsGuardChainF

section
attribute [local irreducible] bgs idealOwner selectedOwner
  bgsRoot256F bgsSignUPath0F bgsSignUPathF BgsCode.r0Digits BgsCode.rglDigits
  BgsCode.rgDigits BgsCode.rlDigits bgsOwner

theorem eval_collect (h : Hash) (seed : Node) (d : HMsgDecoded) :
    let ta := BitVec.ofNat 64 d.pos.val
    collect d (evalWithAnswerFn h (bgs seed ta (selection d) d.uInit)) =
      (bgsSignF h seed d, bgsRoot256F h seed ta) := by
  dsimp only
  let ta := BitVec.ofNat 64 d.pos.val
  let x := evalWithAnswerFn h (bgs seed ta (selection d) d.uInit)
  have ht : x.2 =
      ⟨bgsRoot256F h seed ta, bgsSignUPath0F h seed ta d.uInit.val,
        bgsSignUPathF h seed ta d.uInit.val⟩ := SignBgsIdeal.eval_bgs_top h seed ta _ _
  have hs (r : Fin 12) : selectedOwner d x.1 r.val = idealOwner h seed ta (selection d) r.val := by
    unfold selectedOwner
    rw [SignBgsRunOutputs.eval_bgs_selected h seed d r]
    rfl
  have he (r : Fin 12) (j : Fin (rowDepth r.val)) := ideal_edge h seed d r j
  have hg (r : Fin 12) := ideal_guard h seed d r
  simp only [owner_eq, leaf_eq, digit_eq] at he hg
  have hEdge (r : Fin 12) (j : Fin (rowDepth r.val)) :=
    (congrArg (fun o : OwnerResult r.val => o.edgeNodes j) (hs r)).trans (he r j)
  have hGuard (r : Fin 12) :=
    (congrArg (fun o : OwnerResult r.val => o.guardNode) (hs r)).trans (hg r)
  have h0 (j : Fin 4) : (selectedOwner d x.1 0).edgeNodes j = (bgsSignF h seed d).bgs0 j := by
    have hh := hEdge (0 : Fin 12) j
    have ho : (bgsOwner d (0 : Fin 12)).addr = d.uInit.val := by
      change (bgsOwner d ⟨0, by decide⟩).addr = _
      rw [bgsOwner_zero, initOwner_addr]
    rw [ho] at hh
    exact hh
  have hHi (r : Fin 4) (j : Fin 4) : (collect d x).1.bgsHi r j = (bgsSignF h seed d).bgsHi r j := by
    fin_cases r <;> first
      | exact hEdge 1 j
      | exact hEdge 2 j
      | exact hEdge 3 j
      | exact hEdge 4 j
  have hLo (r : Fin 5) (j : Fin 4) : (collect d x).1.bgsLo r j = (bgsSignF h seed d).bgsLo r j := by
    fin_cases r <;> first
      | exact hEdge 6 j
      | exact hEdge 7 j
      | exact hEdge 8 j
      | exact hEdge 9 j
      | exact hEdge 10 j
  have h5 : (collect d x).1.bgs5 = (bgsSignF h seed d).bgs5 := by
    change BgsRoundG4Sig.mk _ _ = BgsRoundG4Sig.mk _ _
    erw [BgsRoundG4Sig.mk.injEq]
    exact ⟨hGuard 5, funext (hEdge 5)⟩
  have h11 : (collect d x).1.bgsL = (bgsSignF h seed d).bgsL := by
    change BgsRoundG3Sig.mk _ _ = BgsRoundG3Sig.mk _ _
    erw [BgsRoundG3Sig.mk.injEq]
    exact ⟨hGuard 11, funext (hEdge 11)⟩
  apply Prod.ext
  · change BgsSig.mk _ _ _ _ _ _ _ = BgsSig.mk _ _ _ _ _ _ _
    erw [BgsSig.mk.injEq]
    exact ⟨congrArg Top.siblingC ht, congrArg Top.siblingsM ht,
      funext h0, funext (fun r => funext (hHi r)), h5, funext (fun r => funext (hLo r)), h11⟩
  · exact congrArg Top.root ht

end

/-- Each completed row has a selected record for every earlier completed round. -/
private def HasPrevious (k : Nat) (x : RowResult k) : Prop :=
  ∀ r : Fin 12, 11 - k < r.val → ∃ v, x.previous r.val = some v

attribute [local irreducible] ownerRow

/-- Retain presence of the selected records alongside the row simulation's
    conditional slot guarantees, for arbitrary oracle answers. -/
private theorem run_rows (s : MachineState) (seed : Node) (d : HMsgDecoded) (k : Nat) (hk : k ≤ 11)
    (hs : Begin s 11 0#64) (hd : Data s seed d) :
    SimRun signImage s (rows seed (BitVec.ofNat 64 d.pos.val) (selection d) k)
      ((k + 1) * 14340635) (fun t x c => RowsPost s d k t x c ∧ HasPrevious k x) := by
  let ta := BitVec.ofNat 64 d.pos.val
  let sel := selection d
  induction k with
  | zero =>
    unfold rows
    let output (xs : Fin (owners 11) → OwnerResult 11) : RowResult 0 := ⟨xs, fun _ => none⟩
    change SimRun signImage s (ownerRow seed ta sel 11 (fun _ _ => zeroNodeC) >>=
      pure ∘ output) 14340635 _
    rw [← map_eq_bind_pure_comp]
    have hrow := run_row s (11 : Fin 12) d seed 0#64 (fun _ _ => zeroNodeC) hs hd (.inl rfl)
      (fun _ _ _ _ => by simp)
    refine (hrow.map output).conseq (by decide) ?_
    rintro t x c ⟨xs, ⟨ht, hslots, hp, hm, hc, hb, ha⟩, rfl⟩ _
    refine ⟨⟨ht, hslots, hp, (by intro q v h; cases h), row_wide hm,
      hc.trans (by decide : 33 + owners 11 * 202000 ≤ 52000000), hb, ha⟩, ?_⟩
    intro r hr
    have := r.isLt
    omega
  | succ k ih =>
    let r := roundOf (k + 1)
    let q := roundOf k
    have hrq : r.val + 1 = q.val := by dsimp [r, q, roundOf]; omega
    have hqr : q.val ≠ 0 := by omega
    unfold rows
    rw [show (k + 1 + 1) * 14340635 = (k + 1) * 14340635 + 14340635 by omega]
    refine (ih (by omega)).bind_accumulate (m₂ := 14340635) ?_
    rintro u prev c₁ ⟨⟨hu, hslots, hprefix, hprevious, hm, hc, hb, ha⟩, hprev⟩ _
    obtain ⟨hur, hup, hun⟩ := hu.nextRow hqr
    have hEq : q.val - 1 = r.val := by omega
    have huStart : Begin u r (ownerSlot q.val 0) :=
      ⟨hu.pc.trans (if_neg hqr), ⟨hu.stack, hu.digestReg, hu.nextReg, hEq ▸ hur, hu.answer,
        hEq ▸ hup, hu.base, hu.wire⟩, hEq ▸ hun⟩
    let child (i j : Nat) := (ownerAt prev.entries ((i % 16) * 16 + j)).root
    have hchild (i : Nat) (hi : i < owners r.val) (j : Nat) (hj : j < 2 ^ rowDepth r.val) :
        if ownerSlot q.val 0 = 0#64 then child i j = zeroNodeC else
          KeygenChainStep.SlotAt u (ownerSlot (r.val + 1) ((i % 16) * 16 + j)) (child i j) := by
      have hwidth : 2 ^ rowDepth r.val ≤ 16 := pow_le_pow_right₀ (by decide) (depth_le r)
      have howners : owners q.val = 256 := by unfold owners; rw [if_neg hqr]
      have hlt : i % 16 * 16 + j < owners q.val := by
        have := Nat.mod_lt i (by decide : 0 < 16)
        omega
      have hne : ownerSlot q.val 0 ≠ 0#64 := by
        intro he
        have hh := congrArg BitVec.toNat he
        rw [owner_nat _ _ (by decide)] at hh
        unfold rowBase at hh
        change _ = 0 at hh
        omega
      rw [if_neg hne, hrq]
      change KeygenChainStep.SlotAt u (ownerSlot q.val ((i % 16) * 16 + j))
        (prev.entries ⟨((i % 16) * 16 + j) % owners q.val, _⟩).root
      simpa only [Nat.mod_eq_of_lt hlt] using hslots ⟨_, hlt⟩
    have hrow := run_row u r d seed (ownerSlot q.val 0) child huStart (keep_data hd hm)
      (.inr (by rw [hrq])) hchild
    let output (entries : Fin (owners r.val) → OwnerResult r.val) : RowResult (k + 1) :=
      ⟨entries, fun v => if hv : q.val = v then some (hv ▸ ownerAt prev.entries (sel.owner q.val))
        else prev.previous v⟩
    change SimRun signImage u (ownerRow seed ta sel r.val child >>= pure ∘ output) 14340635 _
    rw [← map_eq_bind_pure_comp]
    refine (hrow.map output).conseq (by have := owners_le r.val; omega) ?_
    rintro t x c₂ ⟨xs, ⟨ht, hslots', hprefix', hm₂, hc₂, hb₂, ha₂⟩, rfl⟩ _
    refine ⟨⟨ht, hslots', hprefix', ?_, hm.trans (row_wide hm₂), ?_,
      congrArg₂ Nat.add hb hb₂, congrArg₂ Nat.add ha ha₂⟩, ?_⟩
    · intro v x hx
      dsimp only [output] at hx
      by_cases he : q.val = v.val
      · have hv : q = v := Fin.ext he
        subst v
        simp only [dif_pos trivial, Option.some.injEq] at hx
        subst x
        exact ⟨by omega, keep_prefix (by omega) hprefix hm₂⟩
      · have hh := hprevious v x (by simpa only [dif_neg he] using hx)
        exact ⟨by omega, keep_prefix (by omega) hh.2 hm₂⟩
    · have := owners_le r.val
      dsimp [ExecCost.add]; omega
    · intro v hv
      dsimp only [output]
      by_cases he : q.val = v.val
      · rw [dif_pos he]
        exact ⟨_, rfl⟩
      · rw [dif_neg he]
        exact hprev v (by change q.val < v.val; change r.val < v.val at hv; omega)

attribute [local irreducible] rows top

/-- Strengthen the BGS simulation in `SignBgsRunMain.bgs_sign_spec` for composition.
    Its `IdealOutput` postcondition gives the packed outputs under evaluation
    with a fixed hash. The signing continuation needs the slots and root for
    each branch of `SimRun`, so retain the selected records through the row run. -/
theorem bgs_sign_spec_all_branches (s : MachineState) (seed : Node) (d : HMsgDecoded)
    (hpc : s.pc = AutoLayout.sign_pc_bgs_sign) (hsp : s.getReg .x2 = SignStart.stack)
    (harg : s.getReg .x10 = SignBgsRunEntry.digest)
    (hra : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1) (hdata : Data s seed d) :
    let ideal := bgs seed (BitVec.ofNat 64 d.pos.val) (selection d) d.uInit
    SimRun signImage s (collect d <$> ideal) 172089653
      (fun t x c => t.pc = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
        (∀ i, t.getReg (savedReg i) = s.getReg (savedReg i)) ∧
        MemEqOutside SignBgsRunMain.frame s t ∧ c.cycles < 10_000_000_000 ∧
        c.blocks = BGS_SIGN_COMPS ∧ c.calls = BGS_SIGN_COMPS ∧
        BgsSlots t x.1 ∧ AnswerAt t x.2) := by
  dsimp only
  let u := SignBgsRunEntry.signEntry.res.toState s
  obtain ⟨hstart, hupc, huSp, hu8, hu9, hu18, hu22, hu23, hu26, hu27, _, huMem⟩ :=
    enter_sign s hpc hsp harg
  have huReady : Begin u 11 0#64 :=
    ⟨hupc, ⟨huSp, hu8, hu9, hu18, rfl, hu22, hu26, hu27⟩, hu23⟩
  have huData := SignBgsRunRows.data_frame hdata (fun a ha => huMem a (by simp; omega))
  have hrows := run_rows u seed d 11 le_rfl huReady huData
  rw [map_eq_bind_pure_comp, bgs, bind_assoc]
  refine (SimRun.steps_then hstart hrows).bind_accumulate (m₂ := 2006) ?_
  rintro v xs co ⟨cr, ⟨⟨hv, hvNodes, hprefix, hprevious, hvMem, hvcy, hvBlocks, hvCalls⟩, hprev⟩, _, rfl⟩ _
  have hvData := keep_data huData hvMem
  have htop := SignBgsRunTop.run v d (fun i => (xs.entries i).root)
    hv.pc hv.stack hv.digestReg hv.answer hvData.decoded hvNodes
  simp only [bind_assoc, Function.comp_apply, pure_bind]
  change SimRun signImage v (top (BitVec.ofNat 64 d.pos.val) d.uInit (fun i => (xs.entries i).root)
    >>= pure ∘ (fun y => collect d (xs, y))) _ _
  rw [← map_eq_bind_pure_comp]
  refine (htop.map (fun x => collect d (xs, x))).then_steps_var (M := 15) ?_
  rintro w x c₂ ⟨y, ⟨⟨hwpc, hwsp, hwRoot, hwM⟩, hwC, hwMem, hwcy, hwBlocks, hwCalls⟩, rfl⟩ _
  have hSaved := keep_saved (SignBgsRunReturn.sign_saved s) (hvMem.append hwMem)
  obtain ⟨hreturn, hpc, hsp, hregs, hm⟩ := SignBgsRunReturn.finish_sign w s hwpc hwsp hsp hSaved hra
  let t := SignBgsRunReturn.signReturn.res.toState w
  have hcost : SignBgsRows.rowCost 11 + 31 = BGS_SIGN_COMPS := SignBgsRows.rows_and_top_cost
  refine ⟨15, 15, t, le_rfl, hreturn, hpc, hsp, hregs,
    ((huMem.append hvMem).append hwMem).trans (no_stores hm _), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [ExecCost.add]; omega
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hvBlocks, hwBlocks, hcost]
  · simp only [ExecCost.add, Nat.zero_add, Nat.add_zero, hvCalls, hwCalls, hcost]
  · have hrecords (r : Fin 12) : Prefixes t r (selectedOwner d xs r.val) := by
      have hp : Prefixes v r (selectedOwner d xs r.val) := by
        by_cases hr : r.val = 0
        · have he : r = roundOf 11 := Fin.ext hr
          subst r
          simpa only [selectedOwner, selected, roundOf, Nat.sub_self, dite_true, Option.getD_some]
            using hprefix
        · obtain ⟨record, hrecord⟩ := hprev r (by omega)
          have hn : 11 - 11 ≠ r.val := Ne.symm hr
          simpa only [selectedOwner, selected, dif_neg hn, hrecord, Option.getD_some]
            using (hprevious r record hrecord).2
      exact prefix_frame (top_prefix hp hwMem) (no_stores hm []) (by simp)
    refine ⟨(hrecords 0).edges, ?_, (hrecords 5).guardNode rfl, (hrecords 5).edges, ?_,
      (hrecords 11).guardNode rfl, (hrecords 11).edges,
      ⟨(hm _).trans hwC.1, (hm _).trans hwC.2.1, (hm _).trans hwC.2.2⟩, ?_⟩
    · intro r j
      have hr : r.val + 1 < 5 := by have := r.isLt; omega
      have hg : SignBgsRunLevelSetup.guard ⟨r.val + 1, by omega⟩ = 0 := by fin_cases r <;> rfl
      simpa only [collect, hg, Nat.add_zero] using
        (hrecords ⟨r.val + 1, by omega⟩).edges ⟨j.val, by
          have := j.isLt
          simp only [rowDepth, if_neg (show r.val + 1 ≠ 11 by omega)]
          omega⟩
    · intro r j
      have hr : r.val + 6 < 11 := by have := r.isLt; omega
      have hg : SignBgsRunLevelSetup.guard ⟨r.val + 6, by omega⟩ = 0 := by fin_cases r <;> rfl
      simpa only [collect, hg, Nat.add_zero] using
        (hrecords ⟨r.val + 6, by omega⟩).edges ⟨j.val, by
          have := j.isLt
          simp only [rowDepth, if_neg (show r.val + 6 ≠ 11 by omega)]
          omega⟩
    · intro j
      fin_cases j <;> first
        | exact ⟨(hm _).trans (hwM 0).1, (hm _).trans (hwM 0).2⟩
        | exact ⟨(hm _).trans (hwM 1).1, (hm _).trans (hwM 1).2⟩
        | exact ⟨(hm _).trans (hwM 2).1, (hm _).trans (hwM 2).2⟩
        | exact ⟨(hm _).trans (hwM 3).1, (hm _).trans (hwM 3).2⟩
  · exact ⟨(hm _).trans hwRoot.1, (hm _).trans hwRoot.2.1, (hm _).trans hwRoot.2.2.1,
      (hm _).trans hwRoot.2.2.2⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartialBgs
