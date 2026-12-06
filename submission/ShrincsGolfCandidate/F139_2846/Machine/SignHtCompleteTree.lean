import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterFrame
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteLeafRow
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeEnter
import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowsRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Rv Base Images AutoLayout SignGlue SignHtOuter
open Requests Digits Spec
open KeygenChainStep (SlotAt)
open KeygenMerkleAnswer (AnswerAt)
open SignWotsSeedLoop (address_toNat slotAt_of_mem)
open SignWotsLeafPrefix (writesSlot)

open private restored from ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private abbrev treeStack : Word := 0xfff540#64
private abbrev treeLeafStack : Word := 0xfff260#64

private theorem treeStack_valid : SignHtCompleteTreeFrame.Valid treeStack := by decide

private theorem chain_address (l : Fin 4) (j : Nat) :
    writesSlot (SignHtCompleteTreeEnter.signature l) j = chainSlot l j := by
  simp only [writesSlot, SignHtCompleteTreeEnter.signature, chainSlot, word, bv_ofNat_add,
    Nat.mul_add, Nat.add_assoc]

private theorem keep_saved {s t caller : MachineState} {rs : List (Nat × Nat)}
    (hs : SignHtCompleteTreeFrame.SavedAt s caller treeStack)
    (hm : MemEqOutside rs s t) (hbound : ∀ r ∈ rs, r.2 ≤ 0xfff578) :
    SignHtCompleteTreeFrame.SavedAt t caller treeStack := by
  intro j
  rw [hm, hs j]
  intro r hr
  right
  have hj := j.isLt
  have hout := hbound r hr
  rw [address_toNat _ _ (by change 0xfff540 + (56 + 8 * j.val) ≤ 2 ^ 24; omega)]
  change r.2 ≤ 0xfff540 + (56 + 8 * j.val)
  omega

private abbrev lowerLeafFrame (l : Fin 4) :=
  [chainRange l, (0x1000, 0x1320), (0xfff230, 0xfff540), (0x4000, 0x8000)]

private theorem leaf_frame_end (l : Fin 4) (r : Nat × Nat) (hr : r ∈ lowerLeafFrame l) :
    r.2 ≤ 0xfff540 := by
  have h : (lowerLeafFrame l).all (fun r => decide (r.2 ≤ 0xfff540)) = true := by
    fin_cases l <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem parent_frame_end (l : Fin 4) (r : Nat × Nat)
    (hr : r ∈ SignHtCompleteRowsRun.frame l 0) : r.2 ≤ 0xfff578 := by
  have h : (SignHtCompleteRowsRun.frame l 0).all (fun r => decide (r.2 ≤ 0xfff578)) = true := by
    fin_cases l <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem leaf_frame {s t : MachineState} {l : Fin 4} {sel : Nat}
    (h : MemEqOutside
      (SignHtCompleteLeafRow.frame treeLeafStack (SignHtCompleteTreeEnter.signature l)
        l sel 0 (2 ^ htH l)) s t) (hs : sel < 2 ^ htH l) :
    MemEqOutside (lowerLeafFrame l) s t := by
  apply widen h
  simp only [SignHtCompleteLeafRow.frame, Nat.zero_le, Nat.zero_add, true_and, if_pos hs]
  fin_cases l <;> decide

private theorem keep_chains {s t : MachineState} {l : Fin 4} {nodes : Fin (htL l) → NodeC}
    (hslots : ∀ j, SlotAt s (chainSlot l j.val) (nodes j))
    (h : MemEqOutside
      (SignHtCompleteRowControl.addrFrame treeStack ++ SignHtCompleteRowsRun.frame l 0) s t) :
    ∀ j, SlotAt t (chainSlot l j.val) (nodes j) := by
  intro j
  apply slotAt_of_mem _ (hslots j)
  intro k
  apply h
  intro r hr
  have hj := j.isLt
  have hk := k.isLt
  have hStart : 0x2000 ≤ (chainSlot l 0).toNat := by fin_cases l <;> decide
  have hStop : (chainSlot l 0).toNat + 24 * htL l ≤ 0x2cd8 := by fin_cases l <;> decide
  rw [← chain_address, writesSlot, BitVec.add_assoc, bv_ofNat_add, address_toNat _ _ (by
    change (chainSlot l 0).toNat + (24 * j.val + 8 * k.val) ≤ 2 ^ 24
    omega)]
  change (chainSlot l 0).toNat + (24 * j.val + 8 * k.val) < r.1 ∨
    r.2 ≤ (chainSlot l 0).toNat + (24 * j.val + 8 * k.val)
  simp only [SignHtCompleteRowControl.addrFrame, SignHtCompleteRowsRun.frame,
    SignHtCompleteRowStage.workFrame, SignHtCompleteRowsRun.authRange, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hp : treeStack.toNat = 0xfff540 := rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd, hp] <;> omega

private theorem auth_slots {s : MachineState} {l : Fin 4} (hl : l ≠ 3)
    {lf : Nat} {ys : SignHtRows.Rows}
    (h : ∀ i, i + 1 < htH l →
      SignHtCompleteRowFinish.AuthAt s l (0 + i + 1) (loNodeM (ys i ((lf / 2 ^ (0 + i + 1)) ^^^ 1)))) :
    ∀ j : Fin (authCount l), AuthNodeAt s (authSlot l j.val)
      (loNodeM (ys j.val ((lf / 2 ^ (j.val + 1)) ^^^ 1))) := by
  intro j
  have hj := j.isLt
  simp only [authCount, if_neg hl, Nat.sub_zero] at hj
  have hAuth := h j.val (by omega)
  simp only [Nat.zero_add, SignHtCompleteRowFinish.AuthAt, SignHtCompleteRowAuth.slot,
    Nat.add_sub_cancel] at hAuth
  exact hAuth

private theorem returned_regs {s t : MachineState}
    (hSp : t.getReg .x2 = s.getReg .x2)
    (hSaved : ∀ j : Fin 13, t.getReg (SignHtCompleteTreeFrame.savedReg j) =
      s.getReg (SignHtCompleteTreeFrame.savedReg j))
    (h0 : t.getReg .x0 = s.getReg .x0)
    (h3 : t.getReg .x3 = s.getReg .x3)
    (h4 : t.getReg .x4 = s.getReg .x4) : RegsPreserved calleeClobbers s t := by
  intro r hr
  cases r
  all_goals first
    | exact (hr (by decide)).elim
    | exact hSp
    | exact h0
    | exact h3
    | exact h4
    | exact hSaved 0
    | exact hSaved 1
    | exact hSaved 2
    | exact hSaved 3
    | exact hSaved 4
    | exact hSaved 5
    | exact hSaved 6
    | exact hSaved 7
    | exact hSaved 8
    | exact hSaved 9
    | exact hSaved 10
    | exact hSaved 11

theorem xmss_sign_tree : TreeRun := by
  intro s seed pos l node rank hl hpos hs hro hd ha
  let lf : Fin (2 ^ htH l) := ⟨htLeafIdx pos l, Nat.mod_lt _ (by positivity)⟩
  let tree := treeWord pos l
  let n := 2 ^ htH l
  have hn : n ≤ 1024 := by fin_cases l <;> decide
  have hnPos : 0 < n := by dsimp [n]; positivity
  have hlf : lf.val < n := lf.isLt
  have hlf' : lf.val < 1024 := by omega
  have heightPos : htH l > 0 := htH_pos l
  obtain ⟨u, hsu, huPc, huSp, huSaved, huRegs, huMem⟩ :=
    SignHtCompleteTreeFrame.save s treeStack treeStack_valid ha.pc ha.sp
  have huArgs : SignHtCompleteTreeEnter.Args u treeStack digitsSlot tree l lf.val node :=
    ⟨huSp, (huRegs .x10 (by decide)).trans ha.layer, (huRegs .x11 (by decide)).trans ha.leaf,
      (huRegs .x12 (by decide)).trans ha.tree, (huRegs .x13 (by decide)).trans ha.digits,
      (huRegs .x14 (by decide)).trans ha.authLow, (huRegs .x15 (by decide)).trans ha.authHigh⟩
  have huRodata : RodataAt signImage u := SignHtCompleteRodata.of_frame hro huMem
    (by intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)
  obtain ⟨v, huv, hvPc, hvReady, hvSize, hvHeight, hvRegs, hvMem⟩ :=
    SignHtCompleteTreeEnter.init u treeStack treeLeafStack digitsSlot tree seed l lf.val node
      treeStack_valid (by decide) huPc huArgs hlf'
      ((huMem 0#64 (by decide)).trans hs.low) ((huMem 8#64 (by decide)).trans hs.high)
      (by decide) huRodata
  have b : SignHtCompleteLeafRow.Bounds treeStack treeLeafStack digitsSlot
      (SignHtCompleteTreeEnter.signature l) tree l lf.val := by
    refine ⟨⟨by unfold SignWotsLeafFrame.StackValid; decide, by decide, ?_, ?_, ?_,
      by decide, ?_⟩, rfl, rfl, by decide, by decide, by decide, ?_,
      htTreeAddr_toNat_lt pos hpos l, hlf'⟩ <;> fin_cases l <;> decide
  have hvDigits : DigitsAt v l rank := by
    intro j
    unfold MachineState.getByte
    rw [hvMem _ ?_, huMem _ ?_]
    · exact hd j
    all_goals
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      have hj := j.isLt
      have ht : htL l ≤ 23 := htL_le_23 l
      have hAddr : (alignToDword (digitsSlot + word j.val)).toNat =
          (0xfff635 + j.val) / 8 * 8 := by
        rw [alignToDword_toNat, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega : 0xfff635 + j.val < 2 ^ 64)]
        omega
      rw [hAddr]
      first
      | change 0xfff5e0 ≤ (0xfff635 + j.val) / 8 * 8
        omega
      | change 0xfff578 ≤ (0xfff635 + j.val) / 8 * 8
        omega
  have hLeaves := SignHtCompleteLeafRow.run v treeStack treeLeafStack digitsSlot
    (SignHtCompleteTreeEnter.signature l) tree seed l lf.val 0 n node rank b (by decide)
    (by simpa only [Nat.zero_add] using hn) hvReady (by rw [if_neg (by omega)]; exact hvPc) hvDigits
  let output (ls : Fin n → SignHtLeaves.Leaf l) (ys : SignHtRows.Rows) : TreeNodes l :=
    ⟨(ls lf).prefixes.getD (fun _ => zeroNodeC),
      fun j => loNodeM (ys j.val ((lf.val / 2 ^ (j.val + 1)) ^^^ 1)), ys (htH l - 1) 0⟩
  let tail (ls : Fin n → SignHtLeaves.Leaf l) :=
    output ls <$> SignHtRows.merge l tree (htH l) 0 (fun j => (ls j).node)
  let post (t : MachineState) (out : TreeNodes l) (c : ExecCost) :=
    t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (∀ j : Fin (htL l), SlotAt t (chainSlot l j.val) (out.chains j)) ∧
      (∀ j : Fin (authCount l), AuthNodeAt t (authSlot l j.val) (out.auth j)) ∧
      AnswerAt t out.root ∧ RegsPreserved calleeClobbers s t ∧
      MemEqOutside (treeFrame l) s t ∧
      c.cycles ≤ SignHtLeafRun.cycles l * n + SignHtCompleteRowsRun.cycles (htH l) + 35
  have hBody := hLeaves.bind_accumulate (ideal₂ := tail)
    (m₂ := 20 + SignHtCompleteRowsRun.steps (htH l) + 15) (P := post) (by
    rintro w ls c₁ ⟨hw, hwPrefixes⟩ _
    have hwMem := leaf_frame hw.mem hlf
    have hwHeight := (hw.regs .x26 (by decide)).trans hvHeight
    have hwSize := (hw.regs .x24 (by decide)).trans hvSize
    obtain ⟨x, hwx, hxPc, hxFixed, hxHeight, hxRegs, hxMem⟩ :=
      SignHtCompleteRowControl.init w treeStack tree l lf.val treeStack_valid hw.pc
        hw.ready.state.stack hw.ready.state.layerReg hw.ready.state.treeReg hwHeight hw.ready.state.selectedMem
    have hvRodata := SignHtCompleteRodata.of_frame huRodata hvMem
      (by intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)
    have hwRodata := SignHtCompleteRodata.of_frame hvRodata hwMem
      (fun r hr => (leaf_frame_end l r hr).trans (by decide))
    have hxRodata := SignHtCompleteRodata.of_frame hwRodata hxMem
      (by intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)
    have hrOffset := SignHtCompleteRowControl.offset_byte hxRodata l
    have hxNodes (j : Fin n) : SignHtRowStep.NodeAt x j.val (ls j).node := by
      have hj := j.isLt
      have hKeep (off : Nat) (hoff : off ≤ 8) :
          x.getMem (SignHtRowStep.treeAddress j.val + BitVec.ofNat 64 off) =
            w.getMem (SignHtRowStep.treeAddress j.val + BitVec.ofNat 64 off) := by
        apply hxMem
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        left
        rw [SignHtRowStep.treeAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        change 0x4000 + 16 * j.val + off < 0xfff540
        omega
      have hLo := hKeep 0 (by decide)
      rw [BitVec.add_zero] at hLo
      have hwNode : SignHtRowStep.NodeAt w j.val (ls j).node := by
        simpa only [Nat.zero_add] using hw.nodes j
      exact ⟨hLo.trans hwNode.1, (hKeep 8 (by decide)).trans hwNode.2⟩
    have hRows := SignHtCompleteRowsRun.run x treeStack tree l lf.val 0 (htH l)
      (fun j => (ls j).node) hl treeStack_valid (by decide) hlf (Nat.zero_add _)
      (by rw [if_neg heightPos.ne']; exact hxPc) hxFixed hxHeight
      ((hxRegs .x24 (by decide)).trans hwSize) hrOffset hxNodes
    have hTail := (SimRun.steps_then hwx hRows).then_steps_var (M := 15)
      (Q := fun t ys c₂ => post t (output ls ys) (c₁.add c₂)) (by
      rintro y ys c₂ ⟨c₃, hy, _, rfl⟩ _
      have hvSaved := keep_saved huSaved hvMem
        (by intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)
      have hwSaved := keep_saved hvSaved hwMem
        (fun r hr => (leaf_frame_end l r hr).trans (by decide))
      have hxSaved := keep_saved hwSaved hxMem
        (by intro r hr; rcases List.mem_singleton.mp hr with rfl; decide)
      have hySaved := keep_saved hxSaved hy.mem (parent_frame_end l)
      obtain ⟨t, hyt, htPc, htSp, htSaved, htReg, htMem⟩ :=
        SignHtCompleteTreeFrame.restore y s treeStack treeStack_valid hy.pc hy.fixed.stack hySaved
      obtain ⟨ns, hns⟩ := hwPrefixes lf (Nat.zero_add _)
      have htChain : ∀ j : Fin (htL l), SlotAt t (chainSlot l j.val) (ns j) := by
        intro j
        have hW (k : Fin (htL l)) : SlotAt w (chainSlot l k.val) (ns k) :=
          chain_address l k.val ▸ hw.slots lf (Nat.zero_add _) ns hns k
        simpa only [SlotAt, MachineState.getMem, htMem] using keep_chains hW (hxMem.append hy.mem) j
      have htAuth := auth_slots hl hy.auth
      have htAns := hy.answer heightPos
      have hOther (r : Reg)
          (hu : r ∉ [.x2]) (hv : r ∉ SignHtCompleteTreeEnter.clobbers)
          (hw' : r ∉ SignHtLeafRun.clobbers) (hx : r ∉ SignHtCompleteRowControl.initClobbers)
          (hy' : r ∉ SignHtCompleteRowStage.clobbers)
          (ht : r ∉ restored) :
          t.getReg r = s.getReg r := by
        rw [htReg r ht, hy.regs r hy', hxRegs r hx, hw.regs r hw', hvRegs r hv, huRegs r hu]
      refine ⟨15, 15, t, le_rfl, hyt, htPc, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        simpa [output, hns] using htChain j
      · intro j
        simpa only [output, AuthNodeAt, MachineState.getMem, htMem] using htAuth j
      · simpa only [output, AnswerAt, MachineState.getMem, htMem] using htAns
      · exact returned_regs (htSp.trans ha.sp.symm) htSaved
          (hOther .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hOther .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (hOther .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      · have hyFrame : MemEqOutside (treeFrame l) s y :=
          widen ((((huMem.append hvMem).append hwMem).append hxMem).append hy.mem)
            (by fin_cases l <;> first | decide | contradiction)
        exact hyFrame.trans (fun a _ => by simp only [MachineState.getMem, htMem])
      · have ht1 := hw.time
        have ht2 := hy.time
        simp only [ExecCost.add]
        omega)
    rw [show tail ls = output ls <$> SignHtRows.merge l tree (htH l) 0 (fun j => (ls j).node) by rfl]
    refine (hTail.map (output ls)).conseq (by omega) ?_
    rintro t out c ⟨ys, ht, rfl⟩ _
    exact ht)
  change SimRun signImage s (treeNodes seed pos l node rank) _ _
  rw [show treeNodes seed pos l node rank =
    (SignHtLeaves.leaves seed l tree lf.val node rank >>= tail) from by
      simp only [treeNodes, tail, map_eq_bind_pure_comp, Function.comp_def]
      rfl]
  refine (SimRun.steps_then (hsu.trans huv) hBody).conseq (by fin_cases l <;> decide) ?_
  rintro t out c ⟨c', ⟨hp, hs, ha, hr, hreg, hm, ht⟩, _, rfl⟩ _
  refine ⟨hp, hs, ha, hr, hreg, hm, ?_⟩
  change (14 + 42) + c'.cycles ≤ _
  refine (Nat.add_le_add_left ht _).trans ?_
  fin_cases l <;> decide

end ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete
