import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaves
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevels

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunSelection
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTreeSetup (capBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevels (depth_le prefix_nat prefix_bounds)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLevelSetup (guard)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsOwner (owner ownerCost OwnerResult)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRows (owners)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame no_stores slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunReturn (SavedAt savedReg savedAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (cell)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private capPointer digitPointer leafBase from
  ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (ownerAddr leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgDigit (digitAddr)

set_option maxRecDepth 22000
set_option maxHeartbeats 2500000
set_option maxErrors 8

abbrev treeScratch : List (Nat × Nat) := hashFrame ++ [(0xfff168, 0xfff440)]
abbrev scratch : List (Nat × Nat) := treeScratch ++ [(0xfff478, 0xfff490)]

abbrev prefixFrame (r : Fin 12) (track : Prop) [Decidable track] : List (Nat × Nat) :=
  if track then [((prefixSlot r 0).toNat, (prefixSlot r (rowDepth r.val + guard r)).toNat)] else []

abbrev frame (r : Fin 12) (track : Prop) [Decidable track] : List (Nat × Nat) :=
  scratch ++ prefixFrame r track

structure Prefixes (s : MachineState) (r : Fin 12) (x : OwnerResult r.val) : Prop where
  edges : ∀ j : Fin (rowDepth r.val), SlotAt s (prefixSlot r (j.val + guard r)) (x.edgeNodes j)
  guardNode : rowHasGuard r.val = true → SlotAt s (prefixSlot r 0) x.guardNode

theorem prefix_frame {s t : MachineState} {r : Fin 12} {x : OwnerResult r.val}
    {ranges : List (Nat × Nat)} (hx : Prefixes s r x) (hm : MemEqOutside ranges s t)
    (hout : ∀ j < rowDepth r.val + guard r, ∀ rg ∈ ranges,
      (prefixSlot r j).toNat + 24 ≤ rg.1 ∨ rg.2 ≤ (prefixSlot r j).toNat) :
    Prefixes t r x := by
  constructor
  · intro j
    have hj : j.val + guard r < rowDepth r.val + guard r := Nat.add_lt_add_right j.isLt _
    exact slot_frame (prefix_bounds r _ hj).1 (hx.edges j) hm (hout _ hj)
  · intro hg
    have hj : 0 < rowDepth r.val + guard r := by simp [SignBgsRunLevelSetup.guard, hg]
    exact slot_frame (prefix_bounds r _ hj).1 (hx.guardNode hg) hm (hout _ hj)

private theorem data_kept {s t : MachineState}
    (hm : MemEqOutside [(0xfff170, 0xfff440)] s t) :
    ∀ a : Word, a.toNat < 0xfff170 ∨ 0xfff440 ≤ a.toNat → t.getMem a = s.getMem a :=
  fun a h => hm a (by simpa using h)

private theorem cap_value (s : MachineState) (r : Fin 12) (j : Nat) (hj : j ≤ 4)
    (hr : RodataAt signImage s) :
    s.getByte (capBase r + BitVec.ofNat 64 j) = BitVec.ofNat 8 (rowCap r.val j) := by
  rw [show capBase r + BitVec.ofNat 64 j = BitVec.ofNat 64 (0xfffb24 + 5 * shape r.val + j) from
    (bv_ofNat_add _ _)]
  exact cap_table s hr r ⟨j, by omega⟩

private theorem leaf_digit (d : HMsgDecoded) (r : Fin 12) :
    (selection d).digit r.val (rowDepth r.val) ≤ rowCap r.val (rowDepth r.val) := by
  by_cases hg : rowHasGuard r.val = true
  · refine digit_le d r ⟨rowDepth r.val, ?_⟩
    change rowDepth r.val < rowDepth r.val + (if rowHasGuard r.val then 1 else 0)
    rw [if_pos hg]
    exact Nat.lt_succ_self _
  · have hz : (SignDecodeHMsgFields.selectedDigits d r).getD (rowDepth r.val) 0 = 0 := by
      fin_cases r <;> simp only [SignDecodeHMsgFields.selectedDigits, rowDepth] at * <;>
        first | contradiction | rfl
    rw [digit_eq, hz]
    exact Nat.zero_le _

private theorem keep_saved {s t caller : MachineState} {r : Fin 12} {o ow : Nat}
    (hs : SavedAt s caller signStack)
    (hm : MemEqOutside (SignBgsRunLevels.frame r (rowDepth r.val) (o = ow)) s t) :
    SavedAt t caller signStack := by
  have hw : rowDepth r.val + guard r ≤ 5 := by fin_cases r <;> decide
  have ho : prefixOffset r ≤ 45 := by fin_cases r <;> decide
  apply SavedAt.of_frame hs hm
  intro i
  have hi : 0xfff3d8 ≤ (savedAddr signStack i).toNat ∧ (savedAddr signStack i).toNat < 0xfff440 :=
    by fin_cases i <;> decide
  by_cases ht : o = ow <;>
    simp only [SignBgsRunLevels.frame, SignBgsRunLevels.scratch, hashFrame, ht, if_true, if_false,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] <;>
    (rintro rg (rfl | rfl | rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;>
      first | omega | (rw [prefix_nat r (guard r + rowDepth r.val) (by omega)]; omega))

def Post (s : MachineState) (r : Fin 12) (o ow : Nat)
    (t : MachineState) (x : OwnerResult r.val) (c : ExecCost) : Prop :=
  t.pc = s.getReg .x1 ∧ t.getReg .x2 = signStack ∧
  (∀ i, t.getReg (savedReg i) = s.getReg (savedReg i)) ∧ SlotAt t rootBuffer x.root ∧
  (o = ow → Prefixes t r x) ∧ MemEqOutside (frame r (o = ow)) s t ∧
  c.cycles ≤ 201000 ∧ c.blocks = ownerCost r.val ∧ c.calls = ownerCost r.val

theorem run (s : MachineState) (r : Fin 12) (o : Nat) (d : HMsgDecoded) (seed : Node)
    (next : Word) (child : Nat → NodeC)
    (ho : o < owners r.val) (hpc : s.pc = sign_pc_bgs_tree) (hsp : s.getReg .x2 = signStack)
    (hra : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1)
    (h10 : s.getReg .x10 = rootBuffer) (h11 : s.getReg .x11 = BitVec.ofNat 64 r.val)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 o) (h13 : s.getReg .x13 = digest)
    (h14 : s.getReg .x14 = next) (h15 : s.getReg .x15 = prefixSlot r 0)
    (hseed0 : s.getMem 0#64 = seed.1) (hseed1 : s.getMem 8#64 = seed.2)
    (hdata : RodataAt signImage s) (hdec : SignDecodeHMsgFields.At s d)
    (hx : ∀ j < 2 ^ rowDepth r.val, if next = 0#64 then child j = zeroNodeC else
      let q := (next + BitVec.ofNat 64 (384 * (o % 16))) + BitVec.ofNat 64 (24 * j)
      SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt s q (child j)) :
    let sel := selection d
    SimRun signImage s (owner seed (BitVec.ofNat 64 d.pos.val) r.val o
      (sel.leaf r.val) (sel.digit r.val) (o == sel.owner r.val) child) 56000
      (Post s r o (sel.owner r.val)) := by
  let sel := selection d
  let ow := sel.owner r.val
  let lf := sel.leaf r.val
  let digit := sel.digit r.val
  let ta := BitVec.ofNat 64 d.pos.val
  let p := next + BitVec.ofNat 64 (384 * (o % 16))
  let out := prefixSlot r 0
  let n := 2 ^ rowDepth r.val
  have hn : n ≤ 16 := by fin_cases r <;> decide
  have hrdepth := depth_le r
  have hown : owners r.val ≤ 256 := by unfold owners; split <;> decide
  have ho' : o < 256 := by omega
  have how : ow < 256 := lt_of_lt_of_le (owner_lt d r) hown
  have hlf : lf < n := leaf_lt d r
  have hwidth : rowDepth r.val + guard r ≤ 5 := by fin_cases r <;> decide
  have hwpos : 0 < rowDepth r.val + guard r := by fin_cases r <;> decide
  obtain ⟨hOut, hOutLo, hOutHi⟩ := prefix_bounds r 0 hwpos
  change 0x2000 ≤ out.toNat at hOutLo
  change out.toNat + 24 ≤ 0x2498 at hOutHi
  let u := treeEntry.res.toState s
  obtain ⟨henter, hupc, husp, hur, hud, huret, husave, hunext, huowner, huMem⟩ := enter_tree s hpc hsp
  have hclass := SignBgsRunTreeSetup.entry_classifies s r h11
  have huByte (a : Word) (ha : 0xfff440 ≤ (alignToDword a).toNat) : u.getByte a = s.getByte a := by
    unfold MachineState.getByte
    rw [data_kept huMem _ (.inr ha)]
  obtain ⟨v, nk, nc, hprep, hnk, hnc, hv, hvMem, hvSave⟩ := SignBgsRunTreeSetup.prepare u r o ow next
    ho' how hupc husp (hur.trans h11) (hud.trans h13) (huowner.trans h12) (hunext.trans h14)
    ((huByte _ (by fin_cases r <;> decide)).trans (owner_byte hdec r)) hclass
  have hBefore : MemEqOutside [(0xfff170, 0xfff440)] s v :=
    huMem.trans (SignBgsRunMem.single_range hvMem (by decide) (by decide))
  have hvByte (a : Word) (ha : 0xfff440 ≤ (alignToDword a).toNat) : v.getByte a = s.getByte a := by
    unfold MachineState.getByte
    rw [data_kept hBefore _ (.inr ha)]
  have hSave : v.getMem 0xfff1b0#64 = out := hvSave.trans (husave.trans h15)
  have hc : SignBgsRunLeaf.Cursor v r o 0 next p ta :=
    ⟨hv.pc, hv.stack, hv.depth, hv.radix, hv.round, hv.leaf, hv.answer, hv.leafOffset,
      hv.nextChild, hv.digestReg, hv.slot, hv.counter, hv.mask, hv.header, hv.nextMem,
      (data_kept hBefore _ (by decide)).trans hdec.pos⟩
  have hguard (b : Bool) (hb : r = SignBgsRunGuardStop.round b) :
      SignBgsRunGuardLeaf.Inputs v b o ow lf (digit (rowDepth r.val)) out seed := by
    subst r
    refine ⟨(data_kept hBefore _ (by decide)).trans hseed0, (data_kept hBefore _ (by decide)).trans hseed1,
      hv.owner, hv.selectedOwner, hv.roundDigest, (hvByte _ (by cases b <;> decide)).trans (leaf_byte hdec _),
      ?_, ?_, hv.guardDigit, ?_, hv.digestMem, hSave⟩
    · exact hv.guardCap.trans (by cases b <;> rfl)
    · rw [hvByte _ (by cases b <;> decide)]
      rw [show capPointer b = capBase (SignBgsRunGuardStop.round b) +
        BitVec.ofNat 64 (rowDepth (SignBgsRunGuardStop.round b).val) by cases b <;> rfl]
      exact cap_value s _ _ (depth_le _) hdata
    · exact (hvByte _ (by cases b <;> decide)).trans (digit_byte hdec
        (SignBgsRunGuardStop.round b) ⟨_, by cases b <;> decide⟩)
  have hx' (j : Nat) (hj : j < n) : if next = 0#64 then child j = zeroNodeC else
      let q := p + BitVec.ofNat 64 (24 * j)
      SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt v q (child j) := by
    have hh := hx j hj
    by_cases hz : next = 0#64
    · simpa only [if_pos hz] using hh
    · simp only [if_neg hz] at hh ⊢
      obtain ⟨hp, hlo, hhi, hx⟩ := hh
      let q := p + BitVec.ofNat 64 (24 * j)
      change 0x5000 ≤ q.toNat at hlo
      change q.toNat + 24 ≤ 0x8000 at hhi
      exact ⟨hp, hlo, hhi, slot_frame hp hx hBefore (by
        change ∀ rg ∈ [(0xfff170, 0xfff440)], q.toNat + 24 ≤ rg.1 ∨ rg.2 ≤ q.toNat
        simp
        omega)⟩
  have hLeaf := SignBgsRunLeaves.run v r seed o ow lf (digit (rowDepth r.val)) next p ta out child
    ho' how hlf (leaf_digit d r) hOutLo (by omega) hOut hc hguard hx'
  have hsim : SimRun signImage s (owner seed ta r.val o lf digit (o == ow) child)
      ((26 + nk + n * 1072) + (12 + (rowDepth r.val * 9400 + 2) + 22)) (Post s r o ow) := by
    unfold owner
    refine (SimRun.steps_then (henter.trans hprep) hLeaf).bind_accumulate (m₂ := 12 + (rowDepth r.val * 9400 + 2) + 22) ?_
    rintro w leaves c₁ ⟨cl, ⟨hw, hwNodes, hwGuard, hwMem, hwcy, hwb, hwa⟩, _, rfl⟩ _
    obtain ⟨hexit, hqPc, hqRegs, hqMem⟩ := SignBgsRunLeaves.finish w r o next _ ta hw
    let q := SignBgsRunLeafInput.leafBranch.res.toState w
    have hwKeep (a : Word) (ha : 0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff210 ∨ 0xfff3d8 ≤ a.toNat) :
        w.getMem a = v.getMem a := by
      apply hwMem
      by_cases ht : o = ow <;>
        simp only [SignBgsRunLeaves.frame, SignBgsRunLeaves.scratch, hashFrame, ht, if_true, if_false,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] <;>
        (rintro rg (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega)
    obtain ⟨hprime, hzPc, hzSp, hzRem, hzDepth, hzMult, hzMerge, hzEdge, hzSavedDepth, hzMem⟩ :=
      SignBgsRunLevelSetup.prime q r o ho' hqPc ((hqRegs _ (by decide)).trans hw.stack)
        ((hqRegs _ (by decide)).trans hw.depth) ((hqMem _).trans hw.header)
    let z := SignBgsRunLevelSetup.primeBlock.res.toState q
    have hzKeep (a : Word) (ha : a.toNat < 0xfff178 ∨
        0xfff190 ≤ a.toNat ∧ a.toNat < 0xfff1a8 ∨ 0xfff1b0 ≤ a.toNat) :
        z.getMem a = w.getMem a := by
      refine (hzMem _ ?_).trans (hqMem _)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro rg (rfl | rfl) <;> simp only [Prod.fst, Prod.snd] <;> omega
    have hzByte (a : Word) (ha : 0xfff440 ≤ (alignToDword a).toNat) :
        z.getByte a = s.getByte a := by
      unfold MachineState.getByte
      rw [hzKeep _ (by omega), hwKeep _ (by omega), data_kept hBefore _ (by omega)]
    have hzByte' (j : Nat) (hj : j < rowDepth r.val) :
        z.getByte (digitAddr r.val j) = BitVec.ofNat 8 (digit j) := by
      have hj' : j < 4 := by omega
      rw [hzByte _ (by fin_cases r <;> interval_cases j <;> decide)]
      exact digit_byte hdec r ⟨j, by unfold width; omega⟩
    have hReady : SignBgsRunLevels.Ready z r o ow (rowDepth r.val) lf digit ta := by
      refine ⟨hzPc, hzSp, hzRem, hzDepth, ?_, ?_, ⟨?_, hzMult, hzMerge, hzEdge, ?_, ?_, ?_,
        hzSavedDepth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzByte'⟩⟩
      · exact (hqRegs .x20 (by decide)).trans hw.answer
      · exact (hqRegs .x24 (by decide)).trans hw.digestReg
      · exact (hzKeep _ (by decide)).trans hw.pos
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.digits)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.caps)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.guardFlag)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hSave)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.roundDigest)
      · exact (hzKeep _ (by decide)).trans hw.mask
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.selectedOwner)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.digestMem)
      · exact (hzKeep _ (by decide)).trans ((hwKeep _ (by decide)).trans hv.owner)
      · exact (hzByte _ (by fin_cases r <;> decide)).trans (leaf_byte hdec r)
      · intro j hj
        have hj' : j < 4 := by omega
        exact (hzByte _ (by fin_cases r <;> interval_cases j <;> decide)).trans
          (cap_value s r j (by omega) hdata)
    have hzNodes (j : Fin n) : SlotAt z (nodeSlot j.val) (leaves j).1 := by
      have hj := j.isLt
      have hkeep (a : Word) (ha : 0xfff1b0 ≤ a.toNat) := hzKeep a (.inr (.inr ha))
      have he : (nodeSlot j.val).toNat = 0xfff258 + 24 * j.val := bv_ofNat_toNat_of_lt (by omega)
      have hp := SignBgsRunLeafStore.nodeSlot_valid j.val (by omega)
      apply slot_frame hp (hwNodes j) ((no_stores hqMem _).trans hzMem)
      simp [he]
      omega
    have hRun := SignBgsRunLevels.run z r o ow (rowDepth r.val) lf digit ta (fun j => (leaves j).1)
      ho' how le_rfl hlf (fun j hj => digit_le d r ⟨j, by unfold width; omega⟩) hReady hzNodes
    change SimRun signImage w (SignBgsOwner.levels ta r.val o lf digit (o == ow) (rowDepth r.val)
      (fun j => (leaves j).1) >>= pure ∘
        (fun x => (⟨x.1, (cell leaves lf).2, x.2⟩ : OwnerResult r.val))) _ _
    try rw [← map_eq_bind_pure_comp]
    refine ((SimRun.steps_then (hexit.trans hprime) hRun).map
      (fun x => (⟨x.1, (cell leaves lf).2, x.2⟩ : OwnerResult r.val))).then_steps_var (M := 22) ?_
    rintro y x c₂ ⟨⟨root, edges⟩, ⟨ct, ⟨hypc, hysp, hyRoot, hyEdges, hyMem, hycy, hyb, hya⟩, _, rfl⟩, rfl⟩ _
    have hzPres (a : Word) (ha : a.toNat = 0xfff170 ∨ 0xfff3d8 ≤ a.toNat) : z.getMem a = u.getMem a :=
      (hzKeep _ (by omega)).trans ((hwKeep _ (by omega)).trans (hvMem _ (by simp; omega)))
    have hzSaved : SavedAt z s signStack := by
      intro i
      exact (hzPres _ (by right; fin_cases i <;> decide)).trans (SignBgsRunReturn.tree_saved s i)
    have hySaved := keep_saved hzSaved hyMem
    have hyRet : y.getMem treeStack = rootBuffer := by
      have hEnd : (prefixSlot r (guard r + rowDepth r.val)).toNat ≤ 0x2498 := by
        fin_cases r <;> decide
      have he := hyMem treeStack (by
        by_cases ht : o = ow <;>
          simp [treeStack, SignBgsRunLevels.frame, SignBgsRunLevels.scratch, hashFrame, ht]
        all_goals omega)
      exact he.trans ((hzPres _ (by decide)).trans (huret.trans h10))
    obtain ⟨hret, hpc, htSp, hregs, hroot, hf⟩ :=
      SignBgsRunReturn.finish_tree y s root hypc hysp hsp hyRet hySaved hyRoot hra
    let t := SignBgsRunReturn.treeReturn.res.toState (SignBgsRunReturn.treeCopy.res.toState y)
    have hprefix : o = ow → Prefixes t r ⟨root, (cell leaves lf).2, edges⟩ := by
      intro he
      constructor
      · intro j
        have hh := j.isLt
        obtain ⟨hp, hl, hr⟩ := prefix_bounds r (j.val + guard r) (by omega)
        exact slot_frame hp (hyEdges he j) hf (by simp; omega)
      · intro hg
        have hgs := hwGuard hg he
        have hyGuard : SlotAt y out (leaves ⟨lf, hlf⟩).2 := by
          apply slot_frame hOut hgs (((no_stores hqMem _).trans hzMem).append hyMem)
          have he0 : guard r = 1 := by simp [SignBgsRunLevelSetup.guard, hg]
          have he1 : (prefixSlot r (guard r)).toNat = (prefixSlot r 0).toNat + 24 := by
            rw [prefix_nat r (guard r) (by omega), prefix_nat r 0 (by decide), he0]
            omega
          have hoLo : 0x2000 ≤ (prefixSlot r 0).toNat := hOutLo
          have hoHi : (prefixSlot r 0).toNat + 24 ≤ 0x2498 := hOutHi
          simp [SignBgsRunLevels.frame, SignBgsRunLevels.scratch, hashFrame, he, out, he1]
          omega
        change SlotAt t out (cell leaves lf).2
        change SlotAt t out (leaves ⟨lf % n, _⟩).2
        rw [show (⟨lf % n, Nat.mod_lt _ (by positivity)⟩ : Fin n) = ⟨lf, hlf⟩ from
          Fin.ext (Nat.mod_eq_of_lt hlf)]
        exact slot_frame hOut hyGuard hf (by
          change ∀ rg ∈ [(0xfff478, 0xfff490)], out.toNat + 24 ≤ rg.1 ∨ rg.2 ≤ out.toNat
          simp
          omega)
    have hwide (rg : Nat × Nat) (hl : 0xfff168 ≤ rg.1) (hh : rg.2 ≤ 0xfff440) :
        ∃ b ∈ frame r (o = ow), b.1 ≤ rg.1 ∧ rg.2 ≤ b.2 :=
      ⟨(0xfff168, 0xfff440), by simp [frame, scratch, treeScratch, hashFrame], hl, hh⟩
    have hbase (rg : Nat × Nat) (hrg : rg ∈ hashFrame) :
        ∃ b ∈ frame r (o = ow), b.1 ≤ rg.1 ∧ rg.2 ≤ b.2 :=
      ⟨rg, by simp only [frame, scratch, treeScratch, List.mem_append]; exact .inl (.inl (.inl hrg)),
        le_rfl, le_rfl⟩
    have hprefixRange {rg : Nat × Nat} (he : o = ow)
        (hl : (prefixSlot r 0).toNat ≤ rg.1)
        (hh : rg.2 ≤ (prefixSlot r (rowDepth r.val + guard r)).toNat) :
        ∃ b ∈ frame r (o = ow), b.1 ≤ rg.1 ∧ rg.2 ≤ b.2 :=
      ⟨((prefixSlot r 0).toNat, (prefixSlot r (rowDepth r.val + guard r)).toNat),
        by simp [frame, prefixFrame, he], hl, hh⟩
    have hleafWide : MemEqOutside (frame r (o = ow)) v w := by
      apply widen_frame hwMem
      intro rg hrg
      simp only [SignBgsRunLeaves.frame, SignBgsRunLeaves.scratch, List.mem_append,
        List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with ((h | rfl | rfl) | rfl) | h
      · exact hbase _ (by simpa only [hashFrame, List.mem_cons, List.not_mem_nil, or_false] using h)
      · exact hwide _ (by decide) (by decide)
      · exact hwide _ (by decide) (by decide)
      · exact hwide _ (by decide) (by decide)
      · by_cases he : o = ow
        · simp only [if_pos he, List.mem_singleton] at h
          subst rg
          apply hprefixRange he le_rfl
          dsimp [out]
          rw [prefix_nat r 0 (by decide), prefix_nat r _ hwidth]
          omega
        · simp [he] at h
    have hlevelWide : MemEqOutside (frame r (o = ow)) z y := by
      apply widen_frame hyMem
      intro rg hrg
      simp only [SignBgsRunLevels.frame, SignBgsRunLevels.scratch, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with (h | rfl | rfl) | h
      · exact hbase _ (by simpa only [hashFrame, List.mem_cons, List.not_mem_nil, or_false] using h)
      · exact hwide _ (by decide) (by decide)
      · exact hwide _ (by decide) (by decide)
      · by_cases he : o = ow
        · simp only [if_pos he, List.mem_singleton] at h
          subst rg
          refine hprefixRange he ?_ (by rw [Nat.add_comm])
          rw [prefix_nat r 0 (by decide), prefix_nat r (guard r) (by omega)]
          omega
        · simp [he] at h
    have hbeforeWide : MemEqOutside (frame r (o = ow)) s v := by
      apply widen_frame hBefore
      simp only [List.mem_singleton, forall_eq]
      exact hwide (0xfff170, 0xfff440) (by decide) (by decide)
    have hprimeWide : MemEqOutside (frame r (o = ow)) w z := by
      apply widen_frame ((no_stores hqMem _).trans hzMem)
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro rg (rfl | rfl | rfl | rfl)
      all_goals exact hwide _ (by decide) (by decide)
    have hretWide : MemEqOutside (frame r (o = ow)) y t := by
      apply widen_frame hf
      simp only [List.mem_singleton, forall_eq]
      exact ⟨(0xfff478, 0xfff490), by simp [frame, scratch], le_rfl, le_rfl⟩
    have hframe := (((hbeforeWide.trans hleafWide).trans hprimeWide).trans hlevelWide).trans hretWide
    refine ⟨22, 22, t, le_rfl, hret, hpc, htSp.trans hsp, hregs, hroot, hprefix, hframe, ?_, ?_, ?_⟩
    · dsimp [ExecCost.add]; omega
    · simp [ExecCost.add, hwb, hyb, ownerCost, n]
    · simp [ExecCost.add, hwa, hya, ownerCost, n]
  exact hsim.conseq (by omega) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTree
