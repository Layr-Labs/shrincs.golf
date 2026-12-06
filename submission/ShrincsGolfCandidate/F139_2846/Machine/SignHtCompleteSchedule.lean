import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterMain

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteSchedule

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec Wire
open Rv Base Images AutoLayout SignGlue SignHtOuter
open SignStart (stack)
open SignDecodeHMsgEntry (digest)

open private mem_of_eq from ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterFinishLayer
open private tail last third second schedule_eq last_eq from
  ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterMain

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- Subroutine refinements for the outer schedule on initialized signer states. -/
structure Subroutines : Prop where
  prepare_factorials :
    ∀ s : MachineState, s.pc = sign_pc_prepare_factorials → RodataAt signImage s →
      ∃ k c t, k ≤ 100_000 ∧ c ≤ 100_000 ∧ Steps signImage s k c t ∧
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ FactorialsAt t ∧
        RegsPreserved calleeClobbers s t ∧ MemEqOutside factorialRange s t
  wots_leaf : LeafRun
  unrank_wots : UnrankRun
  wots_prefix : PrefixRun
  xmss_sign_tree : TreeRun

private theorem sibling_run (leaf : LeafRun) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (h : Cursor s seed a l used child) :
    SimRun signImage s (siblingNode seed a l) 1_000_040 (fun t node c =>
      BeforeDivide t seed a l used child node ∧
      MemEqOutside beforeDivideFrame s t ∧ c.cycles ≤ 1_000_040) := by
  let pos := position a
  obtain ⟨u, hsu, hup, huSel, huSp, huAuthHi, huReg, hum⟩ :=
    select s l pos (digestOf a).pos.isLt h.head h.live.sp h.live.pos h.live.rodata
  have hu := h.live.of_frame (widen hum (by decide)) (StackKeep.of_frame hum (by decide))
    huSp ((huReg _ (by decide)).trans h.live.answerPtr) ((huReg _ (by decide)).trans h.live.queryPtr)
  have hc := h.child.of_regs huReg (by decide) (by decide) (by decide) (by decide)
  by_cases ht : l = 3
  · have hp : u.pc = 0x1344#64 := by simpa [headerStop, ht] using hup
    rw [siblingNode, if_pos ht]
    refine (SimRun.of_steps_val (topNode a) hsu).conseq (by decide) ?_
    rintro t n c ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hp, hu, huSel, hc, (huReg _ (by decide)).trans h.topLo, huAuthHi.trans h.topHi, fun _ => rfl⟩,
      widen hum (by decide), by decide⟩
  · have hp : u.pc = 0x1318#64 := by simpa [headerStop, ht] using hup
    obtain ⟨huv, hvRa, hvArg, hvReg, hvMem⟩ := sibling_call u l pos hp hu.sp huSel
    let v := siblingBlock.res.toState u
    have hVmem : MemEqOutside ([] : List (Nat × Nat)) u v := fun _ _ => rfl
    have hv := hu.of_frame (widen hVmem (by decide)) (StackKeep.of_mem hvMem)
      hvArg.sp ((hvReg _ (by decide)).trans hu.answerPtr) ((hvReg _ (by decide)).trans hu.queryPtr)
    have hvSel := huSel.of_frame hvReg (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp only [MachineState.getMem, hvMem]) (by simp only [MachineState.getMem, hvMem])
    have hvChild := hc.of_regs hvReg (by decide) (by decide) (by decide) (by decide)
    have hlf : htLeafIdx pos l ^^^ 1 < 4096 := Nat.xor_lt_two_pow (leaf_bound pos l) (by decide : 1 < 2 ^ 12)
    have hTree := htTreeAddr_toNat_lt pos (digestOf a).pos.isLt l
    have hLeaf := leaf v seed l (htLeafIdx pos l ^^^ 1) (treeWord pos l)
      hlf hTree hv.seed hvArg
    rw [siblingNode, if_neg ht]
    refine (SimRun.steps_then (hsu.trans huv) (hLeaf.then_steps_var (M := 1)
      (Q := fun t node c => BeforeDivide t seed a l used child node ∧
        MemEqOutside beforeDivideFrame s t ∧ c.cycles ≤ 1_000_001) ?_)).conseq (by decide) ?_
    · rintro w node d ⟨hwp, hlo, hhi, hwReg, hwMem, hd⟩ _
      have hwp' : w.pc = 0x1340#64 := hwp.trans (by rw [hvRa]; rfl)
      obtain ⟨hwt, htp, htLo, htReg, htMem⟩ := save_low w hwp'
      let t := lowBlock.res.toState w
      have hwr := hv.of_frame (widen hwMem (by decide)) (StackKeep.of_frame hwMem (by decide))
        ((hwReg _ (by decide)).trans hv.sp) ((hwReg _ (by decide)).trans hv.answerPtr)
        ((hwReg _ (by decide)).trans hv.queryPtr)
      have hws := hvSel.of_frame hwReg (by decide) (by decide) (by decide) (by decide) (by decide)
        (hwMem _ (by decide)) (hwMem _ (by decide))
      have htFrame := hwr.of_frame (fun _ _ => by simp only [MachineState.getMem, htMem])
        (StackKeep.of_mem htMem) ((htReg _ (by decide)).trans hwr.sp)
        ((htReg _ (by decide)).trans hwr.answerPtr) ((htReg _ (by decide)).trans hwr.queryPtr)
      have htSel := hws.of_frame htReg (by decide) (by decide) (by decide) (by decide) (by decide)
        (by simp only [MachineState.getMem, htMem]) (by simp only [MachineState.getMem, htMem])
      refine ⟨1, 1, t, le_rfl, hwt, ⟨htp, htFrame, htSel,
        (hvChild.of_regs hwReg (by decide) (by decide) (by decide) (by decide)).of_regs htReg
          (by decide) (by decide) (by decide) (by decide), htLo.trans hlo,
        (htReg _ (by decide)).trans hhi, fun h => False.elim (ht h)⟩, ?_, ?_⟩
      · intro p hp
        rw [show t.getMem p = w.getMem p from rfl]
        exact (widen hwMem (by decide : Covers leafFrame beforeDivideFrame) p hp).trans
          ((hVmem p (by simp)).trans (widen hum (by decide) p hp))
      · simp only [ExecCost.add]; omega
    · rintro t node c ⟨d, ⟨hpre, hmem, hcycles⟩, _, rfl⟩ _
      exact ⟨hpre, hmem, by simp only [ExecCost.add]; omega⟩

private theorem unrank (run : UnrankRun) (s : MachineState) (seed : Node) (a : Accepted)
    (l : Fin 4) (used : Nat) (node : NodeM) (j : Nat) (dig : BitVec 256)
    (h : HitAt s a l used node j dig) (hLive : Persistent s seed a used)
    (child : BitVec 256) (hCh : ChildAt s child) :
    ∃ k c t, k ≤ 10_000_304 ∧ c ≤ 10_000_304 ∧ Steps signImage s k c t ∧
      Unranked t seed a l used node j dig ∧ LayerChange l s t ∧ ChildAt t child := by
  obtain ⟨k, u, hk, hsu, huRa, huA, huLeaf, huSig, huLayer, hu8, huStep, huReg, huMem, hctr⟩ :=
    hit s l (position a) j (digestLimit l used) dig h.pc h.bound (limit_bound l used)
      hLive.sp hLive.answerPtr h.layer h.leaf h.counter h.limit h.stride h.offset h.answer h.accepted hLive.rodata
  have hu := hLive.of_frame (widen huMem (by decide)) (StackKeep.of_frame huMem (by decide))
    huA.sp hu8 ((huReg _ (by decide)).trans hLive.queryPtr)
  obtain ⟨k', c', t, hk', hc', hut, htp, hD, htReg, htMem⟩ :=
    run u l (wotsRank l dig) huA hu.factorials hu.rodata
  have hm := (widen huMem (by fin_cases l <;> decide : Covers hitFrame (layerRanges l))).trans
    (widen htMem (by fin_cases l <;> decide))
  have hl := hu.of_frame (widen htMem (by decide)) (StackKeep.of_frame htMem (by decide))
    ((htReg _ (by decide)).trans hu.sp) ((htReg _ (by decide)).trans hu.answerPtr)
    ((htReg _ (by decide)).trans hu.queryPtr)
  have hc := counters_of_frame htMem (by decide)
  refine ⟨k+k', k+c', t, by omega, by omega, hsu.trans hut, ⟨hl, htp.trans (by rw [huRa]; rfl),
    (htReg _ (by decide)).trans huLayer, (htReg _ (by decide)).trans huLeaf,
    (htReg _ (by decide)).trans ((huReg _ (by decide)).trans h.tree),
    (htReg _ (by decide)).trans huSig, hD, (htReg _ (by decide)).trans ((huReg _ (by decide)).trans h.counter),
    (htMem _ (by decide)).trans huStep, (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.len),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.last),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.authLow),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.authHigh), ?_, ?_⟩, ⟨hm, ?_⟩,
    (hCh.of_regs huReg (by decide) (by decide) (by decide) (by decide)).of_regs htReg
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact quotient_of_frame
      (quotient_of_frame h.quot huMem (by fin_cases l <;> decide) (by fin_cases l <;> decide))
      htMem (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  · exact (hc l).trans (by simpa only [if_pos rfl, if_true] using hctr l)
  · intro i hi
    exact (hc i).trans (by simpa only [if_neg hi] using hctr i)

private theorem complete_lower (run : TreeRun) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (node : NodeM) (j : Nat) (dig : BitVec 256)
    (hl : l ≠ 3) (hj : j < 2 ^ 64) (h : Unranked s seed a l used node j dig) :
    SimRun signImage s (SignHtLower.complete seed (position a) l node j dig) 2_000_000_050
      (CompletePost s · seed a l used j · ·) := by
  obtain ⟨u, hsu, hup, huTop, huReg, huMem⟩ := route s l h.pc h.layer
  rw [if_neg hl] at hup
  obtain ⟨v, huv, hvRa, hvTree, hvIdx, hvReg, hvMem⟩ :=
    lower_call u l (position a) node hup ((huReg _ (by decide)).trans h.live.sp)
      ((huReg _ (by decide)).trans h.layer) ((huReg _ (by decide)).trans h.leaf)
      ((huReg _ (by decide)).trans h.tree)
      (by simpa only [MachineState.getMem, huMem] using h.authLow)
      (by simpa only [MachineState.getMem, huMem] using h.authHigh)
  have hm : v.mem = s.mem := hvMem.trans huMem
  have hvLive := h.live.of_frame (mem_of_eq hm) (StackKeep.of_mem hm) hvTree.sp
    ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.live.answerPtr))
    ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.live.queryPtr))
  have hd : DigitsAt v l (wotsRank l dig) := by
    simpa only [DigitsAt, MachineState.getByte, MachineState.getMem, hm] using h.digits
  have hr := run v seed (position a) l node (wotsRank l dig) hl (digestOf a).pos.isLt
    hvLive.seed hvLive.rodata hd hvTree
  rw [complete_eq]
  let f := fun n : TreeNodes l => ((⟨n.chains, n.auth, carryQuot l node, j⟩ : HtLayerSig l), n.root)
  change SimRun signImage s (treeNodes seed (position a) l node (wotsRank l dig) >>= (pure ∘ f)) _ _
  rw [← map_eq_bind_pure_comp]
  refine (SimRun.steps_then (hsu.trans huv) ((hr.map f).then_steps_var (M := 26)
    (Q := fun t out c => CompletePost s t seed a l used j out c 2_000_000_029) ?_)).conseq (by decide) ?_
  · rintro w output d ⟨nodes, ⟨hwp, hWots, hAuth, hAns, hwReg, hwMem, hdTime⟩, rfl⟩ _
    have hwp' : w.pc = 0x1518#64 := hwp.trans (by rw [hvRa]; rfl)
    have hwLive := hvLive.of_frame (widen hwMem (by fin_cases l <;> decide))
      (StackKeep.of_frame hwMem (by fin_cases l <;> decide)) ((hwReg _ (by decide)).trans hvLive.sp)
      ((hwReg _ (by decide)).trans hvLive.answerPtr) ((hwReg _ (by decide)).trans hvLive.queryPtr)
    obtain ⟨hwx, hxp, hChild, hxMem, hxReg⟩ := load_root w nodes.root hwp' hwLive.answerPtr hAns
    let x := childBlock.res.toState w
    have hxLive := hwLive.of_frame (mem_of_eq hxMem) (StackKeep.of_mem hxMem)
      ((hxReg _ (by decide)).trans hwLive.sp) (show x.getReg .x8 = 0x1180#64 from rfl)
      ((hxReg _ (by decide)).trans hwLive.queryPtr)
    have hWMem : MemEqOutside (treeFrame l) s x :=
      (mem_of_eq hm).trans (hwMem.trans (mem_of_eq hxMem))
    have hxQuot := quotient_of_frame h.quot hWMem (by fin_cases l <;> decide) (by fin_cases l <;> decide)
    have hxCounter i := counters_of_frame hWMem (by fin_cases l <;> decide) i
    have hSlots : LayerAt x l (f nodes).1 := ⟨
      hWots, hAuth,
      hxQuot, (hxCounter l).trans h.ctr⟩
    have htC : x.getReg .x21 = word j :=
      (hxReg _ (by decide)).trans ((hwReg _ (by decide)).trans
        ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.counter)))
    have hhTop : x.getReg .x24 = 3#64 :=
      (hxReg _ (by decide)).trans ((hwReg _ (by decide)).trans ((hvReg _ (by decide)).trans huTop))
    have hh : SignedAt x seed a l used (f nodes).1 nodes.root :=
      ⟨hxLive, hxp, (hxReg _ (by decide)).trans ((hwReg _ (by decide)).trans hvIdx),
        hhTop, htC, (hWMem _ (by fin_cases l <;> decide)).trans h.step, hSlots, hChild⟩
    obtain ⟨t, hxt, hout, htMem⟩ := finish_iteration x seed a l used (f nodes).1 nodes.root hj hh
    refine ⟨26, 29, t, le_rfl, hwx.trans hxt, ⟨hout, rfl, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (widen hWMem (by fin_cases l <;> decide)).trans (widen htMem (by fin_cases l <;> decide))
    · intro i _
      exact (counters_of_frame htMem (by decide) i).trans (hxCounter i)
    · simp only [ExecCost.add]; omega
  · rintro t output c ⟨d, hdone, _, rfl⟩ _
    exact ⟨hdone.state, hdone.counter, hdone.mem, by have := hdone.time; simp only [ExecCost.add]; omega⟩


private theorem complete_top (run : PrefixRun) (s : MachineState) (seed : Node)
    (a : Accepted) (used j : Nat) (dig child : BitVec 256)
    (hj : j < 2 ^ 64) (h : Unranked s seed a 3 used (topNode a) j dig) (hc : ChildAt s child) :
    SimRun signImage s
      (SignHtTop.complete seed (position a) (topAuth a) j dig >>= fun layer => pure (layer, child))
      2_000_000_050 (CompletePost s · seed a 3 used j · ·) := by
  obtain ⟨u, hsu, hup, huTop, huReg, huMem⟩ := route s 3 h.pc h.layer
  obtain ⟨v, huv, hvRa, hvLeaf, hvIdx, hvReg, hvMem⟩ :=
    top_call u (position a) hup ((huReg _ (by decide)).trans h.live.sp)
      ((huReg _ (by decide)).trans h.sig) ((huReg _ (by decide)).trans h.layer)
      ((huReg _ (by decide)).trans h.leaf) ((huReg _ (by decide)).trans h.tree)
      (by simpa only [MachineState.getMem, huMem] using h.len)
      (by simpa only [MachineState.getMem, huMem] using h.last)
  have hm : v.mem = s.mem := hvMem.trans huMem
  have hvLive := h.live.of_frame (mem_of_eq hm) (StackKeep.of_mem hm) hvLeaf.sp
    ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.live.answerPtr))
    ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.live.queryPtr))
  have hvCh := (hc.of_regs huReg (by decide) (by decide) (by decide) (by decide)).of_regs hvReg
    (by decide) (by decide) (by decide) (by decide)
  have hd : DigitsAt v 3 (wotsRank 3 dig) := by
    simpa only [DigitsAt, MachineState.getByte, MachineState.getMem, hm] using h.digits
  have hr := run v seed (htLeafIdx (position a) 3) (treeWord (position a) 3)
    (wotsRank 3 dig) (leaf_bound _ _) (htTreeAddr_toNat_lt _ (digestOf a).pos.isLt 3) hvLive.seed hd hvLeaf
  rw [top_complete, bind_assoc]
  simp only [pure_bind]
  let f := fun n => (topSig a j n, child)
  change SimRun signImage s (_ >>= (pure ∘ f)) _ _
  rw [← map_eq_bind_pure_comp]
  refine (SimRun.steps_then (hsu.trans huv) ((hr.map f).then_steps_var (M := 23)
    (Q := fun t out c => CompletePost s t seed a 3 used j out c 2_000_000_029) ?_)).conseq (by decide) ?_
  · rintro w output d ⟨nodes, ⟨hwp, hWots, hwReg, hwMem, hdTime⟩, rfl⟩ _
    have hwp' : w.pc = 0x14f0#64 := hwp.trans (by rw [hvRa]; rfl)
    let x := w.setPC 0x1528#64
    have hwx := skip_root w hwp'
    have hWMem : MemEqOutside prefixFrame s x :=
      (mem_of_eq hm).trans hwMem
    have hwLive := hvLive.of_frame (widen hwMem (by decide)) (StackKeep.of_frame hwMem (by decide))
      ((hwReg _ (by decide)).trans hvLive.sp) ((hwReg _ (by decide)).trans hvLive.answerPtr)
      ((hwReg _ (by decide)).trans hvLive.queryPtr)
    have hxCounter i := counters_of_frame hWMem (by decide) i
    have hSlots : LayerAt x 3 (topSig a j nodes) := ⟨
      hWots,
      fun i => top_path w a hwLive.cached i,
      quotient_of_frame h.quot hWMem (by decide) (by decide),
      (hxCounter 3).trans h.ctr⟩
    have hh : SignedAt x seed a 3 used (topSig a j nodes) child :=
      ⟨hwLive.of_frame (mem_of_eq rfl) (StackKeep.of_mem rfl) hwLive.sp hwLive.answerPtr hwLive.queryPtr,
        rfl, (hwReg _ (by decide)).trans hvIdx,
        (hwReg _ (by decide)).trans ((hvReg _ (by decide)).trans huTop),
        (hwReg _ (by decide)).trans ((hvReg _ (by decide)).trans ((huReg _ (by decide)).trans h.counter)),
        (hWMem _ (by decide)).trans h.step, hSlots,
        (hvCh.of_regs hwReg (by decide) (by decide) (by decide) (by decide)).of_regs
          (setPC_regsPreserved [] w _) (by decide) (by decide) (by decide) (by decide)⟩
    obtain ⟨t, hxt, hout, htMem⟩ := finish_iteration x seed a 3 used (topSig a j nodes) child hj hh
    refine ⟨23, 26, t, le_rfl, hwx.trans hxt, ⟨hout, rfl, ⟨?_, ?_⟩, ?_⟩⟩
    · exact (widen hWMem (by decide)).trans (widen htMem (by decide))
    · intro i _
      exact (counters_of_frame htMem (by decide) i).trans (hxCounter i)
    · simp only [ExecCost.add]; omega
  · rintro t output c ⟨d, hdone, _, rfl⟩ _
    exact ⟨hdone.state, hdone.counter, hdone.mem, by have := hdone.time; simp only [ExecCost.add]; omega⟩

private theorem completion_run (hSub : Subroutines) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (node : NodeM) (j : Nat) (dig child : BitVec 256)
    (hn : l = 3 → node = topNode a) (hj : j < 2 ^ 64)
    (h : Unranked s seed a l used node j dig) (hc : ChildAt s child) :
    SimRun signImage s (completion seed a l node j dig child) 2_000_000_050
      (CompletePost s · seed a l used j · ·) := by
  by_cases hl : l = 3
  · subst l
    have hh := hn rfl
    subst node
    exact complete_top hSub.wots_prefix s seed a used j dig child hj h hc
  · simpa only [completion, dif_neg hl] using complete_lower hSub.xmss_sign_tree s seed a l used node j dig hl hj h

private theorem after_trial_run (hSub : Subroutines) (s t : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (node : NodeM) (child : BitVec 256)
    (r : Option (Nat × BitVec 256)) (d : ExecCost) (hu : used ≤ Kq)
    (hNode : l = 3 → node = topNode a) (h : TrialPost s t seed a l used node child r d) :
    SimRun signImage t (afterTrial seed a l node child r) 2_020_000_000
      (fun v res c => LayerDone s v seed a l used res (d.add c) 3_230_000_000) := by
  have hm := widen h.mem (by fin_cases l <;> decide : Covers (trialFrame l) (layerRanges l))
  have hcounts := counters_of_frame h.mem (by fin_cases l <;> decide)
  cases r with
  | none =>
    refine (SimRun.of_steps_val (none : Option (HtLayerSig l × BitVec 256)) (Steps.refl t)).conseq
      (Nat.zero_le _) ?_
    rintro u out c ⟨rfl, rfl, rfl⟩ _
    exact ⟨⟨hm, fun i _ => hcounts i⟩, by simp only [ExecCost.add]; have := h.time; omega, h.hit, h.live⟩
  | some found =>
    obtain ⟨j, dig⟩ := found
    have hd := h.hit
    obtain ⟨k, cyc, u, hk, hcy, htu, huU, huChange, huChild⟩ :=
      unrank hSub.unrank_wots t seed a l used node j dig hd h.live child h.rolled
    have hlim : digestLimit l used ≤ 7_067_620 := limit_bound l used
    have hj := hd.bound
    have hr := completion_run hSub u seed a l used node j dig child hNode (by omega) huU huChild
    change SimRun signImage t
      (completion seed a l node j dig child >>= (pure ∘ some)) _ _
    rw [← map_eq_bind_pure_comp]
    refine (SimRun.steps_then htu (hr.map some)).conseq (by omega) ?_
    rintro v out c ⟨dc, ⟨res, hc, rfl⟩, _, rfl⟩ _
    refine ⟨⟨(hm.trans huChange.mem).trans hc.mem.mem, ?_⟩, ?_, hc.state, ?_⟩
    · intro i hi
      exact (hc.mem.counter i hi).trans ((huChange.counter i hi).trans (hcounts i))
    · have h₁ := h.time
      have h₂ := hc.time
      simp only [ExecCost.add]
      omega
    · rw [hc.counter]
      exact used_bound _ _ _ hu hj

private theorem run_layer (hSub : Subroutines) (s : MachineState) (seed : Node)
    (a : Accepted) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (hu : used ≤ Kq) (h : Cursor s seed a l used child) :
    SimRun signImage s (layer seed a l used child) layerBudget (LayerDone s · seed a l used · ·) := by
  unfold layer
  have hr := sibling_run hSub.wots_leaf s seed a l used child h
  refine (hr.bind_accumulate (m₂ := trialBudget + 2_020_000_000)
    (P := fun t r c => LayerDone s t seed a l used r c) ?_).conseq (by decide) (fun _ _ _ hh _ => hh)
  rintro t node c ⟨hnode, hm, ht⟩ _
  have hs := search_from t seed a l used node child hu hnode
  refine hs.bind_accumulate (m₂ := 2_020_000_000)
    (P := fun w res d => LayerDone s w seed a l used res (c.add d)) ?_
  intro v r d htrial _
  refine (after_trial_run hSub t v seed a l used node child r d hu hnode.topNode_eq htrial).conseq le_rfl ?_
  intro w res e hout _
  refine ⟨⟨(widen hm (by fin_cases l <;> decide)).trans hout.effects.mem, ?_⟩, ?_, hout.result⟩
  · intro i hi
    exact (hout.effects.counter i hi).trans (counters_of_frame hm (by decide) i)
  · have hh := hout.time
    simp only [ExecCost.add] at *
    omega

attribute [local irreducible] SimRun SignHtOuter.layer SignHtPhase.layer SignHtTop.layer

private structure Returned (t : MachineState) (a : Accepted) (b : BgsSig)
    (res : Option SignHtSchedule.Layers) (c : ExecCost) (budget : Nat) : Prop where
  time : c.cycles ≤ budget
  sp : t.getReg .x2 = stack
  savedReturn : t.getMem 0xfff718#64 = 0x1008#64
  result : match res with
    | none => t.pc = 0x1564#64
    | some layers =>
      let sig := assemble a b layers
      t.pc = 0x1554#64 ∧ WireSlots.At t (sigParts sig) ∧ CtrInBounds sig ∧ RodataAt signImage t

private structure Fixed (s : MachineState) (sk : SecretKey) (msg : Message) (a : Accepted) (b : BgsSig) : Prop where
  frame : MainFrame s sk msg
  bgs : BgsSlots s b

private theorem run_then (hSub : Subroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (l : Fin 4) (used : Nat) (child : BitVec 256)
    (m cycles : Nat) (hUsed : used ≤ Kq) (h : Cursor s (skSeedOf sk) a l used child)
    (hs : Fixed s sk msg a b)
    (f : HtLayerSig l → BitVec 256 → OracleComp HashSpec (Option SignHtSchedule.Layers))
    (next : ∀ t sig root,
      Advanced t (skSeedOf sk) a l used sig root → used + sig.ctr / step l ≤ Kq →
      LayerChange l s t → Fixed t sk msg a b →
      SimRun signImage t (f sig root) m (fun u out d => Returned u a b out d cycles)) :
    SimRun signImage s (layer (skSeedOf sk) a l used child >>= tail l f) (layerBudget + m)
      (fun t out c => Returned t a b out c (3_300_000_000 + cycles)) := by
  refine (run_layer hSub s (skSeedOf sk) a l used child hUsed h).bind_accumulate (m₂ := m) ?_
  intro t r c hr _
  have mem := layer_outer hr.effects.mem
  have hsave := (mem _ (by decide)).trans hs.frame.savedReturn
  cases r with
  | none =>
    obtain ⟨hp, hl⟩ := hr.result
    refine (SimRun.of_steps_val (none : Option SignHtSchedule.Layers) (Steps.refl t)).conseq (Nat.zero_le _) ?_
    rintro u out d ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, hl.sp, hsave, hp⟩
    have := hr.time
    simp only [ExecCost.add]
    omega
  | some value =>
    obtain ⟨sig, root⟩ := value
    obtain ⟨ha, hu⟩ := hr.result
    obtain ⟨hf, _, hb, _⟩ := global_frame hs.frame h.live.cached hs.bgs h.live.pos ha.live.sp ha.live.answerPtr mem
    refine (next t sig root ha hu hr.effects ⟨hf, hb⟩).conseq le_rfl ?_
    intro u out d hd _
    refine ⟨?_, hd.sp, hd.savedReturn, hd.result⟩
    have := hr.time
    have := hd.time
    simp only [ExecCost.add]
    omega

private theorem run_last (hSub : Subroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1) (a₂ : HtLayerSig 2)
    (root : BitVec 256)
    (h₀ : LayerAt s 0 a₀) (h₁ : LayerAt s 1 a₁) (h₂ : LayerAt s 2 a₂)
    (h : Cursor s (skSeedOf sk) a 3 (a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2) root)
    (hu : a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (last (skSeedOf sk) a a₀ a₁ a₂ root
      (a₀.ctr / step 0 + a₁.ctr / step 1 + a₂.ctr / step 2)) layerBudget
      (fun t r c => Returned t a b r c 3_300_000_000) := by
  rw [last_eq]
  refine run_then hSub s sk msg a b 3 _ root 0 0 hu h hf _ ?_
  intro t a₃ r₃ ht hq htChange htF
  let all := SignHtSchedule.collect a₀ a₁ a₂ a₃
  have hLayers (l : Fin 4) : LayerAt t l (all l) := by
    fin_cases l
    · exact h₀.of_change htChange (by decide)
    · exact h₁.of_change htChange (by decide)
    · exact h₂.of_change htChange (by decide)
    · exact ht.slots
  have hCtr : CtrInBounds (assemble a b all) := hq
  refine (SimRun.of_steps_val (some all) (Steps.refl t)).conseq le_rfl ?_
  rintro t' res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨le_rfl, ht.live.sp, htF.frame.savedReturn, ht.pc,
    slots _ a b all ht.live.cached htF.bgs hLayers, hCtr, ht.live.rodata⟩

private theorem run_third (hSub : Subroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (a₁ : HtLayerSig 1) (root : BitVec 256)
    (h₀ : LayerAt s 0 a₀) (h₁ : LayerAt s 1 a₁)
    (h : Cursor s (skSeedOf sk) a 2 (a₀.ctr / step 0 + a₁.ctr / step 1) root)
    (hu : a₀.ctr / step 0 + a₁.ctr / step 1 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (third (skSeedOf sk) a a₀ a₁ root (a₀.ctr / step 0 + a₁.ctr / step 1))
      (layerBudget + layerBudget) (fun t r c => Returned t a b r c 6_600_000_000) := by
  let q := a₀.ctr / step 0 + a₁.ctr / step 1
  let f := fun (x : HtLayerSig 2) (r : BitVec 256) =>
    last (skSeedOf sk) a a₀ a₁ x r (q + x.ctr / step 2)
  change SimRun signImage s (SignHtPhase.layer (skSeedOf sk) (position a) 2 root q >>= tail 2 f) _ _
  rw [← layer_eq_lower _ a 2 q root (by decide)]
  refine run_then hSub s sk msg a b 2 q root layerBudget 3_300_000_000 hu h hf f ?_
  intro t a₂ r₂ ht hq hc htF
  exact run_last hSub t sk msg a b a₀ a₁ a₂ r₂ (h₀.of_change hc (by decide))
    (h₁.of_change hc (by decide)) ht.slots (ht.cursor (by decide)) hq htF

private theorem run_second (hSub : Subroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig) (a₀ : HtLayerSig 0) (root : BitVec 256) (h₀ : LayerAt s 0 a₀)
    (h : Cursor s (skSeedOf sk) a 1 (a₀.ctr / step 0) root)
    (hu : a₀.ctr / step 0 ≤ Kq) (hf : Fixed s sk msg a b) :
    SimRun signImage s (second (skSeedOf sk) a a₀ root (a₀.ctr / step 0))
      (layerBudget + (layerBudget + layerBudget)) (fun t r c => Returned t a b r c 9_900_000_000) := by
  let q := a₀.ctr / step 0
  let f := fun (x : HtLayerSig 1) (r : BitVec 256) =>
    third (skSeedOf sk) a a₀ x r (q + x.ctr / step 1)
  change SimRun signImage s (SignHtPhase.layer (skSeedOf sk) (position a) 1 root q >>= tail 1 f) _ _
  rw [← layer_eq_lower _ a 1 q root (by decide)]
  refine run_then hSub s sk msg a b 1 q root (layerBudget + layerBudget) 6_600_000_000 hu h hf f ?_
  intro t a₁ r₁ ht hq hc htF
  exact run_third hSub t sk msg a b a₀ a₁ r₁ (h₀.of_change hc (by decide))
    ht.slots (ht.cursor (by decide)) hq htF

private theorem schedule_run (hSub : Subroutines) (s : MachineState)
    (sk : SecretKey) (msg : Message) (a : Accepted) (b : BgsSig) (child : BitVec 256)
    (hs : Fixed s sk msg a b) (h : Cursor s (skSeedOf sk) a 0 0 child) :
    SimRun signImage s (ht (skSeedOf sk) a child) (4 * layerBudget)
      (fun t out d => Returned t a b out d 13_200_000_000) := by
  let f := fun (x : HtLayerSig 0) (r : BitVec 256) =>
    second (skSeedOf sk) a x r (x.ctr / step 0)
  rw [schedule_eq, ← layer_eq_lower _ a 0 0 child (by decide)]
  refine run_then hSub s sk msg a b 0 0 child (layerBudget + (layerBudget + layerBudget)) 9_900_000_000
    (by decide) h hs f ?_
  intro t a₀ r₀ ht hq _ htF
  have htC : Cursor t (skSeedOf sk) a 1 (a₀.ctr / step 0) r₀ := by
    simpa only [Nat.zero_add, show nextLayer (0 : Fin 4) = 1 by decide] using ht.cursor (by decide)
  exact run_second hSub t sk msg a b a₀ r₀ ht.slots htC (by simpa only [Nat.zero_add] using hq) htF

private theorem prepare (hSub : Subroutines) (s : MachineState) (sk : SecretKey) (msg : Message)
    (a : Accepted) (b : BgsSig × BitVec 256) (h : HtEntry s sk msg a b) :
    ∃ k c t, k ≤ 100_023 ∧ c ≤ 100_023 ∧ Steps signImage s k c t ∧ Fixed t sk msg a b.1 ∧
      Cursor t (skSeedOf sk) a 0 0 b.2 := by
  obtain ⟨k, c, u, hk, hc, hsu, hup, huF, huReg, huMem⟩ := hSub.prepare_factorials s h.pc h.frame.inputs.rodata
  have hp : u.pc = 0x1290#64 := hup.trans (by rw [h.link]; rfl)
  have hsp := (huReg _ (by decide)).trans h.frame.sp
  obtain ⟨hst, htHead, htSp, htUsed, htLo, htHi, htReg, htMem⟩ := start u hp hsp
  let t := initBlock.res.toState u
  have huFrame : MainFrame u sk msg := ⟨hsp, (huReg _ (by decide)).trans h.frame.answerPointer,
    h.frame.inputs.of_frame huMem (by decide) (by decide) (by decide),
    (huMem _ (by decide)).trans h.frame.savedReturn⟩
  have huCache : CachedAt u a := by
    apply cache_of_words h.cached <;> intro p hlo hhi <;> apply huMem <;>
      intro r hr <;> simp only [factorialRange, List.mem_singleton] at hr <;> subst r <;> omega
  have huBgs : BgsSlots u b.1 := by
    apply bgs_of_mem h.signature <;> intro p hlo hhi <;> apply huMem <;>
      intro r hr <;> simp only [factorialRange, List.mem_singleton] at hr <;> subst r <;> omega
  have huPos := (huMem _ (by decide : ∀ r ∈ factorialRange, digest.toNat < r.1 ∨ r.2 ≤ digest.toNat)).trans h.pos
  have htFrame := widen htMem (by decide : Covers [(0xfff5e0, 0xfff630)] outerRanges)
  obtain ⟨hf, hCached, htB, hPos⟩ := global_frame huFrame huCache huBgs huPos htSp
    ((htReg _ (by decide)).trans huFrame.answerPointer) htFrame
  have hSeed : SeedAt t (skSeedOf sk) := ⟨hf.inputs.secret 0, hf.inputs.secret 1⟩
  have hCh : ChildAt s b.2 := ⟨h.child₀, h.child₁, h.child₂, h.child₃⟩
  have hChild := (hCh.of_regs huReg (by decide) (by decide) (by decide) (by decide)).of_regs htReg
    (by decide) (by decide) (by decide) (by decide)
  have hlo := (huReg _ (by decide)).trans h.authLow
  have hhi := (huReg _ (by decide)).trans h.authHigh
  refine ⟨k + 23, c + 23, t, by omega, by omega, hsu.trans hst, ⟨hf, htB⟩,
    ⟨htHead, ⟨htSp, hf.answerPointer, htHead.query, hPos, hSeed, hf.inputs.rodata,
      factorials_of_frame huF htFrame, hCached, htUsed, htHead.quotient, htLo.trans hlo, htHi.trans hhi⟩,
      hChild, (htReg _ (by decide)).trans hlo, (htReg _ (by decide)).trans hhi⟩⟩

/-- Refine all four caller iterations, including digest exhaustion and the
    success handoff to the signature packer. -/
theorem ht_run_spec (hSub : Subroutines) : SignGlue.HtRunSpec := by
  intro s sk msg a b hs
  obtain ⟨k, c, t, hk, hc, hst, htF, htC⟩ := prepare hSub s sk msg a b hs
  refine (SimRun.steps_then hst (schedule_run hSub t sk msg a b.1 b.2 htF htC)).conseq
    (by unfold layerBudget; omega) ?_
  rintro u r cost ⟨d, hd, _, rfl⟩ _
  exact ⟨by have := hd.time; simp only [ExecCost.add]; omega, hd.sp, hd.savedReturn, hd.result⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteSchedule
