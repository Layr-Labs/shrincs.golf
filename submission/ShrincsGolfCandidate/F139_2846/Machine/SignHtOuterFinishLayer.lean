import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterUnrank

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def topSig (a : Accepted) (j : Nat) (nodes : Fin (htL 3) → NodeC × NodeC) : HtLayerSig 3 :=
  ⟨fun i => (nodes i).1, fun i => topAuth a ⟨i.val + 1, by have := i.isLt; change _ < 8; change i.val < 6 at this; omega⟩,
    carryQuot 3 (topNode a), j⟩

theorem top_complete (seed : Node) (a : Accepted) (j : Nat) (d : BitVec 256) :
    SignHtTop.complete seed (position a) (topAuth a) j d =
      (SignWotsPrefixes.chains seed 3 (htLeafIdx (position a) 3)
        (treeWord (position a) 3) (wotsRank 3 d) false >>= fun ns => pure (topSig a j ns)) := rfl

structure SignedAt (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (sig : HtLayerSig l) (root : BitVec 256) : Prop where
  live : Persistent s seed a used
  pc : s.pc = 0x1528#64
  index : s.getReg .x9 = word l.val
  top : s.getReg .x24 = 3#64
  counter : s.getReg .x21 = word sig.ctr
  stride : s.getMem stepSlot = word (step l)
  slots : LayerAt s l sig
  child : ChildAt s root

structure Advanced (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (sig : HtLayerSig l) (root : BitVec 256) : Prop where
  live : Persistent s seed a (used + sig.ctr / step l)
  pc : s.pc = nextPc l
  cursor : l ≠ 3 → Cursor s seed a (nextLayer l) (used + sig.ctr / step l) root
  slots : LayerAt s l sig

abbrev advanceFrame : List (Nat × Nat) := [(0xfff628, 0xfff630)]

theorem finish_iteration (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (sig : HtLayerSig l) (root : BitVec 256) (hb : sig.ctr < 2 ^ 64)
    (h : SignedAt s seed a l used sig root) :
    ∃ t, Steps signImage s 22 25 t ∧ Advanced t seed a l used sig root ∧ MemEqOutside advanceFrame s t := by
  obtain ⟨t, hst, hpc, hh, hsp, hu, hlo, hhi, hr, hm⟩ :=
    advance s l used sig.ctr h.pc h.live.sp h.index h.counter h.stride h.live.used hb
      h.live.queryPtr h.top h.live.quotPtr
  have hframe := widen hm (by decide : Covers advanceFrame outerRanges)
  have hl : Persistent t seed a (used + sig.ctr / step l) :=
    ⟨hsp, (hr _ (by decide)).trans h.live.answerPtr, (hr _ (by decide)).trans h.live.queryPtr,
      (hframe _ (by decide)).trans h.live.pos, h.live.seed.of_frame hframe, rodata_of_frame h.live.rodata hframe,
      factorials_of_frame h.live.factorials hframe, cached_of_outer h.live.cached hframe, hu,
      (hm _ (by decide)).trans h.live.quotPtr, (hm _ (by decide)).trans h.live.topLo,
      (hm _ (by decide)).trans h.live.topHi⟩
  have hs : LayerAt t l sig := by
    refine ⟨?_, ?_, quotient_of_frame h.slots.quotient hm (by fin_cases l <;> decide)
      (by fin_cases l <;> decide),
      (counters_of_frame hm (by decide) _).trans h.slots.counter⟩
    · intro j
      have hj := j.isLt
      have ha (off : Nat) (hoff : off ≤ 16) :
          t.getMem (chainSlot l j.val + word off) = s.getMem (chainSlot l j.val + word off) := by
        apply hm
        rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by fin_cases l <;> simp [htL] at hj ⊢ <;> omega)]
        intro r hr
        simp only [advanceFrame, List.mem_singleton] at hr
        subst r
        fin_cases l <;> simp [htL] at hj ⊢ <;> omega
      obtain ⟨h0, h1, h2⟩ := h.slots.chains j
      have hx : t.getMem (chainSlot l j.val) = s.getMem (chainSlot l j.val) := by
        simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using ha 0 (by decide)
      exact ⟨hx.trans h0, (ha 8 (by decide)).trans h1, (ha 16 (by decide)).trans h2⟩
    · intro j
      have hj := j.isLt
      have ha (off : Nat) (hoff : off ≤ 8) :
          t.getMem (authSlot l j.val + word off) = s.getMem (authSlot l j.val + word off) := by
        apply hm
        rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by fin_cases l <;> simp [authCount, htH] at hj ⊢ <;> omega)]
        intro r hr
        simp only [advanceFrame, List.mem_singleton] at hr
        subst r
        fin_cases l <;> simp [authCount, htH] at hj ⊢ <;> omega
      obtain ⟨h0, h1⟩ := h.slots.auth j
      have hx : t.getMem (authSlot l j.val) = s.getMem (authSlot l j.val) := by
        simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using ha 0 (by decide)
      exact ⟨hx.trans h0, (ha 8 (by decide)).trans h1⟩
  exact ⟨t, hst, ⟨hl, hpc, fun hn => ⟨hh hn, hl, h.child.of_regs hr (by decide) (by decide)
    (by decide) (by decide), hlo.trans h.live.topLo, hhi.trans h.live.topHi⟩, hs⟩, hm⟩

structure CompletePost (s t : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (j : Nat) (res : HtLayerSig l × BitVec 256) (c : ExecCost)
    (budget : Nat := 2_000_000_050) : Prop where
  state : Advanced t seed a l used res.1 res.2
  counter : res.1.ctr = j
  mem : LayerChange l s t
  time : c.cycles ≤ budget

private theorem mem_of_eq {s t : MachineState} {rs : List (Nat × Nat)} (h : t.mem = s.mem) :
    MemEqOutside rs s t := fun _ _ => by simp only [MachineState.getMem, h]

theorem complete_lower (hSub : OuterSubroutines) (s : MachineState) (seed : Node)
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
  have hr := hSub.xmss_sign_tree v seed (position a) l node (wotsRank l dig) hl (digestOf a).pos.isLt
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


theorem complete_top (hSub : OuterSubroutines) (s : MachineState) (seed : Node)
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
  have hr := hSub.wots_prefix v seed (htLeafIdx (position a) 3) (treeWord (position a) 3)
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

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
