import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open SignDecodeHMsgEntry (digest)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev position (a : Accepted) : Nat := (digestOf a).pos.val
abbrev topAuth (a : Accepted) : SignHtTop.Auth := auth a.cache (position a)
abbrev topNode (a : Accepted) : NodeM := topAuth a (authZero 3)

structure Persistent (s : MachineState) (seed : Node) (a : Accepted) (used : Nat) : Prop where
  sp : s.getReg .x2 = stack
  answerPtr : s.getReg .x8 = 0x1180#64
  queryPtr : s.getReg .x20 = 0x1000#64
  pos : s.getMem digest = word (position a)
  seed : SeedAt s seed
  rodata : RodataAt signImage s
  factorials : FactorialsAt s
  cached : CachedAt s a
  used : s.getMem usedAddr = word used
  quotPtr : s.getMem 0xfff620#64 = 0x2f20#64
  topLo : s.getMem savedAuthLow = (packNodeM (topNode a)).1
  topHi : s.getMem savedAuthHigh = (packNodeM (topNode a)).2

structure StackKeep (s t : MachineState) : Prop where
  used : t.getMem usedAddr = s.getMem usedAddr
  qptr : t.getMem 0xfff620#64 = s.getMem 0xfff620#64
  lo : t.getMem savedAuthLow = s.getMem savedAuthLow
  hi : t.getMem savedAuthHigh = s.getMem savedAuthHigh

theorem StackKeep.of_frame {rs : List (Nat × Nat)} {s t : MachineState}
    (hm : MemEqOutside rs s t)
    (h : ∀ p : Fin 4, ∀ r ∈ rs,
      ((![usedAddr, 0xfff620#64, savedAuthLow, savedAuthHigh] : Fin 4 → Word) p).toNat < r.1 ∨
      r.2 ≤ ((![usedAddr, 0xfff620#64, savedAuthLow, savedAuthHigh] : Fin 4 → Word) p).toNat) :
    StackKeep s t := ⟨hm _ (h 0), hm _ (h 1), hm _ (h 2), hm _ (h 3)⟩

theorem StackKeep.of_mem {s t : MachineState} (hm : t.mem = s.mem) : StackKeep s t :=
  ⟨by simp only [MachineState.getMem, hm], by simp only [MachineState.getMem, hm],
    by simp only [MachineState.getMem, hm], by simp only [MachineState.getMem, hm]⟩

theorem cached_of_outer {s t : MachineState} {a : Accepted} (h : CachedAt s a)
    (hm : MemEqOutside outerRanges s t) : CachedAt t a := by
  apply cache_of_words h <;> intro p hlo hhi <;> apply hm <;> intro r hr <;>
    simp only [outerRanges, scratch, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

theorem Persistent.of_frame {s t : MachineState} {seed : Node} {a : Accepted} {used : Nat}
    (h : Persistent s seed a used) (hm : MemEqOutside outerRanges s t)
    (hstack : StackKeep s t) (hsp : t.getReg .x2 = stack)
    (h8 : t.getReg .x8 = 0x1180#64) (h20 : t.getReg .x20 = 0x1000#64) :
    Persistent t seed a used :=
  ⟨hsp, h8, h20, (hm _ (by decide)).trans h.pos, h.seed.of_frame hm, rodata_of_frame h.rodata hm,
    factorials_of_frame h.factorials hm, cached_of_outer h.cached hm, hstack.used.trans h.used,
    hstack.qptr.trans h.quotPtr, hstack.lo.trans h.topLo, hstack.hi.trans h.topHi⟩

structure Cursor (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (child : BitVec 256) : Prop where
  head : Head s l
  live : Persistent s seed a used
  child : ChildAt s child
  topLo : s.getReg .x21 = (packNodeM (topNode a)).1
  topHi : s.getReg .x23 = (packNodeM (topNode a)).2

structure BeforeDivide (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (child : BitVec 256) (node : NodeM) : Prop where
  pc : s.pc = 0x1344#64
  live : Persistent s seed a used
  selected : Selected s l (position a)
  child : ChildAt s child
  low : s.getReg .x21 = (packNodeM node).1
  high : s.getReg .x11 = (packNodeM node).2
  topNode_eq : l = 3 → node = topNode a

def siblingNode (seed : Node) (a : Accepted) (l : Fin 4) : OracleComp HashSpec NodeM :=
  if l = 3 then pure (topNode a)
  else WotsSignIdeal.leaf seed l (htLeafIdx (position a) l ^^^ 1) (treeWord (position a) l)

abbrev beforeDivideFrame : List (Nat × Nat) :=
  (0xfff610, 0xfff620) :: leafFrame

theorem sibling_run (hSub : OuterSubroutines) (s : MachineState) (seed : Node)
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
    have hLeaf := hSub.wots_leaf v seed l (htLeafIdx pos l ^^^ 1) (treeWord pos l)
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

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
