import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp BigOperators
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid SavedAt savedReg)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (seedSlot word_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (last)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix (writesSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (LoopRegs)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish (Metadata)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun (frame)
open private maskAfter from ShrincsGolfCandidate.F139_2846.Machine.KeygenLeafLoop
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop (Layout loopFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

open private count collect from ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes
open private outside_frame widen from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun
open private init frame_subset from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev steps (l : Fin 4) :=
  135 + SignWotsSeeds.steps l + SignWotsLeafFullLoop.steps l * htL l

abbrev cycles (l : Fin 4) :=
  923 + SignWotsSeeds.cycles l + SignWotsLeafFullLoop.cycles l * htL l

structure Args (s : MachineState) (p digits sig : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) : Prop where
  pc : s.pc = sign_pc_wots_leaf
  sp : s.getReg .x2 = p + 736#64
  layer : s.getReg .x10 = BitVec.ofNat 64 l.val
  leaf : s.getReg .x11 = BitVec.ofNat 64 lf
  treeWord : s.getReg .x12 = tree
  len : s.getReg .x13 = BitVec.ofNat 64 (htL l)
  lastReg : s.getReg .x14 = BitVec.ofNat 64 (last l)
  digitsReg : s.getReg .x15 = digits
  sigReg : s.getReg .x16 = sig
  full : s.getReg .x17 = 0#64
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

structure Post (s t : MachineState) (p sig : Word) (l : Fin 4) (leaf : SignHtLeaves.Leaf l)
    (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  sp : t.getReg .x2 = s.getReg .x2
  saved : ∀ j : Fin 13, t.getReg (savedReg j) = s.getReg (savedReg j)
  regs : RegsPreserved KeygenTreeBase.callClobbers s t
  mem : MemEqOutside (frame p sig l) s t
  low : t.getReg .x10 = (packNodeM leaf.node).1
  high : t.getReg .x11 = (packNodeM leaf.node).2
  slots : ∃ nodes, leaf.prefixes = some nodes ∧ ∀ i : Fin (htL l), SlotAt t (writesSlot sig i.val) (nodes i)
  time : c.cycles ≤ cycles l
  blocks : c.blocks = SignWotsSeeds.pairCount l + 1 + last l * htL l + 6
  calls : c.calls = SignWotsSeeds.pairCount l + 1 + last l * htL l + 1

/-- Sign the selected leaf, retaining its prefixes and compressing its full
    chain endpoints before returning to the lower-layer tree sweep. -/
theorem run (s : MachineState) (p digits sig : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) (htree : tree.toNat < 2 ^ 40) (rank : Fin (layerCount l)) (layout : Layout p digits sig l) (hlf : lf < 4096)
    (h : Args s p digits sig seed l lf tree)
    (hDigitBytes : ∀ i : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 i.val) =
      BitVec.ofNat 8 (unrankWots l rank i)) :
    SimRun signImage s (SignHtLeaves.signedLeaf seed l lf tree rank) (steps l)
      (fun t nodes c => Post s t p sig l nodes c) := by
  let q := BitVec.ofNat 64 (p.toNat - 48)
  have hp := layout.stack
  have ⟨hp0, hpAlign, hpMax⟩ := hp
  have hlo := layout.lower
  have hSigHi := layout.sigHi
  have hDigLo := layout.digitsLo
  have hDigHi := layout.digitsHi
  have hL := htL_le_23 l
  have hPos : 0 < htL l := by fin_cases l <;> decide
  have hq : q.toNat = p.toNat - 48 := bv_ofNat_toNat_of_lt (by have := p.isLt; omega)
  have hqp : q + 48#64 = p := by
    apply BitVec.eq_of_toNat_eq
    rw [address_toNat q 48 (by rw [hq]; omega), hq]
    omega
  have hArray : SignWotsSeeds.array q = p + 80#64 := by
    rw [← hqp, BitVec.add_assoc]
    rfl
  have hqh : SignWotsSeeds.StackValid q := by
    unfold SignWotsSeeds.StackValid
    rw [hq]
    omega
  obtain ⟨u, hsu, hu⟩ := SignWotsLeafFrame.enter s p hp h.sp h.pc
  have huMem : MemEqOutside (SignWotsLeaf.frame p) s u :=
    frame_subset p hu.mem (by
      intro r hr
      simp only [SignWotsLeafFrame.enterRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> right <;> simp <;> omega)
  have huSeed (a : Word) (ha : a.toNat < 0x1000) : u.getMem a = s.getMem a := by
    apply widen (sig := sig) (l := l) huMem
    apply outside_frame p sig l a (.inl ha) (.inl (by omega))
    exact Or.inl (ha.trans_le (by have := layout.sigLo; omega))
  have huArgs : SignWotsSeeds.Args u q seed l lf tree :=
    ⟨hu.pc, hu.sp.trans hqp.symm, (hu.regs .x10 (by decide)).trans h.layer,
      (hu.regs .x11 (by decide)).trans h.leaf, (hu.regs .x12 (by decide)).trans h.treeWord,
      (hu.regs .x13 (by decide)).trans h.len, hu.seeds.trans hArray.symm,
      (huSeed _ (by decide)).trans h.seed0, (huSeed _ (by decide)).trans h.seed1⟩
  have hSeeds := SignWotsSeeds.run u q seed l lf tree hqh hlf huArgs
  let finish (ns : Fin (htL l) → NodeC × NodeC) : OracleComp HashSpec (SignHtLeaves.Leaf l) := do
    let a ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree (fun c => (ns c).2))
    return ⟨loNodeM a, some fun c => (ns c).1⟩
  let afterSeeds (seeds : Fin (htL l) → NodeC) :=
    collect l lf tree true (unrankWots l rank) seeds (htL l) 0 (by omega) >>= finish
  have hRun := hSeeds.bind_accumulate
    (ideal₂ := afterSeeds)
    (m₂ := 110 + SignWotsLeafFullLoop.steps l * htL l)
    (P := fun t nodes c => Post s t p sig l nodes ((ExecCost.mk 25 25 0 0).add c)) (by
    intro v seeds c hv _
    have hvPc : v.pc = 0x1f14#64 := by rw [hv.pc, hu.returnAddr]; rfl
    have hvSp := (hv.regs .x2 (by decide)).trans hu.sp
    have hvSig : v.getMem (p + 24#64) = sig := by
      rw [hv.mem _ ?_, hu.sig, h.sigReg]
      intro r hr
      rw [address_toNat p 24 (by omega)]
      simp only [SignWotsSeeds.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · right; simp only [Prod.snd]; omega
      · right; simp only [Prod.snd]; omega
      · right; simp only [Prod.snd, hq]; omega
      · left; simp only [Prod.fst, hq]; omega
    obtain ⟨w, hvw, hwPc, hwLoop, hwMeta, hwReg, hwMem⟩ := init v p l lf tree hp hlf hvPc hvSp
      ((hv.regs .x8 (by decide)).trans (hu.tree.trans h.treeWord))
      ((hv.regs .x9 (by decide)).trans (hu.leaf.trans h.leaf))
      ((hv.regs .x21 (by decide)).trans (hu.layer.trans h.layer))
      ((hv.regs .x20 (by decide)).trans (hu.len.trans h.len))
      ((hv.regs .x23 (by decide)).trans (hu.last.trans h.lastReg))
      (by rw [hv.regs .x19 (by decide), hu.prefixOnly]; exact h.full)
      ((hv.regs .x22 (by decide)).trans (hu.digits.trans h.digitsReg))
    have hvMem : MemEqOutside (SignWotsLeaf.frame p) u v :=
      frame_subset p hv.mem (by
        intro r hr
        simp only [SignWotsSeeds.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · right; simp only [Prod.fst, Prod.snd, hq]; omega
        · right; simp only [Prod.fst, Prod.snd, hq, SignWotsSeeds.length]; omega)
    have hwMem' : MemEqOutside (SignWotsLeaf.frame p) v w :=
      frame_subset p hwMem (by
        intro r hr
        rcases List.mem_singleton.mp hr with rfl
        right; simp <;> omega)
    have hswMem := (huMem.trans hvMem).trans hwMem'
    have hwSeeds (i : Fin (htL l)) : SlotAt w (seedSlot p i.val) (seeds i) := by
      have hh := hv.slots i
      rw [hArray, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, BitVec.add_assoc, bv_ofNat_add] at hh
      apply slotAt_of_mem _ hh
      intro k
      have hi := i.isLt
      have hk := k.isLt
      apply hwMem
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      rw [BitVec.add_assoc, bv_ofNat_add, address_toNat p _ (by omega)]
      omega
    have hwDigits (i : Fin (htL l)) : w.getByte (digits + BitVec.ofNat 64 i.val) =
        BitVec.ofNat 8 (unrankWots l rank i) := by
      unfold MachineState.getByte at hDigitBytes ⊢
      rw [hswMem (alignToDword (digits + BitVec.ofNat 64 i.val)) ?_]
      · exact hDigitBytes i
      · have hi := i.isLt
        rw [alignToDword_toNat, address_toNat digits _ (by omega)]
        intro r hr
        simp only [SignWotsLeaf.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
    have hwSig : w.getMem (p + 24#64) = sig := (hwMem _ (by
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      rw [address_toNat p 24 (by omega)])).trans hvSig
    have hLoop := SignWotsLeafFullLoop.loop w p digits sig l lf 0 (htL l) tree 0#64 (unrankWots l rank)
      seeds layout hlf (by omega) hwLoop hwSig (by rw [if_neg (Nat.ne_of_lt hPos)]; exact hwPc) hwSeeds hwDigits
        (fun i => by have := unrankWots_lt l rank i; unfold last; omega)
    have hLoop' := hLoop.bind_accumulate (ideal₂ := finish) (m₂ := 95)
      (P := fun t leaf d => Post s t p sig l leaf
        ((ExecCost.mk 25 25 0 0).add (c.add ((ExecCost.mk 15 15 0 0).add d)))) (by
      intro x nodes d hx _
      have hxSave : SavedAt x p s := by
        intro i
        have hi := i.isLt
        have hAddr : (p + BitVec.ofNat 64 (632 + 8 * i.val)).toNat = p.toNat + (632 + 8 * i.val) :=
          address_toNat p _ (by omega)
        rw [hx.mem _ ?_, hwMem _ ?_, hv.mem _ ?_]
        · exact hu.saved i
        · intro r hr
          rw [hAddr]
          simp only [SignWotsSeeds.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd, hq, SignWotsSeeds.length] <;> omega
        · intro r hr
          rcases List.mem_singleton.mp hr with rfl
          right; rw [hAddr]; simp only [Prod.snd]; omega
        · intro r hr
          rw [hAddr]
          simp only [SignWotsLeafFullLoop.frame, SignWotsLeafLoop.frame, SignWotsLeafFullLoop.sigRange,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd, Nat.zero_add] <;> omega
      have hxMeta : Metadata x p l lf := by
        have keep (dt : Nat) (hd : dt ≤ 16) : x.getMem (p + BitVec.ofNat 64 dt) =
            w.getMem (p + BitVec.ofNat 64 dt) := by
          apply hx.mem
          rw [address_toNat _ _ (by omega)]
          intro r hr
          simp only [SignWotsLeafFullLoop.frame, SignWotsLeafLoop.frame, SignWotsLeafFullLoop.sigRange,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
        have h0 := keep 0 (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        exact ⟨h0.trans hwMeta.layer, (keep 8 (by decide)).trans hwMeta.len, (keep 16 (by decide)).trans hwMeta.leaf⟩
      have hxLoop : LoopRegs x p l lf (htL l) tree (wotsOverflowMask (fun i => (nodes i).2)) digits := by
        have hh := hx.loop
        rw [KeygenLeafLoop.maskAfter_zero] at hh
        simpa only [Nat.zero_add] using hh
      have hFinish := SignWotsLeafFinish.run x s p l lf tree (fun i => (nodes i).2) hp hlf htree
        (by simpa only [Nat.zero_add, if_true] using hx.pc) hxLoop hxMeta
        (fun i => by simpa only [Nat.zero_add] using hx.endpoints i) hxSave
      have hFrame : MemEqOutside (frame p sig l) w x := by
        apply hx.mem.mono
        intro a ha r hr
        simp only [SignWotsLeafFullLoop.frame, SignWotsLeafLoop.frame, SignWotsLeafFullLoop.sigRange,
          List.cons_append, List.nil_append, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
          List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · have hh := ha (0x1000, 0x1320) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · have hh := ha (0x1000, 0x1320) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · have hh := ha (p.toNat - 48, p.toNat + 736) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · have hh := ha (p.toNat - 48, p.toNat + 736) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · have hh := ha (0x1000, 0x1320) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · exact ha _ (by simp [frame, SignWotsLeaf.frame])
      have hMapped := hFinish.map (fun node : NodeM =>
        (⟨node, some fun i => (nodes i).1⟩ : SignHtLeaves.Leaf l))
      have hIdeal : finish nodes = (fun node : NodeM =>
          (⟨node, some fun i => (nodes i).1⟩ : SignHtLeaves.Leaf l)) <$>
            (loNodeM <$> qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree (fun i => (nodes i).2))) := by
        simp only [finish, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rw [hIdeal]
      refine hMapped.conseq le_rfl ?_
      rintro t leaf e ⟨node, ht, rfl⟩ _
      refine ⟨ht.pc, ht.sp.trans h.sp.symm, ht.saved, ?_, ?_, ht.low, ht.high, ?_, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hs : r ∈ SignWotsLeafFrame.restoreClobbers
        · simp only [SignWotsLeafFrame.restoreClobbers, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hr (by decide))
          · exact ht.sp.trans h.sp.symm
          · exact ht.saved 11
          · exact ht.saved 10
          · exact ht.saved 9
          · exact ht.saved 8
          · exact ht.saved 7
          · exact ht.saved 6
          · exact ht.saved 5
          · exact ht.saved 4
          · exact ht.saved 3
          · exact ht.saved 2
          · exact ht.saved 1
          · exact ht.saved 0
        · rw [ht.regs r, hx.regs r, hwReg r, hv.regs r hr, hu.regs r] <;>
            simp [SignWotsLeafFull.stepClobbers, SignWotsLeafLoop.clobbers, SignWotsLeafFinish.clobbers,
              KeygenTreeBase.callClobbers, SignWotsLeafFrame.restoreClobbers, SignWotsLeafFrame.enterClobbers] at hs hr ⊢ <;> tauto
      · intro a ha
        have htx : t.getMem a = x.getMem a := ht.mem a (by
          intro r hir
          have hh := ha (0x1000, 0x1320) (by simp [frame, SignWotsLeaf.frame])
          simp only [SignWotsLeafFinish.frame, List.mem_cons, List.not_mem_nil, or_false] at hir
          rcases hir with rfl | rfl <;> simp only [Prod.fst, Prod.snd] at hh ⊢ <;> omega)
        exact htx.trans (((widen hswMem).trans hFrame) a ha)
      · refine ⟨_, rfl, fun i => ?_⟩
        apply slotAt_of_mem _ (by simpa only [Nat.zero_add] using hx.slots i)
        intro j
        have hj := j.isLt
        have hi := i.isLt
        have hsLo := layout.sigLo
        have hNat : (writesSlot sig i.val + BitVec.ofNat 64 (8 * j.val)).toNat =
            sig.toNat + 24 * i.val + 8 * j.val := by
          rw [writesSlot, BitVec.add_assoc, bv_ofNat_add, address_toNat _ _ (by omega)]
          omega
        apply ht.mem
        rw [hNat]
        intro r hr
        simp only [SignWotsLeafFinish.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
      · change 25 + (c.cycles + (15 + (d.cycles + e.cycles))) ≤ cycles l
        unfold cycles
        have hC := hv.time
        have hD := hx.time
        have hE := ht.time
        omega
      · change 0 + (c.blocks + (0 + (d.blocks + e.blocks))) = _
        rw [hv.blocks, hx.blocks, ht.blocks]
        omega
      · change 0 + (c.calls + (0 + (d.calls + e.calls))) = _
        rw [hv.calls, hx.calls, ht.calls]
        omega)
    refine (SimRun.steps_then hvw hLoop').conseq (m₂ := 110 + SignWotsLeafFullLoop.steps l * htL l) (by omega) ?_
    rintro t ns d ⟨_, ht, _, rfl⟩ _
    exact ht)
  rw [show SignHtLeaves.signedLeaf seed l lf tree rank = (WotsSeedIdeal.seeds seed l lf tree >>= afterSeeds) by
    simp only [SignHtLeaves.signedLeaf, SignWotsPrefixes.chains, afterSeeds, finish, bind_assoc]]
  refine (SimRun.steps_then hsu hRun).conseq (m₂ := steps l) (by unfold steps; omega) ?_
  rintro t ns c ⟨_, ht, _, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFullRun
