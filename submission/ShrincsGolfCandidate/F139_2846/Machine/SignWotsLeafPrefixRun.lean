import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun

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
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefix (LoopRegs writesSlot stepClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixLoop (Layout loopFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat slotAt_of_mem)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

open private count collect from ShrincsGolfCandidate.F139_2846.Machine.SignWotsPrefixes
open private frame_subset from ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private theorem init (s : MachineState) (p digits sig : Word) (l : Fin 4) (lf : Nat)
    (tree : Word) (hp : StackValid p) (hLf : lf < 4096)
    (hpc : s.pc = 0x1f14#64) (hsp : s.getReg .x2 = p) (htree : s.getReg .x8 = tree)
    (hLeaf : s.getReg .x9 = BitVec.ofNat 64 lf) (hLayer : s.getReg .x21 = BitVec.ofNat 64 l.val)
    (hLen : s.getReg .x20 = BitVec.ofNat 64 (htL l)) (hLast : s.getReg .x23 = BitVec.ofNat 64 (last l))
    (hMode : s.getReg .x19 ≠ 0#64) (hDigits : s.getReg .x22 = digits) (hSig : s.getMem (p + 24#64) = sig) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = 0x1f50#64 ∧ LoopRegs t p digits sig l lf 0 tree ∧
      RegsPreserved SignWotsLeaf.initClobbers s t ∧ MemEqOutside (SignWotsLeaf.initFrame p) s t := by
  let t := SignWotsLeaf.initBlock.res.toState s
  have hh := hp.2.2
  have ho : SignWotsLeaf.initBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [SignWotsLeaf.initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> simp only [Oblig.holds, Addr.eval, E.eval, hsp]
    all_goals first
      | exact word_valid p hp 0 (by decide) (by decide)
      | exact word_valid p hp 8 (by decide) (by decide)
      | exact word_valid p hp 16 (by decide) (by decide)
  have htLen : t.getReg .x9 = BitVec.ofNat 64 (htL l) := by
    change ((s.getReg .x20 <<< 32) >>> 32) = _
    rw [hLen]
    fin_cases l <;> decide
  have htPc : t.pc = 0x1f50#64 := by
    have hl : ((s.getReg .x20 <<< 32) >>> 32) = BitVec.ofNat 64 (htL l) := htLen
    simp [t, SignWotsLeaf.initBlock.res, E.eval, BinOp.eval, CmpOp.eval, hl]
    fin_cases l <;> decide
  have htHead : t.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24) := by
    change (BinOp.eval (.w .sll) (s.getReg .x21) 8#64 ||| ((s.getReg .x9 <<< 32) >>> 20)) + 24#64 = _
    rw [hLayer, hLeaf, SignWotsSeeds.leafHeader l lf hLf]
    exact bv_ofNat_add _ _
  have htMem : MemEqOutside (SignWotsLeaf.initFrame p) s t := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (p.toNat, p.toNat + 24) (by simp [SignWotsLeaf.initFrame])
    rw [he] at hout
    simp only [SignWotsLeaf.initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
        MEMORY_BYTES] at * <;> omega
  have htSig : t.getMem (p + 24#64) = sig := (htMem _ (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    simp only [Prod.snd, address_toNat p 24 (by omega), le_refl, or_true])).trans hSig
  exact ⟨t, symRun_sound SignWotsLeaf.initBlock codeAt_sign_block_1f14 s hpc ho, htPc,
    ⟨hsp, htLen, rfl, hMode, htHead, hDigits, hLast, rfl, htree, htSig⟩,
    SymState.regsPreserved (st := SignWotsLeaf.initBlock.res.st) rfl s _, htMem⟩

abbrev frame (p sig : Word) (l : Fin 4) :=
  SignWotsLeaf.frame p ++ [(sig.toNat, sig.toNat + 24 * htL l)]

private theorem outside_frame (p sig : Word) (l : Fin 4) (a : Word)
    (hWork : a.toNat < 0x1000 ∨ 0x1320 ≤ a.toNat)
    (hStack : a.toNat < p.toNat - 48 ∨ p.toNat + 736 ≤ a.toNat)
    (hSig : a.toNat < sig.toNat ∨ sig.toNat + 24 * htL l ≤ a.toNat) :
    ∀ r ∈ frame p sig l, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  intro r hr
  simp only [frame, SignWotsLeaf.frame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hWork
  · exact hStack
  · exact hSig

private theorem widen {s t : MachineState} {p sig : Word} {l : Fin 4}
    (h : MemEqOutside (SignWotsLeaf.frame p) s t) : MemEqOutside (frame p sig l) s t :=
  h.mono (fun _ ha r hr => ha r (List.mem_append_left _ hr))

abbrev steps (l : Fin 4) :=
  77 + SignWotsSeeds.steps l + (66 + 35 * last l) * htL l

abbrev cycles (l : Fin 4) :=
  86 + SignWotsSeeds.cycles l + 72 * htL l + 173 * htSignChains l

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
  prefixOnly : s.getReg .x17 ≠ 0#64
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

structure Post (s t : MachineState) (p sig : Word) (l : Fin 4) (nodes : Fin (htL l) → NodeC × NodeC)
    (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  sp : t.getReg .x2 = s.getReg .x2
  saved : ∀ j : Fin 13, t.getReg (savedReg j) = s.getReg (savedReg j)
  regs : RegsPreserved KeygenTreeBase.callClobbers s t
  mem : MemEqOutside (frame p sig l) s t
  slots : ∀ i : Fin (htL l), SlotAt t (writesSlot sig i.val) (nodes i).1
  time : c.cycles ≤ cycles l
  blocks : c.blocks = SignWotsSeeds.pairCount l + 1 + htSignChains l
  calls : c.calls = SignWotsSeeds.pairCount l + 1 + htSignChains l

/-- Prefix-only WOTS signing fills the chain slots and uses no endpoint or
    leaf-compression queries. Layer 3 therefore consumes exactly 885 calls. -/
theorem run (s : MachineState) (p digits sig : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) (rank : Fin (layerCount l)) (layout : Layout p digits sig l) (hlf : lf < 4096)
    (h : Args s p digits sig seed l lf tree)
    (hDigitBytes : ∀ i : Fin (htL l), s.getByte (digits + BitVec.ofNat 64 i.val) =
      BitVec.ofNat 8 (unrankWots l rank i)) :
    SimRun signImage s (SignWotsPrefixes.chains seed l lf tree rank false) (steps l)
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
  unfold SignWotsPrefixes.chains
  have hRun := hSeeds.bind_accumulate
    (ideal₂ := fun seeds => collect l lf tree false (unrankWots l rank) seeds (htL l) 0 (by omega))
    (m₂ := 52 + (66 + 35 * last l) * htL l)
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
    obtain ⟨w, hvw, hwPc, hwLoop, hwReg, hwMem⟩ := init v p digits sig l lf tree hp hlf hvPc hvSp
      ((hv.regs .x8 (by decide)).trans (hu.tree.trans h.treeWord))
      ((hv.regs .x9 (by decide)).trans (hu.leaf.trans h.leaf))
      ((hv.regs .x21 (by decide)).trans (hu.layer.trans h.layer))
      ((hv.regs .x20 (by decide)).trans (hu.len.trans h.len))
      ((hv.regs .x23 (by decide)).trans (hu.last.trans h.lastReg))
      (by rw [hv.regs .x19 (by decide), hu.prefixOnly]; exact h.prefixOnly)
      ((hv.regs .x22 (by decide)).trans (hu.digits.trans h.digitsReg)) hvSig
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
    have hLoop := SignWotsLeafPrefixLoop.loop w p digits sig l lf 0 (htL l) tree (unrankWots l rank)
      seeds layout hlf (by omega) hwLoop (by rw [if_neg (Nat.ne_of_lt hPos)]; exact hwPc) hwSeeds hwDigits
        (fun i => by have := unrankWots_lt l rank i; unfold last; omega)
    have hLoop' := hLoop.then_steps_var (M := 37)
      (Q := fun t nodes d => Post s t p sig l nodes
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
          simp only [loopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd, Nat.zero_add] <;> omega
      obtain ⟨t, hxt, htPc, htSp, htSave, htReg, htMem⟩ :=
        SignWotsLeafPrefix.finish x s p hp (by simpa only [Nat.zero_add, if_true] using hx.pc)
          hx.loop.mode hx.loop.stack hxSave
      have hFrame : MemEqOutside (frame p sig l) w x := by
        apply hx.mem.mono
        intro a ha r hr
        simp only [loopFrame, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ha _ (by simp [frame, SignWotsLeaf.frame])
        · have hh := ha (p.toNat - 48, p.toNat + 736) (by simp [frame, SignWotsLeaf.frame])
          simp only [Prod.fst, Prod.snd] at hh ⊢
          omega
        · exact ha _ (by simp [frame, SignWotsLeaf.frame])
      have hCount : SignWotsLeafPrefixLoop.count l (unrankWots l rank) 0 (htL l) (by omega) = htSignChains l := by
        simpa [SignWotsLeafPrefixLoop.count] using count l rank false
      refine ⟨37, 46, t, le_rfl, hxt, htPc, htSp.trans h.sp.symm, htSave, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hs : r ∈ SignWotsLeafFrame.restoreClobbers
        · simp only [SignWotsLeafFrame.restoreClobbers, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact False.elim (hr (by decide))
          · exact htSp.trans h.sp.symm
          · exact htSave 11
          · exact htSave 10
          · exact htSave 9
          · exact htSave 8
          · exact htSave 7
          · exact htSave 6
          · exact htSave 5
          · exact htSave 4
          · exact htSave 3
          · exact htSave 2
          · exact htSave 1
          · exact htSave 0
        · rw [htReg r, hx.regs r, hwReg r, hv.regs r hr, hu.regs r] <;>
            simp [SignWotsLeafPrefix.stepClobbers, SignChainEnter.callerClobbers,
              SignWotsLeafFinish.clobbers, KeygenTreeBase.callClobbers,
              SignWotsLeafFrame.restoreClobbers, SignWotsLeafFrame.enterClobbers] at hs hr ⊢ <;> tauto
      · intro a ha
        have htx : t.getMem a = x.getMem a := by simp only [MachineState.getMem, htMem]
        exact htx.trans (((widen hswMem).trans hFrame) a ha)
      · intro i
        simpa only [SlotAt, MachineState.getMem, htMem, Nat.zero_add] using hx.slots i
      · have hD := hx.cycles
        rw [hCount] at hD
        change 25 + (c.cycles + (15 + (d.cycles + 46))) ≤ cycles l
        unfold cycles
        have hC := hv.time
        omega
      · change 0 + (c.blocks + (0 + (d.blocks + 0))) = _
        rw [hv.blocks, hx.blocks, hCount]
        omega
      · change 0 + (c.calls + (0 + (d.calls + 0))) = _
        rw [hv.calls, hx.calls, hCount]
        omega)
    refine (SimRun.steps_then hvw hLoop').conseq (m₂ := 52 + (66 + 35 * last l) * htL l) (by omega) ?_
    rintro t ns d ⟨_, ht, _, rfl⟩ _
    simpa only [ExecCost.add_assoc] using ht)
  refine (SimRun.steps_then hsu hRun).conseq (m₂ := steps l) (by unfold steps; omega) ?_
  rintro t ns c ⟨_, ht, _, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun
