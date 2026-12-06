import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeeds
import ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase (callClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFrame (StackValid SavedAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafLoop (LoopRegs last)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafFinish (Metadata)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafCalls (word_valid seedSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignTopTreeBase (LeafRun leafFrame)

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

abbrev initClobbers : List Reg := [.x9, .x10, .x11, .x18, .x20, .x24, .x25]
abbrev initFrame (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 24)]
shrincs_block initBlock := symRun {} sign_block_1f14 0x1f14#64 15

private theorem init (s : MachineState) (p : Word) (l : Fin 4) (lf : Nat)
    (tree : Word) (hp : StackValid p) (hLf : lf < 4096)
    (hpc : s.pc = 0x1f14#64) (hsp : s.getReg .x2 = p) (htree : s.getReg .x8 = tree)
    (hLeaf : s.getReg .x9 = BitVec.ofNat 64 lf)
    (hLayer : s.getReg .x21 = BitVec.ofNat 64 l.val)
    (hLen : s.getReg .x20 = BitVec.ofNat 64 (htL l))
    (hLast : s.getReg .x23 = BitVec.ofNat 64 (last l))
    (hFull : s.getReg .x19 = 0#64) {digitsPtr : Word} (hDigits : s.getReg .x22 = digitsPtr) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = 0x1f50#64 ∧
      LoopRegs t p l lf 0 tree 0#64 digitsPtr ∧ Metadata t p l lf ∧
      RegsPreserved initClobbers s t ∧ MemEqOutside (initFrame p) s t := by
  let t := initBlock.res.toState s
  have ho : initBlock.res.obligs s := by
    apply (Oblig.all_iff s _).mpr
    intro o ho
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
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
    have hh : ((s.getReg .x20 <<< 32) >>> 32) = BitVec.ofNat 64 (htL l) := htLen
    simp [t, initBlock.res, E.eval, BinOp.eval, CmpOp.eval, hh]
    fin_cases l <;> decide
  have htHead : t.getReg .x20 = BitVec.ofNat 64 (l.val * 256 + lf * 4096 + 24) := by
    change (BinOp.eval (.w .sll) (s.getReg .x21) 8#64 ||| ((s.getReg .x9 <<< 32) >>> 20)) + 24#64 = _
    rw [hLayer, hLeaf, SignWotsSeeds.leafHeader l lf hLf]
    exact bv_ofNat_add _ _
  refine ⟨t, symRun_sound initBlock codeAt_sign_block_1f14 s hpc ho, htPc,
    ⟨hsp, htree, htLen, rfl, hFull, htHead, hDigits, hLast, rfl, rfl⟩, ?_,
    SymState.regsPreserved (st := initBlock.res.st) rfl s _, ?_⟩
  · have hAdd0 : p + (0 : Word) = p := BitVec.add_zero p
    have hMem (d : Word) :
        t.getMem d = if d = p + 8#64 then s.getReg .x20 else
          if d = p then s.getReg .x21 else if d = p + 16#64 then s.getReg .x9 else s.getMem d := by
      simp only [t, Result.toState_getMem, initBlock.res, memEval, Addr.eval, E.eval, hsp, BitVec.add_zero]
    have hn (i : Word) (hi : i ≠ (0 : Word)) : p ≠ p + i :=
      fun he => hi (word_add_cancel_left (he.symm.trans hAdd0.symm))
    exact ⟨by rw [hMem, if_neg (hn _ (by decide)), if_pos rfl, hLayer],
      by rw [hMem, if_pos rfl, hLen],
      by rw [hMem, if_neg (fun h => (by decide : (16#64 : Word) ≠ 8#64) (word_add_cancel_left h)),
        if_neg (Ne.symm (hn _ (by decide))), if_pos rfl, hLeaf]⟩
  · have hh := hp.2.2
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (p.toNat, p.toNat + 24) (by simp [initFrame])
    rw [he] at hout
    simp only [initBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat,
        MEMORY_BYTES] at * <;> omega

abbrev steps (l : Fin 4) := 135 + SignWotsSeeds.steps l + SignWotsLeafLoop.stepBound l * htL l
abbrev cycles (l : Fin 4) := 923 + SignWotsSeeds.cycles l + SignWotsLeafLoop.cycleBound l * htL l

abbrev frame (p : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1320), (p.toNat - 48, p.toNat + 736)]

private theorem frame_subset {s t : MachineState} {rs : List (Nat × Nat)}
    (p : Word) (hm : MemEqOutside rs s t)
    (hr : ∀ r ∈ rs, (0x1000 ≤ r.1 ∧ r.2 ≤ 0x1320) ∨ (p.toNat - 48 ≤ r.1 ∧ r.2 ≤ p.toNat + 736)) :
    MemEqOutside (frame p) s t := by
  apply hm.mono
  intro a ha r hir
  rcases hr r hir with h | h
  · have hh := ha (0x1000, 0x1320) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega
  · have hh := ha (p.toNat - 48, p.toNat + 736) (by simp)
    simp only [Prod.fst, Prod.snd] at hh
    omega

structure Args (s : MachineState) (p : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) : Prop where
  pc : s.pc = sign_pc_wots_leaf
  sp : s.getReg .x2 = p + 736#64
  layer : s.getReg .x10 = BitVec.ofNat 64 l.val
  leaf : s.getReg .x11 = BitVec.ofNat 64 lf
  treeWord : s.getReg .x12 = tree
  len : s.getReg .x13 = BitVec.ofNat 64 (htL l)
  lastReg : s.getReg .x14 = BitVec.ofNat 64 (last l)
  digits : s.getReg .x15 = 0#64
  prefixOnly : s.getReg .x17 = 0#64
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

structure Post (s t : MachineState) (p : Word) (l : Fin 4) (node : NodeM) (c : ExecCost) : Prop where
  pc : t.pc = (s.getReg .x1 &&& ~~~1#64)
  low : t.getReg .x10 = (packNodeM node).1
  high : t.getReg .x11 = (packNodeM node).2
  regs : RegsPreserved callClobbers s t
  mem : MemEqOutside (frame p) s t
  time : c.cycles ≤ cycles l
  blocks : c.blocks = SignWotsSeeds.pairCount l + 1 + last l * htL l + 6
  calls : c.calls = SignWotsSeeds.pairCount l + 1 + last l * htL l + 1

/-- Execute an unsigned signing leaf, including its seed and endpoint queries and caller return. -/
theorem unsigned_run (s : MachineState) (p : Word) (seed : Node) (l : Fin 4) (lf : Nat)
    (tree : Word) (hp : StackValid p) (hlo : 0x1320 + 48 ≤ p.toNat)
    (hlf : lf < 4096) (htree : tree.toNat < 2 ^ 40)
    (h : Args s p seed l lf tree) :
    SimRun signImage s (WotsSignIdeal.leaf seed l lf tree) (steps l)
      (fun t node c => Post s t p l node c) := by
  let q := BitVec.ofNat 64 (p.toNat - 48)
  have ⟨hp0, hpAlign, hpMax⟩ := hp
  have hL := htL_le_23 l
  have hPos : 0 < htL l := by fin_cases l <;> decide
  have hq : q.toNat = p.toNat - 48 :=
    bv_ofNat_toNat_of_lt (by have := p.isLt; omega)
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
  have huSeed (a : Word) (ha : a.toNat < 0x1000) : u.getMem a = s.getMem a := by
    apply hu.mem
    intro r hr
    simp only [SignWotsLeafFrame.enterRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> left <;> simp only [Prod.fst] <;> omega
  have huArgs : SignWotsSeeds.Args u q seed l lf tree :=
    ⟨hu.pc, hu.sp.trans hqp.symm, (hu.regs .x10 (by decide)).trans h.layer,
      (hu.regs .x11 (by decide)).trans h.leaf, (hu.regs .x12 (by decide)).trans h.treeWord,
      (hu.regs .x13 (by decide)).trans h.len, hu.seeds.trans hArray.symm,
      (huSeed _ (by decide)).trans h.seed0, (huSeed _ (by decide)).trans h.seed1⟩
  have hSeeds := SignWotsSeeds.run u q seed l lf tree hqh hlf huArgs
  let afterSeeds (nodes : Fin (htL l) → NodeC) := do
    let ends ← VerifyHtIdeal.endpoints l lf tree (htL l) (fun _ => last l) nodes
    let a ← qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends)
    return loNodeM a
  have hRun := hSeeds.bind_accumulate (ideal₂ := afterSeeds)
    (m₂ := 110 + SignWotsLeafLoop.stepBound l * htL l)
    (P := fun t node c => Post s t p l node ((ExecCost.mk 25 25 0 0).add c)) (by
    intro v nodes c hv _
    have hvPc : v.pc = 0x1f14#64 := by rw [hv.pc, hu.returnAddr]; rfl
    have hvSp := (hv.regs .x2 (by decide)).trans hu.sp
    obtain ⟨w, hvw, hwPc, hwLoop, hwMeta, hwReg, hwMem⟩ :=
      init v p l lf tree hp hlf hvPc hvSp
        ((hv.regs .x8 (by decide)).trans (hu.tree.trans h.treeWord))
        ((hv.regs .x9 (by decide)).trans (hu.leaf.trans h.leaf))
        ((hv.regs .x21 (by decide)).trans (hu.layer.trans h.layer))
        ((hv.regs .x20 (by decide)).trans (hu.len.trans h.len))
        ((hv.regs .x23 (by decide)).trans (hu.last.trans h.lastReg))
        ((hv.regs .x19 (by decide)).trans (hu.prefixOnly.trans h.prefixOnly))
        ((hv.regs .x22 (by decide)).trans (hu.digits.trans h.digits))
    have hwSeeds (i : Fin (htL l)) : KeygenChainStep.SlotAt w (seedSlot p i.val) (nodes i) := by
      have hh := hv.slots i
      rw [hArray, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, BitVec.add_assoc, bv_ofNat_add] at hh
      apply SignWotsSeedLoop.slotAt_of_mem _ hh
      intro k
      have hi := i.isLt
      have hk := k.isLt
      apply hwMem
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right
      rw [BitVec.add_assoc, bv_ofNat_add, address_toNat p _ (by omega)]
      omega
    have hLoop := SignWotsLeafLoop.loop w p l lf 0 (htL l) tree 0#64 nodes hp (by omega) hlf
      (by simp) (by simp [Nat.ne_of_gt hPos, hwPc]) hwLoop hwSeeds
    have hAfter := hLoop.bind_accumulate
      (ideal₂ := fun ends => loNodeM <$> qQuery (reqWotsCompress (htL l) (htL_le_23 l) l.val lf tree ends))
      (m₂ := 95) (P := fun t node d => Post s t p l node ((ExecCost.mk 25 25 0 0).add
        (c.add ((ExecCost.mk 15 15 0 0).add d)))) (by
      intro x ends d hx _
      have hxMeta : Metadata x p l lf := by
        have keep (off : Nat) (hoff : off ≤ 16) :
            x.getMem (p + BitVec.ofNat 64 off) = w.getMem (p + BitVec.ofNat 64 off) := by
          apply hx.mem
          rw [address_toNat _ _ (by omega)]
          intro r hr
          simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
        have kk := keep 0 (by decide)
        rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at kk
        exact ⟨kk.trans hwMeta.layer, (keep 8 (by decide)).trans hwMeta.len, (keep 16 (by decide)).trans hwMeta.leaf⟩
      have hxSaved : SavedAt x p s := by
        intro j
        have hj := j.isLt
        have hAddr : (p + BitVec.ofNat 64 (632 + 8 * j.val)).toNat = p.toNat + (632 + 8 * j.val) :=
          address_toNat _ _ (by omega)
        rw [hx.mem _ ?_, hwMem _ ?_, hv.mem _ ?_]
        · exact hu.saved j
        · intro r hr
          rw [hAddr]
          simp only [SignWotsSeeds.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd, hq, SignWotsSeeds.length] <;> omega
        · intro r hr
          rcases List.mem_singleton.mp hr with rfl
          right
          rw [hAddr]
          simp only [Prod.snd]
          omega
        · intro r hr
          rw [hAddr]
          simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega
      have hxLoop : LoopRegs x p l lf (htL l) tree (wotsOverflowMask ends) := by
        have hh := hx.loop
        rw [KeygenLeafLoop.maskAfter_zero] at hh
        exact hh
      have hFinish := SignWotsLeafFinish.run x s p l lf tree ends hp hlf htree hx.pc hxLoop hxMeta
        (fun i => by simpa only [Nat.zero_add] using hx.out i) hxSaved
      refine hFinish.conseq le_rfl ?_
      intro t node e ht _
      refine ⟨ht.pc, ht.low, ht.high, ?_, ?_, ?_, ?_, ?_⟩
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
            simp at hr hs ⊢ <;> tauto
      · have huMem := frame_subset p hu.mem (by
          intro r hr
          simp only [SignWotsLeafFrame.enterRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> right <;> simp <;> omega)
        have hvMem := frame_subset p hv.mem (by
          intro r hr
          simp only [SignWotsSeeds.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact Or.inl ⟨by decide, by decide⟩
          · exact Or.inl ⟨by decide, by decide⟩
          · right; simp only [Prod.fst, Prod.snd, hq]; omega
          · right; simp only [Prod.fst, Prod.snd, hq, SignWotsSeeds.length]; omega)
        have hwMem' := frame_subset p hwMem (by
          intro r hr
          rcases List.mem_singleton.mp hr with rfl
          right; simp <;> omega)
        have hxMem := frame_subset p hx.mem (by
          intro r hr
          simp only [SignWotsLeafLoop.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
        have htMem := frame_subset p ht.mem (by
          intro r hr
          simp only [SignWotsLeafFinish.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact Or.inl ⟨by decide, by decide⟩)
        exact (((huMem.trans hvMem).trans hwMem').trans hxMem).trans htMem
      · have h1 := hv.time
        have h2 := hx.time
        have h3 := ht.time
        change 25 + (c.cycles + (15 + (d.cycles + e.cycles))) ≤ cycles l
        unfold cycles
        omega
      · have h1 := hv.blocks
        have h2 := hx.blocks
        have h3 := ht.blocks
        change 0 + (c.blocks + (0 + (d.blocks + e.blocks))) = _
        omega
      · have h1 := hv.calls
        have h2 := hx.calls
        have h3 := ht.calls
        change 0 + (c.calls + (0 + (d.calls + e.calls))) = _
        omega)
    have hStep := SimRun.steps_then hvw hAfter
    simp only [afterSeeds, VerifyHtIdeal.endpoints, map_eq_bind_pure_comp, Function.comp_def]
    refine hStep.conseq (by omega) ?_
    rintro t node d ⟨_, ht, _, rfl⟩ _
    exact ht)
  change SimRun signImage s (WotsSeedIdeal.seeds seed l lf tree >>= afterSeeds) (steps l) _
  refine (SimRun.steps_then hsu hRun).conseq (by unfold steps; omega) ?_
  rintro t node c ⟨_, ht, _, rfl⟩ _
  exact ht

/-- The up-front XMSS tree calls an unsigned layer-three WOTS leaf. -/
theorem run : LeafRun := by
  intro s seed lf sp hlf hlo hhi ha h hs0 hs1
  let p := BitVec.ofNat 64 (sp - 736)
  have hPNat : p.toNat = sp - 736 :=
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; dsimp [p]; omega)
  have hp : StackValid p := by
    unfold StackValid
    rw [hPNat]
    omega
  have hsp : s.getReg .x2 = p + 736#64 := by
    rw [h.stack]
    apply BitVec.eq_of_toNat_eq
    have hCap : sp + 64 < 2 ^ 64 := by unfold MEMORY_BYTES at hhi; omega
    change (BitVec.ofNat 64 (sp + 64) - BitVec.ofNat 64 64).toNat =
      (p + BitVec.ofNat 64 736).toNat
    rw [bv_ofNat_sub (by omega : 64 ≤ sp + 64) hCap, Nat.add_sub_cancel,
      address_toNat p 736 (by rw [hPNat]; omega), hPNat,
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hA : Args s p seed 3 lf 0#64 :=
    ⟨h.pc, hsp, h.layer, h.index, h.tree, h.length, h.last, h.digits, h.prefixOnly, hs0, hs1⟩
  refine (unsigned_run s p seed 3 lf 0#64 hp (by rw [hPNat]; omega) (by omega) (by decide)
    hA).conseq (by decide) ?_
  intro t node c ht _
  refine ⟨by rw [ht.pc, h.returnAddr]; rfl, ht.low, ht.high, ht.regs, ?_,
    ht.time.trans (by decide)⟩
  apply ht.mem.mono
  intro a ha r hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ha _ (by simp [leafFrame])
  · have hout := ha (sp - 960, sp) (by simp [leafFrame])
    simp only [Prod.fst, Prod.snd, hPNat] at hout ⊢
    omega

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeaf
