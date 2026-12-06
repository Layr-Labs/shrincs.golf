import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopM

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (signStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC (At nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame widen_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (top_merge_m hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

open private merkleHigh from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open private mergeM from ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 5

private abbrev contextRegs : List Reg := [.x2, .x8, .x18, .x19, .x20, .x21, .x22, .x23, .x26, .x27]
private abbrev storeClobbers : List Reg :=
  [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25]

def header (d : Nat) : Word := w0BgsTopMerge d 0

structure Context (s : MachineState) (d index : Nat) (ta : Word) : Prop where
  stack : s.getReg .x2 = signStack
  digestReg : s.getReg .x8 = digest
  selected : s.getReg .x18 = BitVec.ofNat 64 index
  mask : s.getReg .x19 = 0x00ffffffffffffff#64
  base : s.getReg .x20 = nodeSlot 0
  answer : s.getReg .x21 = 0x1180#64
  wire : s.getReg .x22 = 0x2cd8#64
  radix : s.getReg .x23 = 139#64
  level : s.getReg .x26 = BitVec.ofNat 64 d
  head : s.getReg .x27 = header d
  pos : s.getMem digest = ta

structure Cursor (s : MachineState) (d i index : Nat) (ta : Word) : Prop where
  pc : s.pc = 0x1cdc#64
  ctx : Context s d index ta
  counter : s.getReg .x9 = BitVec.ofNat 64 i
  offset : s.getReg .x24 = BitVec.ofNat 64 (2 * i)

abbrev pairFrame (i : Nat) : List (Nat × Nat) :=
  hashFrame ++ [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)]

abbrev rowFrame : List (Nat × Nat) := hashFrame ++ [(0xfff478, 0xfff578)]

theorem node_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff478 + 16 * i := by
  unfold nodeSlot
  exact bv_ofNat_toNat_of_lt (by omega)

theorem at_frame {s t : MachineState} {p : Word} {x : NodeM} {frame : List (Nat × Nat)}
    (hx : At s p x) (hm : MemEqOutside frame s t) (hlim : p.toNat + 16 < 2 ^ 64)
    (hd : ∀ rg ∈ frame, p.toNat + 16 ≤ rg.1 ∨ rg.2 ≤ p.toNat) :
    At t p x := by
  have ha : (p + 8#64).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 by rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨(hm p (fun rg hrg => ?_)).trans hx.1, (hm (p + 8#64) (fun rg hrg => ?_)).trans hx.2⟩
  · have hh := hd rg hrg
    omega
  · rw [ha]
    have hh := hd rg hrg
    omega

private def callInit : SymState :=
  { SymState.init with regs := (RegFile.init.set .x8 (.c digest)).set .x20 (.c (nodeSlot 0)) }

private def storeInit : SymState :=
  { SymState.init with regs := ((RegFile.init.set .x19 (.c 0x00ffffffffffffff#64)).set .x21 (.c 0x1180#64)).set .x23 (.c 139#64) }

shrincs_block test := symRun {} sign_block_1cdc 0x1cdc#64 3
shrincs_block call := pathRun {} signImage sign_pc_merge_m 18 0x1ce4#64 callInit
shrincs_block store := symRunAux {} sign_block_1d28 0x1d28#64 23 storeInit

private abbrev callClobbers : List Reg :=
  [.x1, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x20, .x25]

private theorem more (s : MachineState) (d i index : Nat) (ta : Word)
    (hd : d < 4) (hi : i < 2 ^ d) (h : Cursor s d i index ta) :
    let t := test.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = 0x1ce4#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨symRun_sound test codeAt_sign_block_1cdc s h.pc (by simp [Result.obligs, test.res, Oblig.all]),
    ?_, Base.SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, test.res, E.eval, BinOp.eval, CmpOp.eval, h.counter, h.ctx.level]
  interval_cases d <;> simp only [Nat.reducePow] at hi <;> interval_cases i <;> decide

private theorem enter (s : MachineState) (d i index : Nat) (ta : Word) (l r : NodeM)
    (hd : d < 4) (hi : i < 2 ^ d) (hpc : s.pc = 0x1ce4#64)
    (h : Context s d index ta) (h9 : s.getReg .x9 = BitVec.ofNat 64 i)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (2 * i))
    (hl : At s (nodeSlot (2 * i)) l) (hr : At s (nodeSlot (2 * i + 1)) r) :
    let t := call.res.toState s
    Steps signImage s 17 17 t ∧ t.pc = sign_pc_merge_m ∧ t.getReg .x1 = 0x1d28#64 ∧
      t.getReg .x10 = w0BgsTopMerge d i ∧ t.getReg .x11 = ta ∧
      t.getReg .x12 = (packNodeM l).1 ∧ t.getReg .x13 = (packNodeM l).2 ∧
      t.getReg .x14 = (packNodeM r).1 ∧ t.getReg .x15 = (packNodeM r).2 ∧
      t.getReg .x25 = BitVec.ofNat 64 (4294967296 * i) ∧
      RegsPreserved callClobbers s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have he : callInit.toState s 0x1ce4#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h.digestReg.symm | exact h.base.symm
  have hi' : i < 8 := lt_of_lt_of_le hi (pow_le_pow_right₀ (by decide) (by omega : d ≤ 3))
  have hobl : ∀ o ∈ call.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [call.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        BinOp.eval, UnOp.eval, h24, nodeSlot]
  have hs := (pathRun_sound {} signImage sign_pc_merge_m s 18 0x1ce4#64 callInit
    call.res call hobl).1
  rw [he] at hs
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨hr0, hr1⟩ := hr
  refine ⟨hs, rfl, rfl, ?_, h.pos, ?_, ?_, ?_, ?_, ?_,
    Base.SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change ((s.getReg .x9 <<< 32 >>> 20) ||| s.getReg .x27) = _
    rw [h9, h.head]
    interval_cases d <;> interval_cases i <;> rfl
  · have he : (call.res.toState s).getReg .x12 = s.getMem (((s.getReg .x24 <<< 32) >>> 28) + nodeSlot 0) := rfl
    rw [he, h24]
    interval_cases i <;> exact hl0
  · have he : (call.res.toState s).getReg .x13 = s.getMem (((s.getReg .x24 <<< 32) >>> 28) + (nodeSlot 0 + 8#64)) := rfl
    rw [he, h24]
    interval_cases i <;> exact hl1
  · have he : (call.res.toState s).getReg .x14 = s.getMem ((((s.getReg .x24 + 1#64) <<< 32) >>> 28) + nodeSlot 0) := rfl
    rw [he, h24]
    interval_cases i <;> exact hr0
  · have he : (call.res.toState s).getReg .x15 = s.getMem ((((s.getReg .x24 + 1#64) <<< 32) >>> 28) + (nodeSlot 0 + 8#64)) := rfl
    rw [he, h24]
    interval_cases i <;> exact hr1
  · change s.getReg .x9 <<< 32 = _
    rw [h9]
    interval_cases i <;> rfl

private theorem store_answer (s : MachineState) (d i index : Nat) (ta : Word) (a : BitVec 256)
    (hi : i < 8) (hpc : s.pc = 0x1d28#64) (ha : AnswerAt s a) (h : Context s d index ta)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 i) (h24 : s.getReg .x24 = BitVec.ofNat 64 (2 * i))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (4294967296 * i)) :
    let t := store.res.toState s
    Steps signImage s 22 31 t ∧ t.pc = 0x1cdc#64 ∧
      At t (nodeSlot i) (loNodeM a) ∧
      t.getReg .x9 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x24 = BitVec.ofNat 64 (2 * (i + 1)) ∧
      RegsPreserved (storeClobbers ++ [.x19, .x20, .x21, .x23]) s t ∧
      MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)] s t := by
  have he : storeInit.toState s 0x1d28#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h.mask.symm | exact h.base.symm | exact h.answer.symm | exact h.radix.symm
  have hobl : ∀ o ∈ store.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [store.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval, h25, h.base, h.answer, nodeSlot]
  have hs := (symRunAux_sound {} signImage s sign_block_1d28 0x1d28#64 23 storeInit
    store.res store codeAt_sign_block_1d28 hobl).1
  rw [he] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  have hslot : At (store.res.toState s) (nodeSlot i) (loNodeM a) := by
    have hh := merkleHigh a
    refine ⟨?_, ?_⟩
    · change (store.res.toState s).getMem (nodeSlot i) = (merkleWords a).1
      interval_cases i <;> simpa [store.res, memEval, E.eval, Addr.eval, BinOp.eval, h25, h.base, h.answer, nodeSlot] using (show s.getMem 0x1180#64 = (merkleWords a).1 from h0)
    · change (store.res.toState s).getMem (nodeSlot i + 8#64) = (merkleWords a).2
      interval_cases i <;>
        simpa (config := {decide := true}) [store.res, memEval, E.eval, BinOp.eval, Addr.eval, h25, h.base, h.answer, h.radix,
          nodeSlot, h1, h2, h3, digitWord, SignBgsRunLeafStore.low56, BitVec.or_comm,
          show ∀ w : Word, rv64_remu w 139#64 = w % 139#64 from fun _ => rfl] using hh
  have hf : MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)] s (store.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb e
    have hh := hb ((nodeSlot i).toNat, (nodeSlot i).toNat + 16) (by simp)
    rw [e] at hh
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> interval_cases i <;>
      simp (config := {decide := true}) [Addr.eval, E.eval, BinOp.eval, h25, h.base, nodeSlot] at hh
  refine ⟨hs, rfl, hslot, ?_, ?_, Base.SymState.regsPreserved rfl s _, hf⟩
  · change s.getReg .x9 + 1#64 = _
    rw [h9, bv_ofNat_add]
  · change s.getReg .x24 + 2#64 = _
    rw [h24, bv_ofNat_add]
    congr 1

private theorem Context.transport {s t : MachineState} {d index : Nat} {ta : Word}
    (h : Context s d index ta) (hr : ∀ g ∈ contextRegs, t.getReg g = s.getReg g)
    (hm : t.getMem digest = s.getMem digest) : Context t d index ta :=
  ⟨(hr .x2 (by decide)).trans h.stack, (hr .x8 (by decide)).trans h.digestReg,
    (hr .x18 (by decide)).trans h.selected, (hr .x19 (by decide)).trans h.mask,
    (hr .x20 (by decide)).trans h.base, (hr .x21 (by decide)).trans h.answer,
    (hr .x22 (by decide)).trans h.wire, (hr .x23 (by decide)).trans h.radix,
    (hr .x26 (by decide)).trans h.level, (hr .x27 (by decide)).trans h.head, hm.trans h.pos⟩

private theorem below8 {d i : Nat} (hd : d < 4) (hi : i < 2 ^ d) : i < 8 :=
  lt_of_lt_of_le hi (pow_le_pow_right₀ (by decide) (by omega : d ≤ 3))

theorem merge_pair (s : MachineState) (d i index : Nat) (ta : Word) (l r : NodeM)
    (hd : d < 4) (hi : i < 2 ^ d) (h : Cursor s d i index ta)
    (hl : At s (nodeSlot (2 * i)) l) (hr : At s (nodeSlot (2 * i + 1)) r) :
    SimRun signImage s (qQuery (reqBgsTopMerge d i ta l r)) 56
      (fun t ans c => Cursor t d (i + 1) index ta ∧ At t (nodeSlot i) (loNodeM ans) ∧
        MemEqOutside (pairFrame i) s t ∧ AnswerAt t ans ∧ c = ⟨56, 194, 1, 1⟩) := by
  let u := test.res.toState s
  obtain ⟨hs, hp, huReg, huMem⟩ := more s d i index ta hd hi h
  have hc := h.ctx.transport (t := u) (fun g hg => huReg g (by
    simp [contextRegs] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (huMem _)
  let v := call.res.toState u
  obtain ⟨hcall, hvPc, hvRa, hv10, hv11, hv12, hv13, hv14, hv15, hv25, hvRegs, hvMem⟩ :=
    enter u d i index ta l r hd hi hp hc ((huReg .x9 (by decide)).trans h.counter)
      ((huReg .x24 (by decide)).trans h.offset)
      ⟨(huMem _).trans hl.1, (huMem _).trans hl.2⟩
      ⟨(huMem _).trans hr.1, (huMem _).trans hr.2⟩
  have hquery := top_merge_m v ta d i l r hvPc hv10 hv11 hv12 hv13 hv14 hv15
  refine (SimRun.steps_then (hs.trans hcall) hquery).then_steps_var (M := 22) ?_
  rintro w a c ⟨c', ⟨hwPc, _, h0, h1, h2, h3, hwRegs, hwMem, rfl⟩, _, rfl⟩ _
  have hreg (g : Reg) (h₁ : g ∉ [.x5, .x10, .x11, .x12, .x16])
      (h₂ : g ∉ callClobbers) (h₃ : g ∉ [.x10]) : w.getReg g = s.getReg g :=
    (hwRegs g h₁).trans ((hvRegs g h₂).trans (huReg g h₃))
  have hm : MemEqOutside hashFrame s w :=
    (SignBgsRunMem.no_stores (fun a => (hvMem a).trans (huMem a)) hashFrame).trans hwMem
  have he := h.ctx.transport (t := w) (fun g hg => by
    simp [contextRegs] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact (hwRegs _ (by decide)).trans (show v.getReg .x8 = s.getReg .x8 from h.ctx.digestReg.symm)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact (hwRegs _ (by decide)).trans (show v.getReg .x20 = s.getReg .x20 from h.ctx.base.symm)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact hreg _ (by decide) (by decide) (by decide)
    · exact hreg _ (by decide) (by decide) (by decide)) (hm _ (by decide))
  have hi' := below8 hd hi
  obtain ⟨ht, htPc, htSlot, ht9, ht24, htRegs, htMem⟩ :=
    store_answer w d i index ta a hi' (hwPc.trans (by rw [hvRa]; decide)) ⟨h0, h1, h2, h3⟩ he
      ((hreg .x9 (by decide) (by decide) (by decide)).trans h.counter)
      ((hreg .x24 (by decide) (by decide) (by decide)).trans h.offset)
      ((hwRegs .x25 (by decide)).trans hv25)
  let t := store.res.toState w
  have hf := hm.append htMem
  have hx : Context t d index ta := by
    apply he.transport
    · intro g hg
      simp [contextRegs] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact htRegs _ (by decide)
      · exact htRegs _ (by decide)
      · exact htRegs _ (by decide)
      · change (0x00ffffffffffffff#64 : Word) = _
        exact he.mask.symm
      · simp only [t, Result.toState_getReg, store.res, RegFile.get, E.eval, he.base]
      · simp only [t, Result.toState_getReg, store.res, RegFile.get, E.eval, he.answer]
      · exact htRegs _ (by decide)
      · simp only [t, Result.toState_getReg, store.res, RegFile.get, E.eval, he.radix]
      · exact htRegs _ (by decide)
      · exact htRegs _ (by decide)
    · apply htMem
      simp only [List.mem_singleton, forall_eq, node_nat i (by omega), Prod.fst, Prod.snd]
      change 0xfff650 < 0xfff478 + 16 * i ∨ 0xfff478 + 16 * i + 16 ≤ 0xfff650
      omega
  have keepAnswer (a' : Word) (ha' : a'.toNat < 0xfff478) : t.getMem a' = w.getMem a' := by
    apply htMem
    intro rg hrg
    simp only [List.mem_singleton] at hrg
    subst rg
    simp only [node_nat i (by omega), Prod.fst]
    exact .inl (by omega)
  have htAns : AnswerAt t a :=
    ⟨(keepAnswer _ (by decide)).trans h0, (keepAnswer _ (by decide)).trans h1,
      (keepAnswer _ (by decide)).trans h2, (keepAnswer _ (by decide)).trans h3⟩
  exact ⟨22, 31, t, le_rfl, ht, ⟨htPc, hx, ht9, ht24⟩, htSlot, hf, htAns, rfl⟩

theorem run_row (s : MachineState) (d index : Nat) (ta : Word)
    (xs : Fin (2 ^ (d + 1)) → NodeM) (hd : d < 4) (hs : Cursor s d 0 index ta)
    (hx : ∀ j : Fin (2 ^ (d + 1)), At s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (mergeM ta d xs) (2 ^ d * 56)
      (fun t ys c => Cursor t d (2 ^ d) index ta ∧
        (∀ j : Fin (2 ^ d), At t (nodeSlot j.val) (ys j)) ∧
        MemEqOutside rowFrame s t ∧ c.cycles ≤ 2 ^ d * 194 ∧
        c.blocks = 2 ^ d ∧ c.calls = 2 ^ d) := by
  let Inv (i : Nat) (t : MachineState) : Prop :=
    Cursor t d i index ta ∧ ∀ j : Fin (2 ^ (d + 1)), 2 * i ≤ j.val →
      At t (nodeSlot j.val) (xs j)
  have hwidth : 2 ^ (d + 1) ≤ 16 := pow_le_pow_right₀ (by decide) (by omega : d + 1 ≤ 4)
  have hdouble : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  unfold mergeM
  refine (SignBgsRunLoop.run_row signImage _ Inv (fun j t x => At t (nodeSlot j) x)
    rowFrame (2 ^ d) 56 194 1 ?_ (2 ^ d) 0 s (by simp) ⟨hs, fun j _ => hx j⟩).conseq le_rfl ?_
  · intro j hj t ht
    have hl : 2 * j < 2 ^ (d + 1) := by rw [hdouble]; omega
    have hh : 2 * j + 1 < 2 ^ (d + 1) := by rw [hdouble]; omega
    let l := SignBgsLevel.cell xs (2 * j)
    let r := SignBgsLevel.cell xs (2 * j + 1)
    have hrun := merge_pair t d j index ta l r hd hj ht.1
      (by simpa only [l, SignBgsLevel.cell, Nat.mod_eq_of_lt hl] using ht.2 ⟨2 * j, hl⟩ le_rfl)
      (by simpa only [r, SignBgsLevel.cell, Nat.mod_eq_of_lt hh] using ht.2 ⟨2 * j + 1, hh⟩ (by simp))
    change SimRun signImage t (_ >>= pure ∘ loNodeM) _ _
    rw [← map_eq_bind_pure_comp]
    refine (hrun.map loNodeM).conseq le_rfl ?_
    rintro u y c ⟨a, ⟨hc, hslot, hm, _, rfl⟩, rfl⟩ _
    have hj' := below8 hd hj
    have keep (k : Nat) (hk : k < 16) (hne : k ≠ j) (v : NodeM)
        (hv : At t (nodeSlot k) v) : At u (nodeSlot k) v := by
      apply at_frame hv hm (by rw [node_nat k hk]; omega)
      intro rg hrg
      simp only [pairFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl <;> simp only [node_nat k hk, node_nat j (by omega), Prod.fst, Prod.snd] <;> omega
    have hf : MemEqOutside rowFrame t u := by
      apply widen_frame hm
      intro rg hrg
      simp only [pairFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl
      · exact ⟨_, by simp [rowFrame, hashFrame], le_rfl, le_rfl⟩
      · exact ⟨_, by simp [rowFrame, hashFrame], le_rfl, le_rfl⟩
      · refine ⟨(0xfff478, 0xfff578), by simp [rowFrame, hashFrame], ?_, ?_⟩ <;>
          simp only [node_nat j (by omega), Prod.fst, Prod.snd] <;> omega
    refine ⟨⟨hc, ?_⟩, hslot, hf, fun k hk v hv => keep k (by omega) (by omega) v hv,
      le_rfl, rfl, rfl⟩
    intro k hk
    have hk' := k.isLt
    exact keep k.val (by omega) (by omega) _ (ht.2 k (by omega))
  · rintro t y c ⟨ht, hslots, hm, _, hc, hb, ha⟩ _
    simp only [Nat.zero_add, Nat.mul_one] at ht hslots hb ha
    exact ⟨ht.1, hslots, hm, hc, hb, ha⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopM
