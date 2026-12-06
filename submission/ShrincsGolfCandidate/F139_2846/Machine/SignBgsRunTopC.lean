import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopStart
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (signStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (ownerSlot rowBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopStart (nodeBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (fixed_frame no_stores)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (top_merge_c hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

open private merkleHigh from ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 5

def nodeSlot (i : Nat) : Word := BitVec.ofNat 64 (0xfff478 + 16 * i)

def At (s : MachineState) (p : Word) (x : NodeM) : Prop :=
  s.getMem p = (packNodeM x).1 ∧ s.getMem (p + 8#64) = (packNodeM x).2

structure Cursor (s : MachineState) (i : Nat) (ta : Word) : Prop where
  pc : s.pc = if i < 16 then 0x1bdc#64 else 0x1c7c#64
  stack : s.getReg .x2 = signStack
  digestReg : s.getReg .x8 = digest
  header : s.getReg .x9 = w0BgsTopMerge 4 i
  mask : s.getReg .x19 = 0x00ffffffffffffff#64
  input : s.getReg .x20 = ownerSlot 0 (2 * i)
  answer : s.getReg .x21 = 0x1180#64
  remaining : s.getReg .x22 = BitVec.ofNat 64 (16 - i)
  output : s.getReg .x23 = nodeSlot i + 8#64
  radix : s.getReg .x24 = 139#64
  stride : s.getReg .x25 = 4096#64
  pos : s.getMem digest = ta

private def callInit : SymState :=
  { SymState.init with regs := { RegFile.init with r2 := .c signStack, r8 := .c digest } }

private def storeInit : SymState :=
  { SymState.init with regs := { RegFile.init with
    r19 := .c 0x00ffffffffffffff#64, r21 := .c 0x1180#64, r24 := .c 139#64, r25 := .c 4096#64 } }

private def branchCode := sign_block_1b88.drop 20
private theorem branchAt : CodeAt signImage 0x1bd8#64 branchCode :=
  CodeAt.sub codeAt_sign_block_1b88 20 1 (by decide)

shrincs_block test := symRun {} branchCode 0x1bd8#64 2
shrincs_block call := pathRun {} signImage sign_pc_merge_c 19 0x1bdc#64 callInit
shrincs_block store := symRunAux {} sign_block_1c24 0x1c24#64 23 storeInit

abbrev leftBuffer : Word := signStack + 32#64
abbrev rightBuffer : Word := signStack + 8#64
abbrev copyFrame : List (Nat × Nat) := [(0xfff448, 0xfff458 + 8), (0xfff460, 0xfff478)]
abbrev frame (i : Nat) : List (Nat × Nat) :=
  copyFrame ++ hashFrame ++ [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)]
abbrev callClobbers : List Reg := [.x1, .x2, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
abbrev storeClobbers : List Reg := [.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
  .x19, .x20, .x21, .x22, .x23, .x24, .x25]

/-- The first owner-tree pair is preceded by a loop-count check. -/
theorem first_branch (s : MachineState) (hpc : s.pc = 0x1bd8#64)
    (hcount : s.getReg .x22 = 16#64) :
    let t := test.res.toState s
    Steps signImage s 1 1 t ∧ t.pc = 0x1bdc#64 ∧ RegsPreserved [] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  refine ⟨symRun_sound test branchAt s hpc (by simp [Result.obligs, test.res, Oblig.all]),
    ?_, Base.SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, test.res, E.eval, CmpOp.eval, hcount]
  decide

private theorem enter (s : MachineState) (i : Nat) (ta : Word) (l r : NodeC)
    (hi : i < 16) (h : Cursor s i ta)
    (hl : SlotAt s (ownerSlot 0 (2 * i)) l) (hr : SlotAt s (ownerSlot 0 (2 * i + 1)) r) :
    let t := call.res.toState s
    Steps signImage s 18 18 t ∧ t.pc = sign_pc_merge_c ∧ t.getReg .x1 = 0x1c24#64 ∧
      t.getReg .x2 = signStack ∧ t.getReg .x8 = digest ∧
      t.getReg .x12 = leftBuffer ∧ t.getReg .x13 = rightBuffer ∧
      SlotAt t leftBuffer l ∧ SlotAt t rightBuffer r ∧
      t.getReg .x10 = w0BgsTopMerge 4 i ∧ t.getReg .x11 = ta ∧
      RegsPreserved callClobbers s t ∧ MemEqOutside copyFrame s t := by
  have hp := h.pc.trans (if_pos hi)
  have huSP : s.getReg .x2 = signStack := h.stack
  have huDP : s.getReg .x8 = digest := h.digestReg
  have huIn : s.getReg .x20 = ownerSlot 0 (2 * i) := h.input
  have he : callInit.toState s 0x1bdc#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact huSP.symm | exact huDP.symm
  have hobl : ∀ o ∈ call.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [call.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        huIn, ownerSlot, rowBase]
  have hs₂ := (pathRun_sound {} signImage sign_pc_merge_c s 19 0x1bdc#64 callInit
    call.res call hobl).1
  rw [he] at hs₂
  obtain ⟨hl0, hl1, hl2⟩ := hl
  obtain ⟨hr0, hr1, hr2⟩ := hr
  have hleft : SlotAt (call.res.toState s) leftBuffer l := by
    interval_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [call.res, memEval, E.eval, Addr.eval, BinOp.eval, huIn,
        ownerSlot, rowBase, leftBuffer, signStack] <;> first | exact hl0 | exact hl1 | exact hl2
  have hright : SlotAt (call.res.toState s) rightBuffer r := by
    interval_cases i <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [call.res, memEval, E.eval, Addr.eval, BinOp.eval, huIn,
        ownerSlot, rowBase, rightBuffer, signStack] <;> first | exact hr0 | exact hr1 | exact hr2
  exact ⟨hs₂, rfl, rfl, rfl, rfl, rfl, rfl, hleft, hright, h.header, h.pos,
    Base.SymState.regsPreserved rfl s _, fixed_frame s call.res _ rfl⟩

private theorem store_answer (s : MachineState) (i : Nat) (a : BitVec 256)
    (hi : i < 16) (hpc : s.pc = 0x1c24#64) (ha : AnswerAt s a)
    (h19 : s.getReg .x19 = 0x00ffffffffffffff#64) (h21 : s.getReg .x21 = 0x1180#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (16 - i))
    (h23 : s.getReg .x23 = nodeSlot i + 8#64)
    (h24 : s.getReg .x24 = 139#64) (h25 : s.getReg .x25 = 4096#64) :
    let t := store.res.toState s
    Steps signImage s 22 31 t ∧
      t.pc = (if i + 1 < 16 then 0x1bdc#64 else 0x1c7c#64) ∧
      At t (nodeSlot i) (loNodeM a) ∧
      t.getReg .x9 = s.getReg .x9 + 4096#64 ∧
      t.getReg .x20 = s.getReg .x20 + 48#64 ∧
      t.getReg .x22 = BitVec.ofNat 64 (16 - (i + 1)) ∧
      t.getReg .x23 = nodeSlot (i + 1) + 8#64 ∧
      RegsPreserved storeClobbers s t ∧
      MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)] s t := by
  have he : storeInit.toState s 0x1c24#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h19.symm | exact h21.symm | exact h24.symm | exact h25.symm
  have hobl : ∀ o ∈ store.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases i <;>
      simp (config := {decide := true}) [store.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, h23, nodeSlot]
  have hs := (symRunAux_sound {} signImage s sign_block_1c24 0x1c24#64 23 storeInit
    store.res store codeAt_sign_block_1c24 hobl).1
  rw [he] at hs
  obtain ⟨h0, h1, h2, h3⟩ := ha
  have hslot : At (store.res.toState s) (nodeSlot i) (loNodeM a) := by
    let q := nodeSlot i
    have hq : q + 8#64 + 0xfffffffffffffff8#64 = q := by rw [BitVec.add_assoc]; simp
    have hne : q + 8#64 ≠ q := by
      intro hq
      have hh := CommonSub.word_add_cancel_left (show q + 8#64 = q + 0#64 by simpa using hq)
      contradiction
    have hh := merkleHigh a
    refine ⟨?_, ?_⟩
    · change (store.res.toState s).getMem q = (merkleWords a).1
      simp (config := {decide := true}) [store.res, memEval, E.eval, BinOp.eval, Addr.eval,
        show s.getReg .x23 = q + 8#64 from h23, hq, hne, Ne.symm hne, h0]
      rfl
    · change (store.res.toState s).getMem (q + 8#64) = (merkleWords a).2
      simpa (config := {decide := true}) [store.res, memEval, E.eval, BinOp.eval, Addr.eval,
        show s.getReg .x23 = q + 8#64 from h23, hq, hne, h1, h2, h3, digitWord, SignBgsRunLeafStore.low56,
        BitVec.or_comm, show ∀ w : Word, rv64_remu w 139#64 = w % 139#64 from fun _ => rfl] using hh
  have hf : MemEqOutside [((nodeSlot i).toNat, (nodeSlot i).toNat + 16)] s (store.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb e
    have hh := hb ((nodeSlot i).toNat, (nodeSlot i).toNat + 16) (by simp)
    rw [e] at hh
    simp only [store.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> interval_cases i <;>
      simp (config := {decide := true}) [Addr.eval, E.eval, h23, nodeSlot] at hh
  refine ⟨hs, ?_, hslot, rfl, rfl, ?_, ?_, Base.SymState.regsPreserved rfl s _, hf⟩
  · simp only [Result.toState_pc, store.res, E.eval, CmpOp.eval, BinOp.eval, h22]
    interval_cases i <;> decide
  · change s.getReg .x22 + 0xffffffffffffffff#64 = _
    rw [h22]
    interval_cases i <;> rfl
  · change s.getReg .x23 + 16#64 = _
    rw [h23]
    interval_cases i <;> rfl

/-- Issue one owner-tree query on two consecutive chain-node roots and
store the resulting packed Merkle node. -/
theorem merge_pair (s : MachineState) (i : Nat) (ta : Word) (l r : NodeC)
    (hi : i < 16) (h : Cursor s i ta)
    (hl : SlotAt s (ownerSlot 0 (2 * i)) l) (hr : SlotAt s (ownerSlot 0 (2 * i + 1)) r) :
    SimRun signImage s (qQuery (reqBgsTopMerge4 i ta l r)) 65
      (fun t ans c => Cursor t (i + 1) ta ∧ At t (nodeSlot i) (loNodeM ans) ∧
        MemEqOutside (frame i) s t ∧ t.getReg .x18 = s.getReg .x18 ∧ c = ⟨65, 203, 1, 1⟩) := by
  let u := call.res.toState s
  obtain ⟨hs, huPc, huRa, huSp, hu8, hu12, hu13, hul, hur, hu10, hu11, huRegs, huMem⟩ :=
    enter s i ta l r hi h hl hr
  have hc := top_merge_c u leftBuffer rightBuffer ta i l r huPc
    (by unfold SlotValid; decide) (by unfold SlotValid; decide) hu12 hu13 hul hur hu10 hu11
  refine (SimRun.steps_then hs hc).then_steps_var (M := 22) ?_
  rintro v a c ⟨c', ⟨hvPc, hvAns, hvRegs, hvMem, rfl⟩, _, rfl⟩ _
  have hvP : v.pc = 0x1c24#64 := hvPc.trans (by rw [huRa]; decide)
  have hreg (g : Reg) (h₁ : g ∉ VerifyMergeChain.clobbers) (h₂ : g ∉ callClobbers) :
      v.getReg g = s.getReg g := (hvRegs g h₁).trans (huRegs g h₂)
  obtain ⟨ht, htPc, htSlot, ht9, ht20, ht22, ht23, htRegs, htMem⟩ :=
    store_answer v i a hi hvP hvAns
      ((hreg .x19 (by decide) (by decide)).trans h.mask)
      ((hreg .x21 (by decide) (by decide)).trans h.answer)
      ((hreg .x22 (by decide) (by decide)).trans h.remaining)
      ((hreg .x23 (by decide) (by decide)).trans h.output)
      ((hreg .x24 (by decide) (by decide)).trans h.radix)
      ((hreg .x25 (by decide) (by decide)).trans h.stride)
  have hm := (huMem.append hvMem).append htMem
  let t := store.res.toState v
  refine ⟨22, 31, t, le_rfl, ht, ⟨⟨htPc, (htRegs .x2 (by decide)).trans ((hvRegs .x2 (by decide)).trans huSp),
    (htRegs .x8 (by decide)).trans ((hvRegs .x8 (by decide)).trans hu8), ?_, rfl, ?_, rfl,
    ht22, ht23, rfl, rfl, ?_⟩, htSlot, hm,
    (htRegs .x18 (by decide)).trans (hreg .x18 (by decide) (by decide)), rfl⟩⟩
  · rw [ht9, hreg .x9 (by decide) (by decide), h.header]
    interval_cases i <;> rfl
  · rw [ht20, hreg .x20 (by decide) (by decide), h.input]
    interval_cases i <;> rfl
  · exact (hm digest (by interval_cases i <;> decide)).trans h.pos

open private mergeC from ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

abbrev rowFrame : List (Nat × Nat) := copyFrame ++ hashFrame ++ [(0xfff478, 0xfff578)]

private theorem node_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff478 + 16 * i := by
  unfold nodeSlot
  exact bv_ofNat_toNat_of_lt (by omega)

/-- Build the complete first owner-tree level and keep all 16 Merkle nodes
in the signing stack. -/
theorem run_row (s : MachineState) (ta : Word) (xs : Fin 32 → NodeC)
    (hs : Cursor s 0 ta)
    (hx : ∀ j : Fin 32, SlotAt s (ownerSlot 0 j.val) (xs j)) :
    SimRun signImage s (mergeC ta xs) (16 * 65)
      (fun t ys c => Cursor t 16 ta ∧ (∀ j : Fin 16, At t (nodeSlot j.val) (ys j)) ∧
        MemEqOutside rowFrame s t ∧ t.getReg .x18 = s.getReg .x18 ∧ c.cycles ≤ 16 * 203 ∧ c.blocks = 16 ∧ c.calls = 16) := by
  let Inv (i : Nat) (t : MachineState) := Cursor t i ta ∧ MemEqOutside rowFrame s t ∧ t.getReg .x18 = s.getReg .x18
  unfold mergeC
  refine (SignBgsRunLoop.run_row signImage _ Inv (fun j t x => At t (nodeSlot j) x)
    rowFrame 16 65 203 1 ?_ 16 0 s (by decide) ⟨hs, MemEqOutside.refl _ _, rfl⟩).conseq le_rfl ?_
  · intro j hj t ht
    have hc (i : Nat) (hi : i < 32) : SlotAt t (ownerSlot 0 i) (xs ⟨i, hi⟩) := by
      have hp := SignBgsRunLayout.ownerSlot_valid 0 i (by exact hi)
      apply SignBgsRunMem.slot_frame hp (hx ⟨i, hi⟩) ht.2.1
      have he : (ownerSlot 0 i).toNat = 0x5000 + 24 * i := by
        unfold ownerSlot
        exact bv_ofNat_toNat_of_lt (by unfold rowBase; omega)
      intro rg hr
      simp only [rowFrame, copyFrame, hashFrame, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [he, Prod.fst, Prod.snd] <;> omega
    let l := SignBgsLevel.cell (n := 5) xs (2 * j)
    let r := SignBgsLevel.cell (n := 5) xs (2 * j + 1)
    have hrun := merge_pair t j ta l r hj ht.1
      (by simpa only [l, SignBgsLevel.cell, show 2 ^ 5 = (32 : Nat) by decide, Nat.mod_eq_of_lt (show 2 * j < 32 by omega)] using hc (2 * j) (by omega))
      (by simpa only [r, SignBgsLevel.cell, show 2 ^ 5 = (32 : Nat) by decide, Nat.mod_eq_of_lt (show 2 * j + 1 < 32 by omega)] using hc (2 * j + 1) (by omega))
    change SimRun signImage t (qQuery (reqBgsTopMerge4 j ta l r) >>= pure ∘ loNodeM) _ _
    rw [← map_eq_bind_pure_comp]
    refine (hrun.map loNodeM).conseq le_rfl ?_
    rintro u y c ⟨a, ⟨hcur, hslot, hmem, h18, rfl⟩, rfl⟩ _
    have hf : MemEqOutside rowFrame t u := by
      apply SignBgsRunMem.widen_frame hmem
      intro rg hrg
      simp only [frame, copyFrame, hashFrame, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0xfff448, 0xfff458 + 8), by simp [rowFrame, copyFrame, hashFrame], le_rfl, le_rfl⟩
      · exact ⟨(0xfff460, 0xfff478), by simp [rowFrame, copyFrame, hashFrame], le_rfl, le_rfl⟩
      · exact ⟨(0x1000, 0x1040), by simp [rowFrame, copyFrame, hashFrame], le_rfl, le_rfl⟩
      · exact ⟨(0x1180, 0x11a0), by simp [rowFrame, copyFrame, hashFrame], le_rfl, le_rfl⟩
      · refine ⟨(0xfff478, 0xfff578), by simp [rowFrame, copyFrame, hashFrame], ?_, ?_⟩ <;>
          simp only [node_nat j hj, Prod.fst, Prod.snd] <;> omega
    refine ⟨⟨hcur, ht.2.1.trans hf, h18.trans ht.2.2⟩, hslot, hf, ?_, le_rfl, rfl, rfl⟩
    intro k hk z hz
    have hbase := node_nat k (by omega)
    have hadd : (nodeSlot k + 8#64).toNat = 0xfff478 + 16 * k + 8 := by
      rw [BitVec.toNat_add, hbase, show (8#64 : Word).toNat = 8 by rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have keep (p : Word) (hp : p.toNat = 0xfff478 + 16 * k ∨ p.toNat = 0xfff478 + 16 * k + 8) :=
      hmem p (by
        intro rg hrg
        simp only [frame, copyFrame, hashFrame, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl <;>
          simp only [Prod.fst, Prod.snd, node_nat j hj] <;> omega)
    exact ⟨(keep _ (.inl hbase)).trans hz.1, (keep _ (.inr hadd)).trans hz.2⟩
  · rintro t y c ⟨hcur, hslots, hm, _, hc, hb, ha⟩ _
    simp only [Nat.zero_add, Nat.mul_one] at hcur hslots hb ha
    exact ⟨hcur.1, hslots, hm, hcur.2.2, hc, hb, ha⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC
