import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeStore
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeRow

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (cell mergeRow)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

abbrev frame : List (Nat × Nat) := hashFrame ++ [(0xfff258, 0xfff3d8)]

structure Cursor (s : MachineState) (r o d i : Nat) (ta : Word) : Prop where
  pc : s.pc = 0x308c#64
  leftIdx : s.getReg .x8 = BitVec.ofNat 64 (2 * i)
  idx : s.getReg .x9 = BitVec.ofNat 64 i
  header : s.getReg .x18 = w0BgsMerge r o d 0
  ansReg : s.getReg .x20 = 0x1180#64
  mask : s.getReg .x21 = 0x00ffffffffffffff#64
  stride : s.getReg .x22 = 24#64
  nodes : s.getReg .x23 = nodeSlot 0
  posReg : s.getReg .x24 = digest
  radix : s.getReg .x25 = 139#64
  level : s.getReg .x26 = BitVec.ofNat 64 d
  pos : s.getMem digest = ta
  stack : s.getReg .x2 = treeStack

shrincs_block test := symRun {} sign_block_308c 0x308c#64 3

theorem branch (s : MachineState) (r o d i : Nat) (ta : Word)
    (hd : d < 4) (hi : i ≤ 2 ^ d) (h : Cursor s r o d i ta) :
    let t := test.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = (if i < 2 ^ d then 0x3094#64 else 0x3138#64) ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨symRun_sound test codeAt_sign_block_308c s h.pc (by simp [Result.obligs, test.res, Oblig.all]),
    ?_, Base.SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, test.res, E.eval, CmpOp.eval, BinOp.eval, h.idx, h.level]
  interval_cases d <;> norm_num at hi ⊢ <;> interval_cases i <;> decide

private theorem slot_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff258 + 24 * i := by
  unfold nodeSlot
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem keep_slot {s t : MachineState} {v : NodeC} (i j : Nat)
    (hi : i < 16) (hj : j < 16) (hne : j ≠ i)
    (h : SlotAt s (nodeSlot j) v)
    (hm : MemEqOutside (hashFrame ++ [((nodeSlot i).toNat, (nodeSlot i).toNat + 24)]) s t) :
    SlotAt t (nodeSlot j) v := by
  apply slot_frame (nodeSlot_valid j hj) h hm
  intro rg hrg
  simp only [hashFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;>
    rw [slot_nat j hj] <;>
    first | omega | (rw [slot_nat i hi]; omega)

theorem run_pair (s : MachineState) (r o d i : Nat) (ta : Word) (l rr : NodeC)
    (hr : r < 12) (ho : o < 256) (hd : d < 4) (hi : i < 2 ^ d)
    (h : Cursor s r o d i ta)
    (hl : SlotAt s (nodeSlot (2 * i)) l) (hrr : SlotAt s (nodeSlot (2 * i + 1)) rr) :
    SimRun signImage s (qQuery (reqBgsMerge r o d i ta l rr)) 68
      (fun t ans c => Cursor t r o d (i + 1) ta ∧ SlotAt t (nodeSlot i) (loNodeC ans) ∧
        MemEqOutside frame s t ∧
        (∀ j < 16, j ≠ i → ∀ v, SlotAt s (nodeSlot j) v → SlotAt t (nodeSlot j) v) ∧
        c = ⟨68, 215, 1, 1⟩) := by
  have hi' : i < 8 := by
    have hh : 2 ^ d ≤ 8 := pow_le_pow_right₀ (by decide) (by omega : d ≤ 3)
    omega
  let u := test.res.toState s
  obtain ⟨hs, hp, hregs, hm⟩ := branch s r o d i ta hd hi.le h
  have hpc : u.pc = 0x3094#64 := hp.trans (if_pos hi)
  have he (j : Nat) (v : NodeC) (hSlot : SlotAt s (nodeSlot j) v) : SlotAt u (nodeSlot j) v :=
    ⟨(hm _).trans hSlot.1, (hm _).trans hSlot.2.1, (hm _).trans hSlot.2.2⟩
  have hcall := SignBgsRunMergeCall.merge_pair u r o d i ta l rr hr ho hd hi' hpc
    ((hregs .x8 (by decide)).trans h.leftIdx) ((hregs .x9 (by decide)).trans h.idx)
    ((hregs .x22 (by decide)).trans h.stride) ((hregs .x23 (by decide)).trans h.nodes)
    ((hregs .x24 (by decide)).trans h.posReg) ((hm _).trans h.pos)
    ((hregs .x18 (by decide)).trans h.header) (he _ _ hl) (he _ _ hrr)
  refine (SimRun.steps_then hs hcall).then_steps_var (M := 25) ?_
  rintro v a c ⟨c', ⟨hvPc, hvAns, hv19, hv22, hv23, hv24, hvReg, hvMem, rfl⟩, _, rfl⟩ _
  have hreg (r : Reg) (hn : r ∉ SignBgsRunMergeCall.enterClobbers ++ VerifyMergeChain.clobbers)
      (hm : r ∉ [.x10]) : v.getReg r = s.getReg r := (hvReg r hn).trans (hregs r hm)
  obtain ⟨ht, htPc, htSlot, ht8, ht9, htReg, htMem⟩ :=
    SignBgsRunMergeStore.store_merge v i a hi' hvPc hvAns hv19
      ((hreg .x20 (by decide) (by decide)).trans h.ansReg)
      ((hreg .x21 (by decide) (by decide)).trans h.mask)
      hv22 hv23 ((hreg .x25 (by decide) (by decide)).trans h.radix)
  let t := SignBgsRunMergeStore.store.res.toState v
  have hframe := (SignBgsRunMem.no_stores hm hashFrame |>.trans hvMem).append htMem
  refine ⟨25, 37, t, le_rfl, ht, ⟨⟨htPc, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩,
    htSlot, ?_, fun j hj hne v hslot => keep_slot i j (by omega) hj hne hslot hframe, rfl⟩⟩
  · rw [ht8, hreg .x8 (by decide) (by decide), h.leftIdx, bv_ofNat_add]
    congr 1
  · rw [ht9, hreg .x9 (by decide) (by decide), h.idx, bv_ofNat_add]
  · exact (htReg .x18 (by decide)).trans ((hreg .x18 (by decide) (by decide)).trans h.header)
  · exact (htReg .x24 (by decide)).trans hv24
  · exact (htReg .x26 (by decide)).trans ((hreg .x26 (by decide) (by decide)).trans h.level)
  · exact (hframe digest (by
      intro rg hrg
      simp only [hashFrame, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl
      · decide
      · decide
      · simp only [Prod.fst, Prod.snd, slot_nat i (by omega)]
        change 0xfff650 < 0xfff258 + 24 * i ∨ 0xfff258 + 24 * i + 24 ≤ 0xfff650
        omega)).trans h.pos
  · exact (htReg .x2 (by decide)).trans ((hreg .x2 (by decide) (by decide)).trans h.stack)
  · apply widen_frame hframe
    intro rg hrg
    simp only [hashFrame, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hrg
    rcases hrg with rfl | rfl | rfl
    · exact ⟨_, by simp [frame, hashFrame], le_rfl, le_rfl⟩
    · exact ⟨_, by simp [frame, hashFrame], le_rfl, le_rfl⟩
    · refine ⟨(0xfff258, 0xfff3d8), by simp [frame, hashFrame], ?_, ?_⟩ <;>
        simp only [Prod.fst, Prod.snd, slot_nat i (by omega)] <;> omega

/-- Merge a complete in-place level. The induction retains the unconsumed
children alongside the parent slots written so far. -/
theorem run_row (s : MachineState) (r o d : Nat) (ta : Word)
    (xs : Fin (2 ^ (d + 1)) → NodeC × NodeC) (hr : r < 12) (ho : o < 256) (hd : d < 4)
    (hs : Cursor s r o d 0 ta)
    (hx : ∀ j : Fin (2 ^ (d + 1)), SlotAt s (nodeSlot j.val) (xs j).2) :
    SimRun signImage s (mergeRow ta r o d xs) (2 ^ d * 68)
      (fun t ys c => Cursor t r o d (2 ^ d) ta ∧
        (∀ j : Fin (2 ^ d), SlotAt t (nodeSlot j.val) (ys j)) ∧ MemEqOutside frame s t ∧
        c.cycles ≤ 2 ^ d * 215 ∧ c.blocks = 2 ^ d ∧ c.calls = 2 ^ d) := by
  let Inv (i : Nat) (t : MachineState) : Prop :=
    Cursor t r o d i ta ∧ ∀ j : Fin (2 ^ (d + 1)), 2 * i ≤ j.val →
      SlotAt t (nodeSlot j.val) (xs j).2
  have hwidth : 2 ^ (d + 1) ≤ 16 := pow_le_pow_right₀ (by decide) (by omega : d + 1 ≤ 4)
  have hdouble : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  unfold mergeRow
  refine (SignBgsRunLoop.run_row signImage _ Inv (fun j t x => SlotAt t (nodeSlot j) x)
    frame (2 ^ d) 68 215 1 ?_ (2 ^ d) 0 s (by simp) ⟨hs, fun j _ => hx j⟩).conseq le_rfl ?_
  · intro j hj t ht
    have hl : 2 * j < 2 ^ (d + 1) := by rw [hdouble]; omega
    have hh : 2 * j + 1 < 2 ^ (d + 1) := by rw [hdouble]; omega
    have hrun := run_pair t r o d j ta (cell xs (2 * j)).2 (cell xs (2 * j + 1)).2
      hr ho hd hj ht.1
      (by simpa only [cell, Nat.mod_eq_of_lt hl] using ht.2 ⟨2 * j, hl⟩ le_rfl)
      (by simpa only [cell, Nat.mod_eq_of_lt hh] using ht.2 ⟨2 * j + 1, hh⟩ (by simp))
    change SimRun signImage t (_ >>= pure ∘ loNodeC) _ _
    rw [← map_eq_bind_pure_comp]
    refine (hrun.map loNodeC).conseq le_rfl ?_
    rintro u y c ⟨ans, ⟨hc, hslot, hm, hkeep, rfl⟩, rfl⟩ _
    refine ⟨⟨hc, ?_⟩, hslot, hm, ?_, le_rfl, rfl, rfl⟩
    · intro k hk
      have hk' := k.isLt
      exact hkeep k.val (by omega) (by omega) _ (ht.2 k (by omega))
    · intro k hk v hv
      exact hkeep k (by omega) (by omega) v hv
  · rintro t y c ⟨ht, hslots, hm, _, hc, hb, ha⟩ _
    simp only [Nat.zero_add, Nat.mul_one] at ht hslots hb ha
    exact ⟨ht.1, hslots, hm, hc, hb, ha⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMergeRow
