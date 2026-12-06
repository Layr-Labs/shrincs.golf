import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopM

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopLevels

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (signStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC (At nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopM (Cursor Context at_frame node_nat header)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame no_stores)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.WireSlots (merkleAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (cell)

open private mergeM from ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 5

def siblingSlot (d : Nat) : Word := BitVec.ofNat 64 (0x2cd8 + 16 * (3 - d))

def siblingIndex (index : Nat) : Nat := (index / 2) ^^^ 1

structure Ready (s : MachineState) (level index : Nat) (ta : Word) : Prop where
  pc : s.pc = 0x1c94#64
  stack : s.getReg .x2 = signStack
  digestReg : s.getReg .x8 = digest
  selected : s.getReg .x18 = BitVec.ofNat 64 index
  mask : s.getReg .x19 = 0x00ffffffffffffff#64
  base : s.getReg .x20 = nodeSlot 0
  answer : s.getReg .x21 = 0x1180#64
  wire : s.getReg .x22 = 0x2cd8#64
  radix : s.getReg .x23 = 139#64
  levelReg : s.getReg .x26 = BitVec.ofNat 64 level
  pos : s.getMem digest = ta

shrincs_block init := pathRun {} signImage 0x1c94#64 7 0x1c7c#64 SymState.init

theorem start_levels (s : MachineState) (index : Nat) (ta : Word)
    (h : SignBgsRunTopC.Cursor s 16 ta) (hi : s.getReg .x18 = BitVec.ofNat 64 index) :
    let t := init.res.toState s
    Steps signImage s 6 6 t ∧ Ready t 4 index ta ∧ ∀ a, t.getMem a = s.getMem a := by
  have hp := h.pc.trans (if_neg (by decide : ¬ (16 : Nat) < 16))
  have hs := (pathRun_sound {} signImage 0x1c94#64 s 7 0x1c7c#64 SymState.init
    init.res init (by simp [init.res])).1
  rw [← hp, SymState.init_toState] at hs
  refine ⟨hs, ⟨rfl, h.stack, h.digestReg, hi, h.mask, ?_, h.answer, rfl, rfl, rfl, h.pos⟩,
    fun _ => rfl⟩
  change s.getReg .x2 + 56#64 = nodeSlot 0
  rw [h.stack]
  rfl

private def saveInit : SymState :=
  { SymState.init with regs := { RegFile.init with r20 := .c (nodeSlot 0), r22 := .c 0x2cd8#64 } }

shrincs_block save := symRunAux { noAlias := true } sign_block_1c94 0x1c94#64 19 saveInit

theorem sibling_lt {d index : Nat} (hi : index < 2 ^ (d + 2)) :
    siblingIndex index < 2 ^ (d + 1) := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    rwa [← pow_succ]
  · exact Nat.one_lt_two_pow (by omega)

private theorem selected_shift (index : Nat) (hi : index < 32) :
    (wordResult .srl ((BitVec.ofNat 64 index).truncate 32) 1#32).signExtend 64 =
      BitVec.ofNat 64 (index / 2) := by
  interval_cases index <;> rfl

private theorem next_level_word (d : Nat) (hd : d < 4) :
    BitVec.ofNat 64 (d + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 d := by
  interval_cases d <;> rfl

theorem save_sibling (s : MachineState) (d index : Nat) (ta : Word) (x : NodeM)
    (hd : d < 4) (hi : index < 2 ^ (d + 2)) (h : Ready s (d + 1) index ta)
    (hx : At s (nodeSlot (siblingIndex index)) x) :
    let t := save.res.toState s
    Steps signImage s 18 18 t ∧ Cursor t d 0 (index / 2) ta ∧ At t (siblingSlot d) x ∧
      MemEqOutside [((siblingSlot d).toNat, (siblingSlot d).toNat + 16)] s t := by
  have he : saveInit.toState s 0x1c94#64 = s := by
    refine MachineState.ext' ?_ rfl rfl h.pc.symm rfl rfl rfl rfl
    funext g
    cases g <;> first | rfl | exact h.base.symm | exact h.wire.symm
  have hi' : index < 32 :=
    lt_of_lt_of_le hi (pow_le_pow_right₀ (by decide) (by omega : d + 2 ≤ 5))
  have hobl : ∀ o ∈ save.res.st.obl, o.holds s := by
    apply (Oblig.all_iff _ _).mp
    interval_cases d <;> interval_cases index <;>
      simp (config := {decide := true}) [save.res, Oblig.all, Oblig.holds, E.eval, Addr.eval,
        BinOp.eval, UnOp.eval, h.selected, h.levelReg, nodeSlot]
  have hs := (symRunAux_sound { noAlias := true } signImage s sign_block_1c94 0x1c94#64 19 saveInit
    save.res save codeAt_sign_block_1c94 hobl).1
  rw [he] at hs
  have hf : MemEqOutside [((siblingSlot d).toNat, (siblingSlot d).toNat + 16)] s
      (save.res.toState s) := by
    apply SymState.memEqOutside s
    intro kv hk b hb e
    have hh := hb ((siblingSlot d).toNat, (siblingSlot d).toNat + 16) (by simp)
    rw [e] at hh
    simp only [save.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> interval_cases d <;>
      simp (config := {decide := true}) [Addr.eval, E.eval, BinOp.eval, h.levelReg, siblingSlot] at hh
  have hpos : (save.res.toState s).getMem digest = ta :=
    (hf digest (by interval_cases d <;> decide)).trans h.pos
  refine ⟨hs, ⟨rfl, ⟨h.stack, h.digestReg, ?_, h.mask, rfl, h.answer, rfl, h.radix, ?_, ?_, hpos⟩,
    rfl, rfl⟩, ?_, hf⟩
  · change (wordResult .srl ((s.getReg .x18).truncate 32) 1#32).signExtend 64 = _
    rw [h.selected]
    exact selected_shift index hi'
  · change s.getReg .x26 + 0xffffffffffffffff#64 = _
    rw [h.levelReg]
    exact next_level_word d hd
  · change ((s.getReg .x26 + 0xffffffffffffffff#64) <<< 32 >>> 24) + 20#64 = header d
    rw [h.levelReg]
    interval_cases d <;> rfl
  · obtain ⟨h0, h1⟩ := hx
    refine ⟨?_, ?_⟩ <;> interval_cases d <;> interval_cases index <;>
      simp (config := {decide := true}) [save.res, memEval, E.eval, BinOp.eval, UnOp.eval, Addr.eval,
        h.selected, h.levelReg, siblingSlot, siblingIndex, nodeSlot] <;> first | exact h0 | exact h1

shrincs_block nextBranch := symRun {} sign_block_1c90 0x1c90#64 2

theorem exit_row (s : MachineState) (d index : Nat) (ta : Word)
    (hd : d < 4) (h : Cursor s d (2 ^ d) index ta) :
    let t := nextBranch.res.toState (SignBgsRunTopM.test.res.toState s)
    Steps signImage s 3 3 t ∧ t.pc = (if d = 0 then 0x1d80#64 else 0x1c94#64) ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let v := SignBgsRunTopM.test.res.toState s
  have hs := symRun_sound SignBgsRunTopM.test codeAt_sign_block_1cdc s h.pc
    (by simp [Result.obligs, SignBgsRunTopM.test.res, Oblig.all])
  have hv : v.pc = 0x1c90#64 := by
    simp only [v, Result.toState_pc, SignBgsRunTopM.test.res, E.eval, BinOp.eval, CmpOp.eval, h.counter, h.ctx.level]
    interval_cases d <;> decide
  have hg : RegsPreserved [.x10] s v := Base.SymState.regsPreserved rfl s _
  have ht : RegsPreserved [.x10] v (nextBranch.res.toState v) := Base.SymState.regsPreserved rfl v _
  refine ⟨hs.trans (symRun_sound nextBranch codeAt_sign_block_1c90 v hv
    (by simp [Result.obligs, nextBranch.res, Oblig.all])),
    ?_, hg.trans ht (fun _ hm => hm) (fun _ hm => hm), fun _ => rfl⟩
  have h26 : v.getReg .x26 = BitVec.ofNat 64 d := h.ctx.level
  change (if v.getReg .x26 == 0#64 then 0x1d80#64 else 0x1c94#64) = _
  rw [h26]
  interval_cases d <;> decide

abbrev levelFrame (d : Nat) : List (Nat × Nat) :=
  [((siblingSlot d).toNat, (siblingSlot d).toNat + 16)] ++ SignBgsRunTopM.rowFrame

theorem run_level (s : MachineState) (d index : Nat) (ta : Word)
    (xs : Fin (2 ^ (d + 1)) → NodeM) (hd : d < 4) (hpos : 0 < d) (hi : index < 2 ^ (d + 2))
    (hs : Ready s (d + 1) index ta)
    (hx : ∀ j : Fin (2 ^ (d + 1)), At s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (mergeM ta d xs) (18 + 2 ^ d * 56 + 3)
      (fun t ys c => Ready t d (index / 2) ta ∧
        (∀ j : Fin (2 ^ d), At t (nodeSlot j.val) (ys j)) ∧
        At t (siblingSlot d) (cell xs (siblingIndex index)) ∧
        MemEqOutside (levelFrame d) s t ∧ c.cycles ≤ 21 + 2 ^ d * 194 ∧
        c.blocks = 2 ^ d ∧ c.calls = 2 ^ d) := by
  have hl := sibling_lt (d := d) hi
  obtain ⟨hstart, hcur, hsib, hmem⟩ := save_sibling s d index ta (cell xs (siblingIndex index)) hd hi hs
    (by simpa only [cell, Nat.mod_eq_of_lt hl] using hx ⟨_, hl⟩)
  let u := save.res.toState s
  have hwidth : 2 ^ (d + 1) ≤ 16 := pow_le_pow_right₀ (by decide) (by omega : d + 1 ≤ 4)
  have hu (j : Fin (2 ^ (d + 1))) : At u (nodeSlot j.val) (xs j) := by
    have hj := j.isLt
    apply at_frame (hx j) hmem (by rw [node_nat j.val (by omega)]; omega)
    simp only [List.mem_singleton, forall_eq, node_nat j.val (by omega), Prod.fst, Prod.snd]
    apply Or.inr
    have hb : (siblingSlot d).toNat + 16 < 0xfff478 := by interval_cases d <;> decide
    omega
  refine (SimRun.steps_then hstart (SignBgsRunTopM.run_row u d (index / 2) ta xs hd hcur hu)).then_steps_var
    (M := 3) ?_
  rintro v ys c ⟨c', ⟨hv, hvNodes, hm, hcy, hb, ha⟩, _, rfl⟩ _
  obtain ⟨hf, hp, hr, hmf⟩ := exit_row v d (index / 2) ta hd hv
  let t := nextBranch.res.toState (SignBgsRunTopM.test.res.toState v)
  have hready : Ready t d (index / 2) ta :=
    ⟨hp.trans (if_neg (by omega)), (hr .x2 (by decide)).trans hv.ctx.stack,
      (hr .x8 (by decide)).trans hv.ctx.digestReg, (hr .x18 (by decide)).trans hv.ctx.selected,
      (hr .x19 (by decide)).trans hv.ctx.mask, (hr .x20 (by decide)).trans hv.ctx.base,
      (hr .x21 (by decide)).trans hv.ctx.answer, (hr .x22 (by decide)).trans hv.ctx.wire,
      (hr .x23 (by decide)).trans hv.ctx.radix, (hr .x26 (by decide)).trans hv.ctx.level,
      (hmf _).trans hv.ctx.pos⟩
  have hkeep := at_frame hsib hm (by interval_cases d <;> decide) (by
    interval_cases d <;> decide)
  exact ⟨3, 3, t, le_rfl, hf, hready,
    (fun j => ⟨(hmf _).trans (hvNodes j).1, (hmf _).trans (hvNodes j).2⟩),
    ⟨(hmf _).trans hkeep.1, (hmf _).trans hkeep.2⟩,
    (hmem.append hm).trans (no_stores hmf _), by simp [ExecCost.add]; omega,
    by simpa [ExecCost.add] using hb, by simpa [ExecCost.add] using ha⟩

theorem finish_top (s : MachineState) (index : Nat) (ta : Word)
    (xs : Fin 2 → NodeM) (hi : index < 4)
    (hs : Ready s 1 index ta) (hx : ∀ j, At s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (qQuery (reqBgsTopMerge 0 0 ta (xs 0) (xs 1))) 77
      (fun t ans c => t.pc = 0x1d80#64 ∧ t.getReg .x2 = signStack ∧
        At t (siblingSlot 0) (cell (n := 1) xs (siblingIndex index)) ∧
        AnswerAt t ans ∧ MemEqOutside (levelFrame 0) s t ∧ c = ⟨77, 215, 1, 1⟩) := by
  have hl := sibling_lt (d := 0) hi
  obtain ⟨hstart, hcur, hsib, hmem⟩ := save_sibling s 0 index ta (cell (n := 1) xs (siblingIndex index))
    (by decide) hi hs (by simpa only [cell, Nat.mod_eq_of_lt hl] using hx ⟨_, hl⟩)
  let u := save.res.toState s
  have hu (j : Fin 2) : At u (nodeSlot j.val) (xs j) := by
    apply at_frame (hx j) hmem <;> fin_cases j <;> decide
  refine (SimRun.steps_then hstart (SignBgsRunTopM.merge_pair u 0 0 (index / 2) ta _ _
    (by decide) (by decide) hcur (hu 0) (hu 1))).then_steps_var (M := 3) ?_
  rintro v a c ⟨c', ⟨hv, _, hm, hAns, rfl⟩, _, rfl⟩ _
  obtain ⟨hf, hp, hr, hmf⟩ := exit_row v 0 (index / 2) ta (by decide) hv
  let w := nextBranch.res.toState (SignBgsRunTopM.test.res.toState v)
  have hsp : w.getReg .x2 = signStack := (hr .x2 (by decide)).trans hv.ctx.stack
  have hwPc : w.pc = 0x1d80#64 := hp
  have hkeep := at_frame hsib hm (by decide) (by decide)
  have hwide : MemEqOutside SignBgsRunTopM.rowFrame u v := by
    apply widen_frame hm
    simp only [SignBgsRunTopM.rowFrame, SignBgsRunTopM.pairFrame, hashFrame, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro rg (rfl | rfl | rfl)
    · exact ⟨_, .inl rfl, le_rfl, le_rfl⟩
    · exact ⟨_, .inr (.inl rfl), le_rfl, le_rfl⟩
    · exact ⟨_, .inr (.inr rfl), by decide, by decide⟩
  exact ⟨3, 3, w, le_rfl, hf, hwPc, hsp, hkeep, hAns,
    (hmem.append hwide).trans (no_stores hmf _), rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopLevels
