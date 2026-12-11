import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SgSave

/-! # Tree search: the frame of `ms_search` in the sign image (`SrFrameSG.lean`)

Sign enters `ms_search` with `addi sp, sp, -144 ; jal t4, save` (the thirteen slots of the shared save block) and leaves it with
`addi t0, sp, 144 ; j restore`. Words 14 to 345 are those of keygen and stay where they were between `ms_go` and `ms_base`
(`fold_buf`, `hs_coefs` and `fold_ok` fill the room of the stores and loads that went), so the proofs of the body hold on the base
`SG_B_ms_search`, 12 words before the entry `SG_PC_ms_search`. This file proves the two ends: `enter_sg` (20 steps instead
of 18) and `leave_sg` (17 instead of 15). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the sign image: the base of the proofs of its body, 12 words before its entry. -/
abbrev SG_B_ms_search : BitVec 64 := SG_PC_ms_search - 48#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem goAt_sg : GoAt signImage SG_B_ms_search := by
  have h := CodeAt.sub codeAt_SG_ms_search 2 315 (by decide +kernel)
  rw [show (CODE_SG_ms_search.drop 2).take 315 = (CODE_ms_search.drop 14).take 315 from by decide +kernel] at h
  refine ⟨?_, by rw [show SG_B_ms_search - 64#64 = SG_PC_ms_go from by decide, show CODE_ms_go = CODE_SG_ms_go from rfl]; exact codeAt_SG_ms_go⟩
  rw [show ad SG_B_ms_search 14 = SG_PC_ms_search + BitVec.ofNat 64 (4 * 2) from by decide]
  exact h

theorem searchAt_sg : SearchAt signImage SG_B_ms_search := ⟨Or.inl goAt_sg⟩

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEs := symRun {} (bS 14 4) 0x1000#64 4
shrincs_block kXs := symRun {} ((CODE_SG_ms_search.drop 317).take 2) 0x1000#64 2
shrincs_block kXr := symRun {} ((CODE_restore.drop 0).take 14) 0x1000#64 14

/-- Words 14 to 17 of `ms_search`: the store of `a0` at `104(sp)` and the three copies, in both images. -/
theorem tEs {image : Image} {b : Word} (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 14) (h0 : Ok (s.getReg .x2 + 104#64)) :
    ∃ t, Stp image b 4 18 [.x9, .x18, .x19] s t ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 104#64 then s.getReg .x10 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kEs rfl (hc.sub 14 4 (by decide)) s hpc (by simp only [Result.obligs, kEs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kEs.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEs.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem ok_nat {a : Word} (h : Ok a) : a.toNat % 8 = 0 ∧ a.toNat + 8 ≤ MEMORY_BYTES := by
  have h' : (decide (a.toNat + 8 ≤ MEMORY_BYTES) && decide (a.toNat % 8 = 0)) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.2, h'.1⟩

theorem frk {v : Word} {F : Nat} (h : v + 18446744073709551472#64 = BitVec.ofNat 64 F) (k : Nat) (c : Word) (hc : c = 18446744073709551472#64 + BitVec.ofNat 64 k) :
    v + c = BitVec.ofNat 64 (F + k) := by
  rw [hc, ← BitVec.add_assoc, h, bv_ofNat_add]

/-- The memory after the entry: the slot of `a0`, the thirteen slots of the save block, and the rest unchanged. -/
theorem enter_mem {s t1 : MachineState} {F : Nat} (a : Word) (r10 : t1.getReg .x10 = s.getReg .x10)
    (sl : ∀ i, 0 ≤ i → i < 13 → t1.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i))
    (ou : ∀ a, (∀ i, 0 ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t1.getMem a = s.getMem a) :
    (if a = BitVec.ofNat 64 (F + 104) then t1.getReg .x10 else t1.getMem a) = if a = BitVec.ofNat 64 (F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (F + 96) then s.getReg .x27 else if a = BitVec.ofNat 64 (F + 88) then s.getReg .x26 else if a = BitVec.ofNat 64 (F + 80) then s.getReg .x25 else if a = BitVec.ofNat 64 (F + 72) then s.getReg .x24 else if a = BitVec.ofNat 64 (F + 64) then s.getReg .x23 else if a = BitVec.ofNat 64 (F + 56) then s.getReg .x22 else if a = BitVec.ofNat 64 (F + 48) then s.getReg .x21 else if a = BitVec.ofNat 64 (F + 40) then s.getReg .x20 else if a = BitVec.ofNat 64 (F + 32) then s.getReg .x19 else if a = BitVec.ofNat 64 (F + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (F + 16) then s.getReg .x9 else if a = BitVec.ofNat 64 (F + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 F then s.getReg .x1 else s.getMem a := by
  by_cases c104 : a = BitVec.ofNat 64 (F + 104)
  · rw [if_pos c104, if_pos c104]; exact r10
  rw [if_neg c104, if_neg c104]
  by_cases c96 : a = BitVec.ofNat 64 (F + 96)
  · rw [if_pos c96, c96]; exact SgSave.slot_at sl 0 96 (by decide) (by decide) rfl
  rw [if_neg c96]
  by_cases c88 : a = BitVec.ofNat 64 (F + 88)
  · rw [if_pos c88, c88]; exact SgSave.slot_at sl 1 88 (by decide) (by decide) rfl
  rw [if_neg c88]
  by_cases c80 : a = BitVec.ofNat 64 (F + 80)
  · rw [if_pos c80, c80]; exact SgSave.slot_at sl 2 80 (by decide) (by decide) rfl
  rw [if_neg c80]
  by_cases c72 : a = BitVec.ofNat 64 (F + 72)
  · rw [if_pos c72, c72]; exact SgSave.slot_at sl 3 72 (by decide) (by decide) rfl
  rw [if_neg c72]
  by_cases c64 : a = BitVec.ofNat 64 (F + 64)
  · rw [if_pos c64, c64]; exact SgSave.slot_at sl 4 64 (by decide) (by decide) rfl
  rw [if_neg c64]
  by_cases c56 : a = BitVec.ofNat 64 (F + 56)
  · rw [if_pos c56, c56]; exact SgSave.slot_at sl 5 56 (by decide) (by decide) rfl
  rw [if_neg c56]
  by_cases c48 : a = BitVec.ofNat 64 (F + 48)
  · rw [if_pos c48, c48]; exact SgSave.slot_at sl 6 48 (by decide) (by decide) rfl
  rw [if_neg c48]
  by_cases c40 : a = BitVec.ofNat 64 (F + 40)
  · rw [if_pos c40, c40]; exact SgSave.slot_at sl 7 40 (by decide) (by decide) rfl
  rw [if_neg c40]
  by_cases c32 : a = BitVec.ofNat 64 (F + 32)
  · rw [if_pos c32, c32]; exact SgSave.slot_at sl 8 32 (by decide) (by decide) rfl
  rw [if_neg c32]
  by_cases c24 : a = BitVec.ofNat 64 (F + 24)
  · rw [if_pos c24, c24]; exact SgSave.slot_at sl 9 24 (by decide) (by decide) rfl
  rw [if_neg c24]
  by_cases c16 : a = BitVec.ofNat 64 (F + 16)
  · rw [if_pos c16, c16]; exact SgSave.slot_at sl 10 16 (by decide) (by decide) rfl
  rw [if_neg c16]
  by_cases c8 : a = BitVec.ofNat 64 (F + 8)
  · rw [if_pos c8, c8]; exact SgSave.slot_at sl 11 8 (by decide) (by decide) rfl
  rw [if_neg c8]
  by_cases c0 : a = BitVec.ofNat 64 F
  · rw [if_pos c0, c0]
    have h := SgSave.slot_at sl 12 0 (by decide) (by decide) rfl
    rw [Nat.add_zero] at h; exact h
  rw [if_neg c0]
  exact ou a fun i _ hi e => by
    interval_cases i <;> simp only [Nat.reduceMul, Nat.reduceSub, Nat.add_zero] at e
    · exact c96 e
    · exact c88 e
    · exact c80 e
    · exact c72 e
    · exact c64 e
    · exact c56 e
    · exact c48 e
    · exact c40 e
    · exact c32 e
    · exact c24 e
    · exact c16 e
    · exact c8 e
    · exact c0 e

/-- **Entry of `ms_search` in sign**: the prologue through the shared save block, then words 14 to 17. -/
theorem enter_sg : Enter signImage SG_B_ms_search SG_PC_ms_search 20 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨a8, aM⟩ := ok_nat h0
  generalize hF : (s.getReg .x2 + 18446744073709551472#64).toNat = F at a8 aM
  have e0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 F := by
    apply BitVec.eq_of_toNat_eq; rw [hF, bv_ofNat_toNat_of_lt (n := F) (by omega)]
  have e8 := frk e0 8 18446744073709551480#64 (by decide)
  have e16 := frk e0 16 18446744073709551488#64 (by decide)
  have e24 := frk e0 24 18446744073709551496#64 (by decide)
  have e32 := frk e0 32 18446744073709551504#64 (by decide)
  have e40 := frk e0 40 18446744073709551512#64 (by decide)
  have e48 := frk e0 48 18446744073709551520#64 (by decide)
  have e56 := frk e0 56 18446744073709551528#64 (by decide)
  have e64 := frk e0 64 18446744073709551536#64 (by decide)
  have e72 := frk e0 72 18446744073709551544#64 (by decide)
  have e80 := frk e0 80 18446744073709551552#64 (by decide)
  have e88 := frk e0 88 18446744073709551560#64 (by decide)
  have e96 := frk e0 96 18446744073709551568#64 (by decide)
  have e104 := frk e0 104 18446744073709551576#64 (by decide)
  obtain ⟨-, bM⟩ := ok_nat h13
  rw [e104, bv_ofNat_toNat_of_lt (n := F + 104) (by omega)] at bM
  obtain ⟨t1, st1, p1, x2, r1, sl, ou⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ms_search 0 2 (by decide +kernel)) 0 (by decide) 0xf70#12 0x1d58#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide)
    s (hpc.trans (by decide)) F (by rw [show signExtend12 0xf70#12 = 18446744073709551472#64 from by decide]; exact e0) a8 (by omega)
  have q104 : t1.getReg .x2 + 104#64 = s.getReg .x2 + 18446744073709551576#64 := by rw [x2, e104]; exact bv_ofNat_add F 104
  obtain ⟨t, ⟨st2, tp, tr⟩, g9, g18, g19, m2⟩ := tEs searchAt_sg t1 (p1.trans (by decide)) (by rw [q104]; exact h13)
  have s20 : Steps signImage s 20 20 t := st1.trans st2
  refine ⟨t, ⟨s20, tp, fun r hr => ?_⟩, ((tr .x2 (by decide)).trans x2).trans e0.symm, g9.trans (r1 _ (by decide) (by decide)),
    g18.trans (r1 _ (by decide) (by decide)), g19.trans (r1 _ (by decide) (by decide)), fun a => ?_⟩
  · rw [tr r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)]
  rw [e104, e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, e0, m2 a, x2, bv_ofNat_add]
  exact enter_mem a (r1 _ (by decide) (by decide)) sl ou

/-- **Exit of `ms_search` in sign**: `addi t0, sp, 144 ; j restore`, the thirteen loads, `addi sp, t0, 0 ; ret`. -/
theorem leave_sg : Leave signImage SG_B_ms_search 17 := fun s hpc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => by
  have r1 := symRun_reloc kXs rfl (CodeAt.sub codeAt_SG_ms_search 317 2 (by decide +kernel)) s (hpc.trans (by decide)) (by trivial)
  set u := kXs.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 : u.getReg .x2 = s.getReg .x2 := ur .x2 (by decide)
  have u5 : u.getReg .x5 = s.getReg .x2 + 144#64 := by
    rw [hu, SymState.toState_getReg]; simp [kXs.res, RegFile.get, E.eval, BinOp.eval]
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 0) := by rw [hu, SymState.toState_pc]; dsimp only [kXs.res, E.eval]; rfl
  have r2 := symRun_reloc kXr rfl (CodeAt.sub codeAt_SG_restore 0 14 (by decide)) u up (by
    simp only [Result.obligs, kXr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, u2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption)          -- reducible: a default-transparency mismatch between two slots sends the unifier into `toNat`
  set v := kXr.res.st.toState u _ with hv
  have vr : RegsPreserved [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u v := SymState.regsPreserved rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; exact bv_reloc_off _ _ _ _ (by simp [kXr.res, E.eval])
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  have ld : ∀ (r : Reg) (o : Nat), v.getReg r = u.getMem (u.getReg .x2 + BitVec.ofNat 64 o) → v.getReg r = s.getMem (s.getReg .x2 + BitVec.ofNat 64 o) := by
    intro r o h; rw [h, u2, um]
  have g1 : v.getReg .x1 = s.getMem (s.getReg .x2) := by
    have h := ld .x1 0 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
    rwa [BitVec.add_zero] at h
  have g8 : v.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) := ld _ 8 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g9 : v.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) := ld _ 16 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g18 : v.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) := ld _ 24 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g19 : v.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) := ld _ 32 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g20 : v.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) := ld _ 40 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g21 : v.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) := ld _ 48 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g22 : v.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) := ld _ 56 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g23 : v.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) := ld _ 64 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g24 : v.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) := ld _ 72 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g25 : v.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) := ld _ 80 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g26 : v.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) := ld _ 88 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g27 : v.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) := ld _ 96 (by rw [hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval])
  have g2 : v.getReg .x2 = s.getReg .x2 + 144#64 := by
    rw [← u5, hv, SymState.toState_getReg]; simp [kXr.res, RegFile.get, E.eval, BinOp.eval]
  clear_value v u
  have s17 : Steps signImage s 17 17 (v.setPC (v.getReg .x1 &&& ~~~1#64)) := (r1.trans r2).trans r3
  refine ⟨_, s17, ?_, fun r hr => ?_, ?_⟩
  · show v.getReg .x1 &&& ~~~1#64 = _
    rw [g1]
  · rw [MachineState.getReg_setPC, vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]
  · simp only [MachineState.getReg_setPC, MachineState.getMem_setPC]
    exact ⟨g8, g9, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g2, fun a => (vm a).trans (um a)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
