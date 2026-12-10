import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.MsSpecC
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Tree search: the frame of `ms_search` in the keygen image (`SrFrameKG.lean`)

Only the tree routine calls the search in keygen. That routine restores `ra` only, and the top level, to which it returns,
reads none of `s0 … s11`: nothing reads the saved registers that the search leaves. So the `ms_search` of keygen saves `ra`
and no more: 2 words at the entry instead of 14, 3 at the exit instead of 15.
Words 14 to 345 are those of sign and stay where they were between `ms_go` and `ms_base`: `leaf_pos`, `fold_buf` and two
pieces of the top-level program, the first five and the last five words of `CODE_KG_ms_search`, fill the room of the stores
and loads that went. So the proofs of the body hold on the base `KG_B_ms_search`, 7 words before `KG_PC_ms_search`, and the
search is entered at word 5 of its list, `KG_EN_ms_search`.

The body is proved against a frame that holds every register of the caller (`Sav`). Here it holds those of `fkK s`: the
caller `s` with `s0 … s11` read from their slots, which nobody wrote. The exit gives back `ra` and `sp`, and the routine
meets `MsSpecC msKG` (`SrTopEnd`). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the keygen image: the base of the proofs of its body, 7 words before `KG_PC_ms_search`. -/
abbrev KG_B_ms_search : BitVec 64 := KG_PC_ms_search - 28#64
/-- The entry of the search of keygen: word 5 of `CODE_KG_ms_search`, after a piece of the top-level program. -/
abbrev KG_EN_ms_search : BitVec 64 := KG_PC_ms_search + 20#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

theorem searchAt_kg : SearchAt keygenImage KG_B_ms_search := by
  have h := CodeAt.sub codeAt_KG_ms_search 7 332 (by decide +kernel)
  rw [show (CODE_KG_ms_search.drop 7).take 332 = (CODE_ms_search.drop 14).take 332 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad KG_B_ms_search 14 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 7) from by decide]
  exact h

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEk := symRun {} ((CODE_KG_ms_search.drop 5).take 2) 0x1000#64 7
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 339).take 2) 0x1000#64 7

/-- The caller as the frame of keygen holds it: `s0 … s11` are not saved, so they read as what their slots held. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x8 => s.getMem (s.getReg .x2 + 18446744073709551480#64)
    | .x9 => s.getMem (s.getReg .x2 + 18446744073709551488#64)
    | .x18 => s.getMem (s.getReg .x2 + 18446744073709551496#64)
    | .x19 => s.getMem (s.getReg .x2 + 18446744073709551504#64)
    | .x20 => s.getMem (s.getReg .x2 + 18446744073709551512#64)
    | .x21 => s.getMem (s.getReg .x2 + 18446744073709551520#64)
    | .x22 => s.getMem (s.getReg .x2 + 18446744073709551528#64)
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x24 => s.getMem (s.getReg .x2 + 18446744073709551544#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | .x26 => s.getMem (s.getReg .x2 + 18446744073709551560#64)
    | .x27 => s.getMem (s.getReg .x2 + 18446744073709551568#64)
    | r => s.regs r }

theorem tEk (s : MachineState) (hpc : s.pc = KG_EN_ms_search) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) :
    ∃ t, Stp keygenImage KG_B_ms_search 2 14 [.x2] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kEk rfl (CodeAt.sub codeAt_KG_ms_search 5 2 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligs, kEk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kEk.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEk.res, E.eval]; first | rfl | decide

theorem tXk (s : MachineState) (hpc : s.pc = ad KG_B_ms_search 346) (h0 : Ok (s.getReg .x2)) :
    ∃ t, Stp keygenImage KG_B_ms_search 2 348 [.x2, .x1] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧ t.getReg .x2 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 339 2 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligs, kXk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kXk.res, E.eval]; first | rfl | decide

variable {T : Tab}

/-- **The entry in keygen**: 6 steps to word 18, then `entryR`. The frame holds `fkK s`. -/
theorem frameIn_kg : FrameIn fkK keygenImage KG_B_ms_search KG_EN_ms_search 6 := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  have k8 : s.getReg .x2 + 18446744073709551480#64 = BitVec.ofNat 64 (T.F + 8) := spk P.sp (by omega) rfl (by decide)
  have k16 : s.getReg .x2 + 18446744073709551488#64 = BitVec.ofNat 64 (T.F + 16) := spk P.sp (by omega) rfl (by decide)
  have k24 : s.getReg .x2 + 18446744073709551496#64 = BitVec.ofNat 64 (T.F + 24) := spk P.sp (by omega) rfl (by decide)
  have k32 : s.getReg .x2 + 18446744073709551504#64 = BitVec.ofNat 64 (T.F + 32) := spk P.sp (by omega) rfl (by decide)
  have k40 : s.getReg .x2 + 18446744073709551512#64 = BitVec.ofNat 64 (T.F + 40) := spk P.sp (by omega) rfl (by decide)
  have k48 : s.getReg .x2 + 18446744073709551520#64 = BitVec.ofNat 64 (T.F + 48) := spk P.sp (by omega) rfl (by decide)
  have k56 : s.getReg .x2 + 18446744073709551528#64 = BitVec.ofNat 64 (T.F + 56) := spk P.sp (by omega) rfl (by decide)
  have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
  have k72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (T.F + 72) := spk P.sp (by omega) rfl (by decide)
  have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
  have k88 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (T.F + 88) := spk P.sp (by omega) rfl (by decide)
  have k96 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (T.F + 96) := spk P.sp (by omega) rfl (by decide)
  have k104 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (T.F + 104) := spk P.sp (by omega) rfl (by decide)
  obtain ⟨t1, h1, p2, m1⟩ := tEk s hpc (by rw [k0]; exact ok (by omega) (by omega))
  have q104 : t1.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by
    rw [p2, BitVec.add_assoc, show (18446744073709551472#64 + 104#64 : Word) = 18446744073709551576#64 from by decide, k104]
  obtain ⟨t, h2, g9, g18, g19, m2⟩ := tEs searchAt_kg t1 h1.pc (by rw [q104]; exact ok (by omega) (by omega))
  have m : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (T.F + 0) then s.getReg .x1 else s.getMem a := fun a => by
    rw [m2 a, q104, h1.keep .x10, m1 a, k0]
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := out_of (ws := [T.F + 0, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1⟩ := hx
      rw [m, if_neg x1, if_neg x0]) (by simp; omega)
  have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
  have sv : Sav T (fkK s) t := by
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show t.getMem _ = s.getReg .x1; rw [m, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551480#64); rw [m, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 0 (by decide) (by decide) (by decide)), k8]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551488#64); rw [m, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 0 (by decide) (by decide) (by decide)), k16]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551496#64); rw [m, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 0 (by decide) (by decide) (by decide)), k24]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551504#64); rw [m, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 0 (by decide) (by decide) (by decide)), k32]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551512#64); rw [m, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 0 (by decide) (by decide) (by decide)), k40]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551520#64); rw [m, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 0 (by decide) (by decide) (by decide)), k48]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551528#64); rw [m, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 0 (by decide) (by decide) (by decide)), k56]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64); rw [m, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 0 (by decide) (by decide) (by decide)), k64]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551544#64); rw [m, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 0 (by decide) (by decide) (by decide)), k72]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64); rw [m, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 0 (by decide) (by decide) (by decide)), k80]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551560#64); rw [m, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 0 (by decide) (by decide) (by decide)), k88]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551568#64); rw [m, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_neg (g 96 0 (by decide) (by decide) (by decide)), k96]
  exact entryR searchAt_kg hT P (h1.trans h2 ([.x2, .x9, .x18, .x19] ++ [.x29])) ((h2.keep .x2).trans (p2.trans k0)) (g9.trans (h1.keep .x10)) (g18.trans (h1.keep .x12)) (g19.trans (h1.keep .x11)) o1 sv

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1] := by decide

/-- **The exit in keygen**: 3 steps. The caller gets back `sp` and `ra`, and none of `s0 … s11`. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 3 := fun T s u hT hs S hu g hpc => by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v, st, e1, e2, m⟩ := tXk u hpc (by rw [hu]; exact ok (by omega) (by omega))
  have s0 : u.getMem (u.getReg .x2 + BitVec.ofNat 64 0) = (fkK s).getReg .x1 := by rw [hu, ad8]; exact S.2 (0, .x1) (by simp)
  rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at s0
  refine ⟨_, st.run.trans (Steps.of_ret codeAt_KG_ms_search 341 rfl v (st.pc.trans (by decide))), ?_, fun r hr => ?_, ?_, fun a => ?_⟩
  · exact congrArg (· &&& ~~~1#64) (e1.trans s0)
  · rw [MachineState.getReg_setPC]
    by_cases hk : r ∈ [Reg.x2, .x1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [e2, hu, hs]; exact ad8 _ _
      · exact absurd (by decide) hr
    · rw [st.regs r hk]
      exact g r fun h => (clob_splitK r h).elim hr hk
  · rw [MachineState.getReg_setPC]; exact st.regs .x10 (by decide)
  · rw [MachineState.getMem_setPC]; exact m a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
