import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.MsSpecC
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

/-! # Tree search: the frame of `ms_search` in the keygen image (`SrFrameKG.lean`)

Only the tree routine calls the search in keygen, and it reloads `s0 … s9` from its own frame right after the call: nothing
reads the `s3 … s9` that the search leaves. So the `ms_search` of keygen saves `ra, s0, s1, s2, s10, s11` and no more: 7 words
at the entry instead of 14, 8 at the exit instead of 15.
Words 14 to 345 are those of sign and stay where they were between `ms_go` and `ms_base` (`leaf_pos` and `fold_buf` fill the
room of the stores and loads that went), so the proofs of the body hold on the base `KG_B_ms_search`, 7 words before the
entry `KG_PC_ms_search`.

The body is proved against a frame that holds every register of the caller (`Sav`). Here it holds those of `fkK s`: the
caller `s` with `s3 … s9` read from their slots, which nobody wrote. The exit gives back what it reloads, and the routine
meets `MsSpecC msKG` (`SrTopEnd`). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the keygen image: the base of the proofs of its body, 7 words before its entry. -/
abbrev KG_B_ms_search : BitVec 64 := KG_PC_ms_search - 28#64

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

shrincs_block kEk := symRun {} ((CODE_KG_ms_search.drop 0).take 7) 0x1000#64 7
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 339).take 7) 0x1000#64 7

/-- The caller as the frame of keygen holds it: `s3 … s9` are not saved, so they read as what their slots held. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x19 => s.getMem (s.getReg .x2 + 18446744073709551504#64)
    | .x20 => s.getMem (s.getReg .x2 + 18446744073709551512#64)
    | .x21 => s.getMem (s.getReg .x2 + 18446744073709551520#64)
    | .x22 => s.getMem (s.getReg .x2 + 18446744073709551528#64)
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x24 => s.getMem (s.getReg .x2 + 18446744073709551544#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | r => s.regs r }

theorem tEk (s : MachineState) (hpc : s.pc = KG_PC_ms_search) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) :
    ∃ t, Stp keygenImage KG_B_ms_search 7 14 [.x2] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kEk rfl (CodeAt.sub codeAt_KG_ms_search 0 7 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligs, kEk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kEk.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEk.res, E.eval]; first | rfl | decide

theorem tXk (s : MachineState) (hpc : s.pc = ad KG_B_ms_search 346) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp keygenImage KG_B_ms_search 7 353 [.x2, .x1, .x8, .x9, .x18, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧ t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧ t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧ t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧ t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧ t.getReg .x2 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 339 7 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligs, kXk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kXk.res, E.eval]; first | rfl | decide

variable {T : Tab}

/-- **The entry in keygen**: 11 steps to word 18, then `entryR`. The frame holds `fkK s`. -/
theorem frameIn_kg : FrameIn fkK keygenImage KG_B_ms_search KG_PC_ms_search 11 := fun T s hT hpc P => by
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
  obtain ⟨t1, h1, p2, m1⟩ := tEk s hpc (by rw [k0]; exact ok (by omega) (by omega)) (by rw [k8]; exact ok (by omega) (by omega)) (by rw [k16]; exact ok (by omega) (by omega)) (by rw [k24]; exact ok (by omega) (by omega)) (by rw [k88]; exact ok (by omega) (by omega)) (by rw [k96]; exact ok (by omega) (by omega))
  have q104 : t1.getReg .x2 + 104#64 = BitVec.ofNat 64 (T.F + 104) := by
    rw [p2, BitVec.add_assoc, show (18446744073709551472#64 + 104#64 : Word) = 18446744073709551576#64 from by decide, k104]
  obtain ⟨t, h2, g9, g18, g19, m2⟩ := tEs searchAt_kg t1 h1.pc (by rw [q104]; exact ok (by omega) (by omega))
  have m : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then s.getReg .x10 else if a = BitVec.ofNat 64 (T.F + 96) then s.getReg .x27 else if a = BitVec.ofNat 64 (T.F + 88) then s.getReg .x26 else if a = BitVec.ofNat 64 (T.F + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (T.F + 16) then s.getReg .x9 else if a = BitVec.ofNat 64 (T.F + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 (T.F + 0) then s.getReg .x1 else s.getMem a := fun a => by
    rw [m2 a, q104, h1.keep .x10, m1 a, k96, k88, k24, k16, k8, k0]
  have o1 : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := out_of (ws := [T.F + 0, T.F + 8, T.F + 16, T.F + 24, T.F + 88, T.F + 96, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := hx
      rw [m, if_neg x6, if_neg x5, if_neg x4, if_neg x3, if_neg x2, if_neg x1, if_neg x0]) (by simp; omega)
  have g : ∀ x y, x ≤ 104 → y ≤ 104 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) := fun x y _ _ h => ne' (by omega) (by omega) (by omega)
  have sv : Sav T (fkK s) t := by
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m, if_pos rfl, P.a0]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show t.getMem _ = s.getReg .x1; rw [m, if_neg (g 0 104 (by decide) (by decide) (by decide)), if_neg (g 0 96 (by decide) (by decide) (by decide)), if_neg (g 0 88 (by decide) (by decide) (by decide)), if_neg (g 0 24 (by decide) (by decide) (by decide)), if_neg (g 0 16 (by decide) (by decide) (by decide)), if_neg (g 0 8 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getReg .x8; rw [m, if_neg (g 8 104 (by decide) (by decide) (by decide)), if_neg (g 8 96 (by decide) (by decide) (by decide)), if_neg (g 8 88 (by decide) (by decide) (by decide)), if_neg (g 8 24 (by decide) (by decide) (by decide)), if_neg (g 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getReg .x9; rw [m, if_neg (g 16 104 (by decide) (by decide) (by decide)), if_neg (g 16 96 (by decide) (by decide) (by decide)), if_neg (g 16 88 (by decide) (by decide) (by decide)), if_neg (g 16 24 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getReg .x18; rw [m, if_neg (g 24 104 (by decide) (by decide) (by decide)), if_neg (g 24 96 (by decide) (by decide) (by decide)), if_neg (g 24 88 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551504#64); rw [m, if_neg (g 32 104 (by decide) (by decide) (by decide)), if_neg (g 32 96 (by decide) (by decide) (by decide)), if_neg (g 32 88 (by decide) (by decide) (by decide)), if_neg (g 32 24 (by decide) (by decide) (by decide)), if_neg (g 32 16 (by decide) (by decide) (by decide)), if_neg (g 32 8 (by decide) (by decide) (by decide)), if_neg (g 32 0 (by decide) (by decide) (by decide)), k32]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551512#64); rw [m, if_neg (g 40 104 (by decide) (by decide) (by decide)), if_neg (g 40 96 (by decide) (by decide) (by decide)), if_neg (g 40 88 (by decide) (by decide) (by decide)), if_neg (g 40 24 (by decide) (by decide) (by decide)), if_neg (g 40 16 (by decide) (by decide) (by decide)), if_neg (g 40 8 (by decide) (by decide) (by decide)), if_neg (g 40 0 (by decide) (by decide) (by decide)), k40]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551520#64); rw [m, if_neg (g 48 104 (by decide) (by decide) (by decide)), if_neg (g 48 96 (by decide) (by decide) (by decide)), if_neg (g 48 88 (by decide) (by decide) (by decide)), if_neg (g 48 24 (by decide) (by decide) (by decide)), if_neg (g 48 16 (by decide) (by decide) (by decide)), if_neg (g 48 8 (by decide) (by decide) (by decide)), if_neg (g 48 0 (by decide) (by decide) (by decide)), k48]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551528#64); rw [m, if_neg (g 56 104 (by decide) (by decide) (by decide)), if_neg (g 56 96 (by decide) (by decide) (by decide)), if_neg (g 56 88 (by decide) (by decide) (by decide)), if_neg (g 56 24 (by decide) (by decide) (by decide)), if_neg (g 56 16 (by decide) (by decide) (by decide)), if_neg (g 56 8 (by decide) (by decide) (by decide)), if_neg (g 56 0 (by decide) (by decide) (by decide)), k56]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64); rw [m, if_neg (g 64 104 (by decide) (by decide) (by decide)), if_neg (g 64 96 (by decide) (by decide) (by decide)), if_neg (g 64 88 (by decide) (by decide) (by decide)), if_neg (g 64 24 (by decide) (by decide) (by decide)), if_neg (g 64 16 (by decide) (by decide) (by decide)), if_neg (g 64 8 (by decide) (by decide) (by decide)), if_neg (g 64 0 (by decide) (by decide) (by decide)), k64]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551544#64); rw [m, if_neg (g 72 104 (by decide) (by decide) (by decide)), if_neg (g 72 96 (by decide) (by decide) (by decide)), if_neg (g 72 88 (by decide) (by decide) (by decide)), if_neg (g 72 24 (by decide) (by decide) (by decide)), if_neg (g 72 16 (by decide) (by decide) (by decide)), if_neg (g 72 8 (by decide) (by decide) (by decide)), if_neg (g 72 0 (by decide) (by decide) (by decide)), k72]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64); rw [m, if_neg (g 80 104 (by decide) (by decide) (by decide)), if_neg (g 80 96 (by decide) (by decide) (by decide)), if_neg (g 80 88 (by decide) (by decide) (by decide)), if_neg (g 80 24 (by decide) (by decide) (by decide)), if_neg (g 80 16 (by decide) (by decide) (by decide)), if_neg (g 80 8 (by decide) (by decide) (by decide)), if_neg (g 80 0 (by decide) (by decide) (by decide)), k80]
      · show t.getMem _ = s.getReg .x26; rw [m, if_neg (g 88 104 (by decide) (by decide) (by decide)), if_neg (g 88 96 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getReg .x27; rw [m, if_neg (g 96 104 (by decide) (by decide) (by decide)), if_pos rfl]
  exact entryR searchAt_kg hT P (h1.trans h2 ([.x2, .x9, .x18, .x19] ++ [.x29])) ((h2.keep .x2).trans (p2.trans k0)) (g9.trans (h1.keep .x10)) (g18.trans (h1.keep .x12)) (g19.trans (h1.keep .x11)) o1 sv

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x26, .x27] := by decide

/-- **The exit in keygen**: 8 steps. The caller gets back `sp, ra, s0, s1, s2, s10, s11`, not `s3 … s9`. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 8 := fun T s u hT hs S hu g hpc => by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have o : ∀ d, d % 8 = 0 → d ≤ 96 → Ok (u.getReg .x2 + BitVec.ofNat 64 d) := fun d h1 h2 => by rw [hu, ad8]; exact ok (by omega) (by omega)
  have sv : ∀ d r, (d, r) ∈ [(0, Reg.x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25), (88, .x26), (96, .x27)] →
      u.getMem (u.getReg .x2 + BitVec.ofNat 64 d) = (fkK s).getReg r := fun d r h => by rw [hu, ad8]; exact S.2 (d, r) h
  obtain ⟨v, st, e1, e8, e9, e18, e26, e27, e2, m⟩ := tXk u hpc (by rw [hu]; exact ok (by omega) (by omega)) (o 8 rfl (by decide)) (o 16 rfl (by decide)) (o 24 rfl (by decide)) (o 88 rfl (by decide)) (o 96 rfl (by decide))
  have s0 := sv 0 .x1 (by simp)
  rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero] at s0
  refine ⟨_, st.run.trans (Steps.of_ret codeAt_KG_ms_search 346 rfl v (st.pc.trans (by decide))), ?_, fun r hr => ?_, ?_, fun a => ?_⟩
  · exact congrArg (· &&& ~~~1#64) (e1.trans s0)
  · rw [MachineState.getReg_setPC]
    by_cases hk : r ∈ [Reg.x2, .x1, .x8, .x9, .x18, .x26, .x27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e2, hu, hs]; exact ad8 _ _
      · exact absurd (by decide) hr
      · exact e8.trans (sv 8 .x8 (by simp))
      · exact e9.trans (sv 16 .x9 (by simp))
      · exact e18.trans (sv 24 .x18 (by simp))
      · exact e26.trans (sv 88 .x26 (by simp))
      · exact e27.trans (sv 96 .x27 (by simp))
    · rw [st.regs r hk]
      exact g r fun h => (clob_splitK r h).elim hr hk
  · rw [MachineState.getReg_setPC]; exact st.regs .x10 (by decide)
  · rw [MachineState.getMem_setPC]; exact m a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
