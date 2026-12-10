import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.CodeWDigB

/-!
# The generator of the rank table of the middle rounds

`CODE_mt_gen` writes the 255 bytes of the rank table (`CodeW.Dig.M.tabWord`, 32 words at `RO_MT`) from 47 run lengths that follow the
parameters of the search tables in the data of the image: rank `r` holds the word `w` for the run of `w`. The last byte of the table is
`0` and is not written: the memory there is zero at start.

Everything the routine reads is in the image or is zero, so its run is one checked symbolic path (`pathRun`) with constant registers and
memory: `mtRun`, as for the search tables (`SgGen`). Its result lists the words written; `mt_tab` reads them against the table.
-/

namespace ShrincsGolfCandidate.S2769.Machine.MtGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SgGen (pDw lookC memEval_agree pathRun_reloc_from)

set_option maxRecDepth 100000

/-- The run lengths (data dwords 16 to 22) and the zero table, as symbolic memory. -/
def cMem : SymMem := (List.range 7).map (fun k => (⟨none, BitVec.ofNat 64 (SG_DB + 8 * (16 + k))⟩, E.c (pDw (16 + k)))) ++
  (List.range 32).map fun i => (⟨none, BitVec.ofNat 64 (RO_MT + 8 * i)⟩, E.c 0#64)

/-- The state at the entry of the generator: `sp` 28 bytes after the start of the data, `t1` at the table. -/
def σ0 : SymState := ⟨(RegFile.init.set .x2 (.c (BitVec.ofNat 64 (SG_DB + 28)))).set .x6 (.c (BitVec.ofNat 64 RO_MT)), cMem, []⟩

-- The generator, from its first instruction to the instruction after its last one.
shrincs_block mtRun := pathRun {} ⟨CODE_mt_gen, []⟩ (0x1000#64 + BitVec.ofNat 64 (4 * 12)) 2000 0x1000#64 σ0

/-- An entry of the result: a constant word in the table, or one of the data dwords. -/
def entryOK : Addr × E → Bool
  | (⟨none, off⟩, .c v) => (decide (RO_MT ≤ off.toNat) && decide (off.toNat < RODATA_LO)) ||
      (List.range 7).any fun k => decide (off = BitVec.ofNat 64 (SG_DB + 8 * (16 + k))) && decide (v = pDw (16 + k))
  | _ => false

theorem memEval_lookC (s : MachineState) :
    ∀ ws : SymMem, ws.all entryOK = true → ∀ a, memEval s ws a = (lookC ws a).getD (s.getMem a)
  | [], _, _ => rfl
  | (k, v) :: ws, h, a => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with ⟨_ | b, off⟩
    · cases v with
      | c v =>
        by_cases he : a = off
        · rw [memEval_cons, if_pos (show a = Addr.eval s ⟨none, off⟩ from he)]
          show v = (if a = off then some v else lookC ws a).getD (s.getMem a)
          rw [if_pos he]; rfl
        · rw [memEval_cons, if_neg (show ¬ a = Addr.eval s ⟨none, off⟩ from he)]
          show _ = (if a = off then some v else lookC ws a).getD (s.getMem a)
          rw [if_neg he]; exact memEval_lookC s ws h2 a
      | _ => simp [entryOK] at h1
    · simp [entryOK] at h1

theorem memEval_out (s : MachineState) (hc : ∀ k < 7, s.getMem (BitVec.ofNat 64 (SG_DB + 8 * (16 + k))) = pDw (16 + k)) :
    ∀ ws : SymMem, ws.all entryOK = true → ∀ a : Word, a.toNat < RO_MT ∨ RODATA_LO ≤ a.toNat → memEval s ws a = s.getMem a
  | [], _, _, _ => rfl
  | (k, v) :: ws, h, a, ha => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with ⟨_ | b, off⟩
    · cases v with
      | c v =>
        by_cases he : a = off
        · rw [memEval_cons, if_pos (show a = Addr.eval s ⟨none, off⟩ from he)]
          show v = _
          subst he
          simp only [entryOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h1
          rcases h1 with h1 | ⟨k, hk, hoff, hv⟩
          · omega
          · rw [hv, hoff, hc k hk]
        · rw [memEval_cons, if_neg (show ¬ a = Addr.eval s ⟨none, off⟩ from he)]; exact memEval_out s hc ws h2 a ha
      | _ => simp [entryOK] at h1
    · simp [entryOK] at h1

theorem mt_ok : mtRun.res.st.mem.all entryOK = true := by decide +kernel

theorem mt_tab : ∀ i < 32, (lookC mtRun.res.st.mem (BitVec.ofNat 64 (RO_MT + 8 * i))).getD 0 = BitVec.ofNat 64 (CodeW.Dig.M.tabWord i) := by
  decide +kernel

theorem mt_indep : allPcIndep CODE_mt_gen = true := by decide +kernel

/-! ### The run -/

shrincs_block hopSym := symRun {} CODE_sg_hop SG_PC_sg_hop 4

/-- The jump from the end of the generator of the search tables to this generator. -/
theorem hop_run (s : MachineState) (hpc : s.pc = SG_PC_sg_hop) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = SG_PC_mt_gen ∧ (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_sound hopSym codeAt_SG_sg_hop s hpc trivial
  exact ⟨_, Steps.of_eq h (by simp [hopSym.res]) (by simp [hopSym.res]), rfl, fun r => by cases r <;> rfl, fun _ => rfl⟩

/-- The generator from its entry to the decoder: the rank table is at `RO_MT`, `t1` at `RODATA_LO`, the rest of memory is as it was. -/
theorem mt_run (s : MachineState) (hpc : s.pc = SG_PC_mt_gen) (hsp : s.getReg .x2 = BitVec.ofNat 64 (SG_DB + 28))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 RO_MT)
    (hc : ∀ k < 7, s.getMem (BitVec.ofNat 64 (SG_DB + 8 * (16 + k))) = pDw (16 + k))
    (hz : ∀ i < 32, s.getMem (BitVec.ofNat 64 (RO_MT + 8 * i)) = 0) :
    ∃ t, Steps signImage s 1212 1212 t ∧ t.pc = SG_PC_rodec ∧ t.getReg .x2 = BitVec.ofNat 64 (SG_DB + 28) ∧
      t.getReg .x6 = BitVec.ofNat 64 RODATA_LO ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < RO_MT ∨ RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) := by
  have hσ : σ0.toState s SG_PC_mt_gen = s := by
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact hsp.symm | exact ht1.symm
    · funext a
      refine memEval_agree s cMem (fun p hp => ?_) a
      simp only [cMem, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
      · exact (hc k hk).symm
      · exact (hz i hi).symm
    · exact hpc.symm
  have h := pathRun_reloc_from mtRun mt_indep codeAt_SG_mt_gen s hpc hσ (by simp [Result.obligs, mtRun.res, Oblig.all])
  refine ⟨_, h, ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [SymState.toState_pc]; rfl
  · rw [SymState.toState_getReg]; rfl
  · rw [SymState.toState_getReg]; rfl
  · rw [SymState.toState_getMem, memEval_lookC s _ mt_ok, hz i hi]
    exact mt_tab i hi
  · rw [SymState.toState_getMem]
    exact memEval_out s hc _ mt_ok a ha

end ShrincsGolfCandidate.S2769.Machine.MtGen
