import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# The generator of the seven search tables

`CODE_sg_gen` writes the 560 words of `msWords` at `RO_MS` from 130 parameter bytes at the start of the data of the image:
seven 4-byte table headers `tip0 | B <<< 8 | R <<< 16 | H <<< 28`, then 34 row records `[cap & 255, cap >>> 8, b]` (the rows of the
three few-time tops are one shared list). The generator and this proof are those of our entry 8154bf13 (on f5c4cf25), with the
constants of this image (the bucket base, the tip mask `0x1ff` for the 206 tips of the top tree, and its nonce range 15). Per table it writes the header (`tip0`, `R`, `few`, the joint-search flag) and one
row of eight words per depth `d`, from the entry base, the bucket base and the hash header of the row before. The zero words are not
written: the memory there is zero at start.

Everything the routine reads is in the image, so its run is one checked symbolic path (`pathRun`) with constant registers and
memory: `genRun`. Its result lists the words written; `gen_tab` reads them against `msWords`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 100000

/-- Dword `k` of the data of the image. -/
def pDw (k : Nat) : Word := bytesToWordLE ((sgData.drop (8 * k)).take 8)

/-- The parameters (and the first stream bytes after them) as symbolic memory. -/
def pMem : SymMem := (List.range 17).map fun k => (⟨none, BitVec.ofNat 64 (SG_DB + 8 * k)⟩, E.c (pDw k))

/-- The state at the entry of the generator: `sp` is the start of the data. -/
def σ0 : SymState := ⟨RegFile.init.set .x2 (.c (BitVec.ofNat 64 SG_DB)), pMem, []⟩

-- The generator, from its first instruction to the instruction after its last one.
shrincs_block genRun := pathRun {} ⟨CODE_sg_gen, []⟩ (0x1000#64 + BitVec.ofNat 64 (4 * 73)) 2200 0x1000#64 σ0

/-! ### A checked path from a given symbolic state -/

theorem pathRun_reloc_from {cfg : Config} {image : Image} {sub : List (BitVec 32)} {pc stop : Word}
    {fuel : Nat} {σ : SymState} {r : Result}
    (hrun : pathRun cfg ⟨sub, []⟩ stop fuel 0x1000#64 σ = some r)
    (hindep : allPcIndep sub = true) (hcode : CodeAt image pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hσ : σ.toState s pc = s) (hobl : r.obligs s) :
    Steps image s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) := by
  have hsteps := (pathRun_sound cfg ⟨sub, []⟩ stop (s.setPC 0x1000#64) fuel 0x1000#64
    σ r hrun ((Oblig.all_iff _ _).mp ((Oblig.all_setPC s 0x1000#64 r.st.obl).mpr hobl))).1
  have hinit : σ.toState (s.setPC 0x1000#64) 0x1000#64 = s.setPC 0x1000#64 := by
    rw [SymState.toState_setPC_base, ← SymState.toState_setPC σ s pc, hσ]
  rw [hinit] at hsteps
  have hrel := Steps.relocate hcode hindep hsteps
  have hstart : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (pc - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (pc - 0x1000#64)) = s
    rw [show (0x1000#64 + (pc - 0x1000#64)) = pc by rw [BitVec.add_comm, BitVec.sub_add_cancel], ← hpc]
    cases s; rfl
  have hend : (r.toState (s.setPC 0x1000#64)).setPC
      ((r.toState (s.setPC 0x1000#64)).pc + (pc - 0x1000#64)) =
      r.st.toState s (r.pc.eval s + (pc - 0x1000#64)) := by
    simp only [Result.toState, SymState.toState_setPC, SymState.toState_pc, E.eval_setPC,
      SymState.toState_setPC_base]
  rw [hstart, hend] at hrel
  exact hrel

theorem memEval_agree (s : MachineState) :
    ∀ (ws : SymMem), (∀ p ∈ ws, p.2.eval s = s.getMem (p.1.eval s)) → ∀ a, memEval s ws a = s.getMem a
  | [], _, _ => rfl
  | (k, v) :: ws, h, a => by
    rw [memEval_cons]
    split_ifs with he
    · rw [he]; exact h _ List.mem_cons_self
    · exact memEval_agree s ws (fun p hp => h p (List.mem_cons_of_mem _ hp)) a

/-! ### The words written -/

/-- An entry of the result: a constant word at a constant address, in the tables or one of the parameter dwords. -/
def entryOK : Addr × E → Bool
  | (⟨none, off⟩, .c v) => (decide (RO_MS ≤ off.toNat) && decide (off.toNat < RO_MT)) ||
      (List.range 17).any fun k => decide (off = BitVec.ofNat 64 (SG_DB + 8 * k)) && decide (v = pDw k)
  | _ => false

/-- The constant at a constant address, if the list has one. -/
def lookC : SymMem → Word → Option Word
  | [], _ => none
  | (⟨none, off⟩, .c v) :: ws, a => if a = off then some v else lookC ws a
  | _ :: ws, a => lookC ws a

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

theorem memEval_out (s : MachineState) (hpar : ∀ k < 17, s.getMem (BitVec.ofNat 64 (SG_DB + 8 * k)) = pDw k) :
    ∀ ws : SymMem, ws.all entryOK = true → ∀ a : Word, a.toNat < RO_MS ∨ RO_MT ≤ a.toNat → memEval s ws a = s.getMem a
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
          · rw [hv, hoff, hpar k hk]
        · rw [memEval_cons, if_neg (show ¬ a = Addr.eval s ⟨none, off⟩ from he)]; exact memEval_out s hpar ws h2 a ha
      | _ => simp [entryOK] at h1
    · simp [entryOK] at h1

theorem gen_ok : genRun.res.st.mem.all entryOK = true := by decide +kernel

theorem gen_tab : ∀ i < 560, (lookC genRun.res.st.mem (BitVec.ofNat 64 (RO_MS + 8 * i))).getD 0 = msWords.getD i 0 := by
  decide +kernel

theorem gen_indep : allPcIndep CODE_sg_gen = true := by decide +kernel

/-! ### The run -/

/-- The generator from its entry to the hop to the generator of the rank table (`2135` steps): the search tables are at `RO_MS`, the rest of memory is as it was. -/
theorem gen_run (s : MachineState) (hpc : s.pc = SG_PC_sg_gen) (hsp : s.getReg .x2 = BitVec.ofNat 64 SG_DB)
    (hpar : ∀ k < 17, s.getMem (BitVec.ofNat 64 (SG_DB + 8 * k)) = pDw k)
    (hz : ∀ i < 560, s.getMem (BitVec.ofNat 64 (RO_MS + 8 * i)) = 0) :
    ∃ t, Steps signImage s 2135 2135 t ∧ t.pc = SG_PC_sg_hop ∧ t.getReg .x2 = BitVec.ofNat 64 (SG_DB + 28) ∧
      t.getReg .x6 = BitVec.ofNat 64 RO_MT ∧
      (∀ i < 560, t.getMem (BitVec.ofNat 64 (RO_MS + 8 * i)) = msWords.getD i 0) ∧
      (∀ a : Word, a.toNat < RO_MS ∨ RO_MT ≤ a.toNat → t.getMem a = s.getMem a) := by
  have hσ : σ0.toState s SG_PC_sg_gen = s := by
    apply MachineState.ext' <;> try rfl
    · funext r
      cases r <;> first | rfl | exact hsp.symm
    · funext a
      refine memEval_agree s pMem (fun p hp => ?_) a
      simp only [pMem, List.mem_map, List.mem_range] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact (hpar k hk).symm
    · exact hpc.symm
  have h := pathRun_reloc_from genRun gen_indep codeAt_SG_sg_gen s hpc hσ (by simp [Result.obligs, genRun.res, Oblig.all])
  refine ⟨_, h, ?_, ?_, ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [SymState.toState_pc]; rfl
  · rw [SymState.toState_getReg]; rfl
  · rw [SymState.toState_getReg]; rfl
  · rw [SymState.toState_getMem, memEval_lookC s _ gen_ok, hz i hi]
    exact gen_tab i hi
  · rw [SymState.toState_getMem]
    exact memEval_out s hpar _ gen_ok a ha

end ShrincsGolfCandidate.S2769.Machine.SgGen
