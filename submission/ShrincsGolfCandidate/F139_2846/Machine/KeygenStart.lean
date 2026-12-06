import ShrincsGolfCandidate.F139_2846.Machine.EntryProof
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 12000

abbrev mainStack : Word := 0xfffff0#64

shrincs_block mainPrologue := pathRun {} keygenImage 0x1050#64 8 0x1010#64 SymState.init
shrincs_block mainEpilogue := symRun { noAlias := true } keygen_block_102c 0x102c#64 10

private theorem initial (sk : SecretKey) :
    let s := initialState submission .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0x1000000#64 ∧
      s.getMem 0#64 = (skSeedOf sk).1 ∧ s.getMem 8#64 = (skSeedOf sk).2 := by
  let s := initialState submission .keygen sk
  have hinit : s = ((initialMachine.writeBytesAsWords
      (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords 0#64 (bytes sk)).setReg
        .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  have hpc : s.pc = 0x1000#64 := by
    rw [hinit]
    change (MachineState.writeBytesAsWords _ _ _).pc = 0x1000#64
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords]
    rfl
  have hb : ∀ i < 32, s.getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    rw [hinit]
    exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
  have hseed0 : s.getMem 0#64 = (skSeedOf sk).1 := by
    simpa [skSeedOf] using getMem_of_getByte s 0#64 sk (by decide) (by decide) hb 0 (by decide)
  have hseed1 : s.getMem 8#64 = (skSeedOf sk).2 := by
    simpa [skSeedOf] using getMem_of_getByte s 0#64 sk (by decide) (by decide) hb 1 (by decide)
  have hsp : s.getReg .x2 = 0x1000000#64 := by
    change BitVec.ofNat 64 (dataBase keygenImage) = 0x1000000#64
    rw [dataBase_keygen]
  exact ⟨hpc, hsp, hseed0, hseed1⟩

private theorem prologue (s : MachineState) (seed : Node)
    (hpc : s.pc = 0x1000#64) (hSsp : s.getReg .x2 = 0x1000000#64)
    (hseed0 : s.getMem 0#64 = seed.1) (hseed1 : s.getMem 8#64 = seed.2) :
    ∃ t, Steps keygenImage s 9 9 t ∧
      t.pc = keygen_pc_xmss_tree ∧ t.getReg .x1 = 0x102c#64 ∧
      t.getReg .x2 = mainStack ∧ t.getReg .x10 = 8#64 ∧
      t.getReg .x11 = 1#64 ∧ t.getReg .x12 = 0#64 ∧
      t.getMem 0xfffff8#64 = 0x1008#64 ∧
      t.getMem 0#64 = seed.1 ∧ t.getMem 8#64 = seed.2 := by
  obtain ⟨u, hentry, hUpc, hUra, hUsp, hUmem⟩ := EntryProof.enter .keygen s hpc
  have hsp := hUsp.trans hSsp
  have hSavedAddr : u.getReg .x2 + 0xfffffffffffffff8#64 = 0xfffff8#64 := by
    rw [hsp] <;> rfl
  have ho : ∀ o ∈ mainPrologue.res.st.obl, o.holds u := by
    intro o ho
    simp only [mainPrologue.res, List.mem_singleton] at ho
    subst o
    change accessValid (u.getReg .x2 + 0xfffffffffffffff8#64) 8 = true
    rw [hSavedAddr]
    decide
  obtain ⟨hsteps, _, _⟩ :=
    pathRun_sound {} keygenImage 0x1050#64 u 8 0x1010#64 SymState.init
      mainPrologue.res mainPrologue ho
  rw [← hUpc, SymState.init_toState] at hsteps
  have hmem (addr : Word) : u.getMem addr = s.getMem addr := by
    simp [MachineState.getMem, hUmem]
  let t := mainPrologue.res.toState u
  have hStore (w : Word) : t.getMem w =
      if w = u.getReg .x2 + 0xfffffffffffffff8#64 then u.getReg .x1 else u.getMem w := rfl
  refine ⟨t, hentry.trans hsteps, rfl, rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change u.getReg .x2 + 0xfffffffffffffff0#64 = mainStack
    rw [hsp] <;> rfl
  · rw [hStore, hSavedAddr, if_pos rfl, hUra]
  · rw [hStore, hSavedAddr, if_neg (by decide), hmem, hseed0]
  · rw [hStore, hSavedAddr, if_neg (by decide), hmem, hseed1]

/-- The wrapper and main prologue call the height-eight tree with base leaf
    zero. The secret seed stays in its input buffer. -/
theorem start (sk : SecretKey) :
    ∃ t, Steps keygenImage (initialState submission .keygen sk) 9 9 t ∧
      t.pc = keygen_pc_xmss_tree ∧ t.getReg .x1 = 0x102c#64 ∧
      t.getReg .x2 = mainStack ∧ t.getReg .x10 = 8#64 ∧
      t.getReg .x11 = 1#64 ∧ t.getReg .x12 = 0#64 ∧
      t.getMem 0xfffff8#64 = 0x1008#64 ∧
      t.getMem 0#64 = (skSeedOf sk).1 ∧ t.getMem 8#64 = (skSeedOf sk).2 := by
  obtain ⟨hpc, hsp, h0, h1⟩ := initial sk
  exact prologue _ _ hpc hsp h0 h1

private theorem readPk (s : MachineState) (lo hi : Word)
    (hlo : s.getMem 32#64 = lo) (hhi : s.getMem 40#64 = hi) :
    readOutput submission.sizes submission.layout .keygen s = packNode16 (lo, hi) := by
  change readBuffer s (32#64).toNat (8 * 2) = packNode16 (lo, hi)
  rw [readBuffer_eq_packWords s 32#64 2 (by decide) (by decide)]
  have hw := unpackWord_packWords (fun j : Fin 2 => s.getMem (32#64 + BitVec.ofNat 64 (8 * j.val)))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  simp only [packNode16, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · have h := congrArg (fun w : Word => w.getLsbD i) (hw ⟨0, by decide⟩)
    simp only [unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.zero_add, show (32#64 : Word) + BitVec.ofNat 64 0 = 32#64 from rfl, hlo] at h
    simpa [h64] using h
  · have hi64 : i - 64 < 64 := by omega
    have h := congrArg (fun w : Word => w.getLsbD (i - 64)) (hw ⟨1, by decide⟩)
    simp only [unpackWord, BitVec.getLsbD_extractLsb', hi64, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega,
      show (32#64 : Word) + BitVec.ofNat 64 8 = 40#64 from rfl, hhi] at h
    simpa [h64] using h

/-- Keygen returns the two raw low limbs of the final HASH answer. -/
theorem finish (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x102c#64) (hsp : s.getReg .x2 = mainStack)
    (hra : s.getMem 0xfffff8#64 = 0x1008#64)
    (h0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (h1 : s.getMem 0x1188#64 = a.extractLsb' 64 64) :
    ∃ t, Steps keygenImage s 9 9 t ∧ t.pc = 0x1008#64 ∧ t.getReg .x10 = 0#64 ∧
      readOutput submission.sizes submission.layout .keygen t = packNode16 (loNode a) := by
  let t := mainEpilogue.res.toState s
  have ho : mainEpilogue.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, mainEpilogue.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval, hsp, mainStack]
  have hlo : t.getMem 32#64 = a.extractLsb' 0 64 := by
    simp (config := {decide := true}) [t, mainEpilogue.res, memEval, Addr.eval, E.eval, h0]
  have hhi : t.getMem 40#64 = a.extractLsb' 64 64 := by
    simp (config := {decide := true}) [t, mainEpilogue.res, memEval, Addr.eval, E.eval, h1]
  refine ⟨t, symRun_sound mainEpilogue codeAt_keygen_block_102c s hpc ho, ?_, rfl,
    readPk t _ _ hlo hhi⟩
  simp (config := {decide := true}) [t, mainEpilogue.res, Addr.eval, E.eval, BinOp.eval,
    hsp, mainStack, hra]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenStart
