import ShrincsGolfCandidate.V3.Selective2940LoaderWords
import ShrincsGolfCandidate.V3.Images

namespace ShrincsGolfCandidate.V3.Selective2940Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2940
set_option maxRecDepth 12000
set_option maxHeartbeats 250000
set_option exponentiation.threshold 30000

abbrev loaded (m : Message) (pk : PublicKey) (s : Public) : MachineState :=
  initialState Images.submission .verify (m, pk, s)

def pre (m : Message) (pk : PublicKey) :=
  (initialMachine.writeBytesAsWords (BitVec.ofNat 64 48) (bytes m)).writeBytesAsWords
    (BitVec.ofNat 64 32) (bytes pk)

def loader {n : Nat} (m : Message) (pk : PublicKey) (s : Bytes n) : MachineState :=
  ((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes s)).setReg .x2 16777216

theorem short_eq (m : Message) (pk : PublicKey) (b : Public) : loaded m pk b = loader m pk b := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _ = _
  rw [MachineState.writeBytesAsWords_nil]
  rfl

theorem long_eq (m : Message) (pk : PublicKey) (b : Expanded) :
    initialState Images.expandedSubmission .verify (m, pk, b) = loader m pk b := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _ = _
  rw [MachineState.writeBytesAsWords_nil]
  rfl

def core (s : MachineState) : MachineState := { s with mem := fun _ => 0 }

private theorem write_core (s : MachineState) (a : Word) (bs : List Byte) :
    core (s.writeBytesAsWords a bs) = core s := by
  cases bs with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons b bs => rw [MachineState.writeBytesAsWords.eq_2, write_core]; rfl
termination_by bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem loader_core {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    core (loader m pk b) = initialMachine.setReg .x2 16777216 := by
  change (core (((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes b)))).setReg .x2 16777216 = _
  simp only [pre, write_core]
  rfl

theorem loader_regs {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    (loader m pk b).regs = (initialMachine.setReg .x2 16777216).regs := by
  have z := congrArg MachineState.regs (loader_core m pk b); exact z

theorem loader_mem {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) (a : Word)
    (hn : 128 + 8 * n < 2 ^ 64) :
    (loader m pk b).getMem a =
      if 128 ≤ a.toNat ∧ (a.toNat - 128) % 8 = 0 ∧ a.toNat - 128 < n
      then b.extractLsb' (8 * (a.toNat - 128)) 64 else (pre m pk).getMem a := by
  rw [loader, MachineState.getMem_setReg]
  have hv := written_chunk (bytes b) (pre m pk) 128 a.toNat (by simpa only [bytes_length] using hn) a.isLt
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, bytes_length, bytes_chunk] using hv

def afterLui (s : MachineState) : MachineState := (s.setReg .x31 0x2000).setPC 0x1004
shrincs_block entry := pathRun {} Images.verifyImage 0x1004 14 0x1000 SymState.init

private theorem word {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) (off : Nat)
    (ha : off % 8 = 0) (hb : off < n) (hn : 128 + 8 * n < 2 ^ 64) :
    (loader m pk b).getMem (BitVec.ofNat 64 (128 + off)) = b.extractLsb' (8 * off) 64 := by
  rw [loader, MachineState.getMem_setReg]; exact written_value _ _ _ _ _ hn ha hb

private theorem off (m : Message) (pk : PublicKey) (s : Public) (a : Word) (hs : a ≠ 136) (hl : a ≠ 3056) :
    (loader m pk s).getMem a = (loader m pk (widen s)).getMem a := by
  rw [loader_mem _ _ _ _ (by decide), loader_mem _ _ _ _ (by decide)]
  have notSalt : a.toNat ≠ 136 := by intro eq; apply hs; exact BitVec.eq_of_toNat_eq eq
  have notLast : a.toNat ≠ 3056 := by intro eq; apply hl; exact BitVec.eq_of_toNat_eq eq
  by_cases yes : 128 ≤ a.toNat ∧ (a.toNat - 128) % 8 = 0 ∧ a.toNat - 128 < 2935
  · have y : 128 ≤ a.toNat ∧ (a.toNat - 128) % 8 = 0 ∧ a.toNat - 128 < 2933 := by omega
    rw [if_pos y, if_pos yes]; apply word_other <;> omega
  · rw [if_neg (by omega), if_neg yes]

private theorem post_head (s : MachineState) :
    (entry.res.toState s).getMem 136 = replaceHalfword (s.getMem 136) 3 0 := rfl

private theorem post_last (s : MachineState) :
    (entry.res.toState s).getMem 3056 = mergeTail (s.getMem 3056) (s.getMem 136) := rfl

private theorem frame (s : MachineState) (a : Word) (hs : a ≠ 136) (hl : a ≠ 3056) :
    (entry.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [entry.res, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact hl
  · exact hs

private theorem readback (m : Message) (pk : PublicKey) (s : Public) :
    (entry.res.toState (loader m pk s)).mem = (loader m pk (widen s)).mem := by
  funext a
  change (entry.res.toState (loader m pk s)).getMem a = (loader m pk (widen s)).getMem a
  by_cases head : a = 136
  · subst a
    rw [post_head, show (136 : Word) = BitVec.ofNat 64 (128 + 8) from rfl,
      word _ _ _ _ (by decide) (by decide) (by decide),
      word _ _ _ _ (by decide) (by decide) (by decide)]
    exact word_head s
  by_cases last : a = 3056
  · subst a
    rw [post_last, show (3056 : Word) = BitVec.ofNat 64 (128 + 2928) from rfl,
      show (136 : Word) = BitVec.ofNat 64 (128 + 8) from rfl,
      word _ _ _ 2928 (by decide) (by decide) (by decide),
      word _ _ _ 8 (by decide) (by decide) (by decide),
      word _ _ _ 2928 (by decide) (by decide) (by decide)]
    exact word_last s
  exact (frame _ a head last).trans (off m pk s a head last)

private theorem core_entry (s : MachineState) (r5 : s.regs .x5 = 0) (r6 : s.regs .x6 = 0) (r8 : s.regs .x8 = 0) :
    core (entry.res.toState s) = afterLui (core s) := by
  have sameRegs : (entry.res.toState s).regs = (afterLui (core s)).regs := by
    funext r; cases r <;> first | exact r5.symm | exact r6.symm | exact r8.symm | rfl
  exact congrArg (fun rs : Reg → Word => { s with regs := rs, pc := 0x1004, mem := fun _ => 0 }) sameRegs

private theorem ext' (s t : MachineState) (h : core s = core t) (v : s.mem = t.mem) : s = t := by
  cases s; cases t; simp_all [core]

private theorem run_raw (x y : MachineState) (pc : x.pc = 0x1000)
    (r5 : x.regs .x5 = 0) (r6 : x.regs .x6 = 0) (r8 : x.regs .x8 = 0)
    (coreEq : core x = core y) (memory : (entry.res.toState x).mem = y.mem) :
    Steps Images.verifyImage x 13 13 (afterLui y) := by
  have prefixRun := path_steps entry (s := x) trivial (init_entry x pc)
  have equal : entry.res.toState x = afterLui y :=
    ext' _ _ ((core_entry x r5 r6 r8).trans (congrArg afterLui coreEq)) memory
  exact equal ▸ prefixRun

private theorem from_loader (x y : MachineState)
    (hx : core x = initialMachine.setReg .x2 16777216)
    (hy : core y = initialMachine.setReg .x2 16777216)
    (memory : (entry.res.toState x).mem = y.mem) :
    Steps Images.verifyImage x 13 13 (afterLui y) := by
  have pc : x.pc = 0x1000 := congrArg MachineState.pc hx
  have r5 : x.regs .x5 = 0 := congrArg (fun z : MachineState => z.regs .x5) hx
  have r6 : x.regs .x6 = 0 := congrArg (fun z : MachineState => z.regs .x6) hx
  have r8 : x.regs .x8 = 0 := congrArg (fun z : MachineState => z.regs .x8) hx
  exact run_raw x y pc r5 r6 r8 (hx.trans hy.symm) memory

private theorem change_buffers {a b x y : MachineState} (ha : a = x) (hb : b = y)
    (h : Steps Images.verifyImage x 13 13 (afterLui y)) :
    Steps Images.verifyImage a 13 13 (afterLui b) := by
  subst ha; subst hb; exact h

theorem run (m : Message) (pk : PublicKey) (s : Public) :
    Steps Images.verifyImage (loaded m pk s) 13 13
      (afterLui (initialState Images.expandedSubmission .verify (m, pk, widen s))) :=
  @change_buffers (loaded m pk s) (initialState Images.expandedSubmission .verify (m, pk, widen s))
    (loader m pk s) (loader m pk (widen s)) (short_eq m pk s) (long_eq m pk (widen s))
    (from_loader (loader m pk s) (loader m pk (widen s)) (loader_core m pk s)
      (loader_core m pk (widen s)) (readback m pk s))

end ShrincsGolfCandidate.V3.Selective2940Loader
