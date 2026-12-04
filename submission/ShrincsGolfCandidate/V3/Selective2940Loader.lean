import ShrincsGolfCandidate.V3.Selective2940LoaderWords
import ShrincsGolfCandidate.V3.Images
namespace ShrincsGolfCandidate.V3.Selective2940Loader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Selective2940
set_option maxRecDepth 12000
set_option maxHeartbeats 140000
set_option exponentiation.threshold 30000
abbrev loaded (m : Message) (pk : PublicKey) (s : Public) : MachineState :=
  initialState Images.submission .verify (m,pk,s)

def pre (m : Message) (pk : PublicKey) :=
  (initialMachine.writeBytesAsWords (BitVec.ofNat 64 48) (bytes m)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)

def loader {n : Nat} (m : Message) (pk : PublicKey) (s : Bytes n) : MachineState :=
  ((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes s)).setReg .x2 16777216

theorem short_eq (m : Message) (pk : PublicKey) (b : Public) : loaded m pk b = loader m pk b := by
  simp only [loaded, initialState,inputBuffers,List.foldl_cons,List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _=_
  rw [MachineState.writeBytesAsWords_nil]
  rfl
theorem long_eq (m : Message) (pk : PublicKey) (b : Expanded) : initialState Images.expandedSubmission .verify (m,pk,b) = loader m pk b := by
  simp only [loaded, initialState,inputBuffers,List.foldl_cons,List.foldl_nil]
  change ((((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes m)).writeBytesAsWords _ (bytes pk)).writeBytesAsWords _ (bytes b)).setReg _ _=_
  rw [MachineState.writeBytesAsWords_nil]
  rfl

def core (s : MachineState) : MachineState := {s with mem := fun _=>0}

private theorem write_core (s : MachineState) (a : Word) (bs : List Byte) :
    core (s.writeBytesAsWords a bs)=core s := by
  cases bs with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons b bs => rw [MachineState.writeBytesAsWords.eq_2,write_core];rfl
termination_by bs.length
decreasing_by simp only [List.length_drop,List.length_cons];omega

theorem loader_core {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    core (loader m pk b)=initialMachine.setReg .x2 16777216 := by
  change (core (((pre m pk).writeBytesAsWords (BitVec.ofNat 64 128) (bytes b)))).setReg .x2 16777216=_
  simp only [pre,write_core]
  rfl

theorem loader_regs {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) :
    (loader m pk b).regs=(initialMachine.setReg .x2 16777216).regs  := by
  have z := congrArg MachineState.regs (loader_core m pk b)
  exact z

theorem loader_mem {n : Nat} (m : Message) (pk : PublicKey) (b : Bytes n) (a : Word)
    (hn : 128+8*n<2^64) :
    (loader m pk b).getMem a =
      if 128≤a.toNat ∧ (a.toNat-128)%8=0 ∧ a.toNat-128<n
      then b.extractLsb' (8*(a.toNat-128)) 64 else (pre m pk).getMem a := by
  rw [loader,MachineState.getMem_setReg]
  have hv := written_chunk (bytes b) (pre m pk) 128 a.toNat (by simpa only [bytes_length] using hn) a.isLt
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,bytes_length,bytes_chunk] using hv

def afterLui (s:MachineState):MachineState := (s.setReg .x31 0x2000).setPC 0x1004
shrincs_block entry := pathRun {} Images.verifyImage 0x1004 9 0x1000 SymState.init

private theorem word {n:Nat} (m:Message) (pk:PublicKey) (b:Bytes n) (off:Nat) (ha:off%8=0) (hb:off<n) (hn:128+8*n<2^64) :
    (loader m pk b).getMem (BitVec.ofNat 64 (128+off))=b.extractLsb' (8*off) 64:=by
  rw [loader,MachineState.getMem_setReg];exact written_value _ _ _ _ _ hn ha hb

private theorem off (m:Message) (pk:PublicKey) (s:Public) (a:Word) (hs:a≠136) (hl:a≠3064):
    (loader m pk s).getMem a=(loader m pk (widen s)).getMem a :=by
  rw [loader_mem _ _ _ _ (by decide),loader_mem _ _ _ _ (by decide)]
  have notSalt:a.toNat≠136:=by intro eq;apply hs;exact BitVec.eq_of_toNat_eq eq
  have notLast:a.toNat≠3064:=by intro eq;apply hl;exact BitVec.eq_of_toNat_eq eq
  by_cases yes:128≤a.toNat ∧ (a.toNat-128)%8=0 ∧ a.toNat-128<2942
  · have y:128≤a.toNat ∧ (a.toNat-128)%8=0 ∧ a.toNat-128<2940:=by omega
    rw [if_pos y,if_pos yes];apply word_other <;> omega
  · rw [if_neg yes,if_neg (by omega)]
private theorem post_head (s:MachineState):
    (entry.res.toState s).getMem 136=replaceHalfword (s.getMem 136) 3 0:=rfl
private theorem post_last (s:MachineState):
    (entry.res.toState s).getMem 3064=replaceHalfword (s.getMem 3064) 2 (extractHalfword (s.getMem 136) 3):=by
  change replaceHalfword (s.getMem 3064) 2 (((extractHalfword (s.getMem 136) 3).zeroExtend 64).truncate 16)=_
  exact congrArg (replaceHalfword (s.getMem 3064) 2) (by simp [BitVec.truncate,BitVec.zeroExtend])
private theorem frame (s:MachineState) (a:Word) (hs:a≠136) (hl:a≠3064):
    (entry.res.toState s).getMem a=s.getMem a :=by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [entry.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact hs
  · exact hl

private theorem readback (m:Message) (pk:PublicKey) (s:Public):
    (entry.res.toState (loader m pk s)).mem=(loader m pk (widen s)).mem :=by
  funext a
  change (entry.res.toState (loader m pk s)).getMem a=(loader m pk (widen s)).getMem a
  by_cases head:a=136
  · subst a;rw [post_head,show (136:Word)=BitVec.ofNat 64 (128+8) from rfl,word _ _ _ _ (by decide) (by decide) (by decide),word _ _ _ _ (by decide) (by decide) (by decide)]
    exact word_head s
  by_cases last:a=3064
  · subst a
    rw [post_last,show (3064:Word)=BitVec.ofNat 64 (128+2936) from rfl,show (136:Word)=BitVec.ofNat 64 (128+8) from rfl,
      word _ _ _ 2936 (by decide) (by decide) (by decide),word _ _ _ 8 (by decide) (by decide) (by decide),word _ _ _ 2936 (by decide) (by decide) (by decide)]
    exact word_last s
  exact (frame _ a head last).trans (off m pk s a head last)

private theorem core_entry (s:MachineState) (r5:s.regs .x5=0) (r8:s.regs .x8=0):
    core (entry.res.toState s)=afterLui (core s) :=by
  have sameRegs : (entry.res.toState s).regs=(afterLui (core s)).regs:=by
    funext r;cases r <;> first | exact r5.symm | exact r8.symm | rfl
  exact congrArg (fun rs:Reg→Word=>{s with regs:=rs,pc:=0x1004,mem:=fun _=>0}) sameRegs
private theorem ext' (s t:MachineState) (h:core s=core t) (v:s.mem=t.mem):s=t:=by
  cases s;cases t;simp_all [core]
private theorem run_raw (x y:MachineState) (pc:x.pc=0x1000) (r5:x.regs .x5=0) (r8:x.regs .x8=0)
    (coreEq:core x=core y) (memory:(entry.res.toState x).mem=y.mem):
    Steps Images.verifyImage x 9 9 (afterLui y):=by
  have prefixRun:=path_steps entry (s:=x) trivial (init_entry x pc)
  have equal:entry.res.toState x=afterLui y:=ext' _ _ ((core_entry x r5 r8).trans (congrArg afterLui coreEq)) memory
  exact equal ▸ prefixRun

private theorem from_loader (x y:MachineState)
    (hx:core x=initialMachine.setReg .x2 16777216) (hy:core y=initialMachine.setReg .x2 16777216)
    (memory:(entry.res.toState x).mem=y.mem) : Steps Images.verifyImage x 9 9 (afterLui y) :=
  run_raw x y (congrArg MachineState.pc hx) (congrArg (fun a:MachineState=>a.regs .x5) hx)
    (congrArg (fun a:MachineState=>a.regs .x8) hx) (hx.trans hy.symm) memory

private theorem change_buffers {x y a b:MachineState}
    (hx:x=a) (hy:y=b) (f:Steps Images.verifyImage a 9 9 (afterLui b)):
    Steps Images.verifyImage x 9 9 (afterLui y):=by subst a;subst b;exact f

theorem run (m:Message) (pk:PublicKey) (s:Public):
    Steps Images.verifyImage (initialState Images.submission .verify (m,pk,s)) 9 9
      (afterLui (initialState Images.expandedSubmission .verify (m,pk,widen s))) :=
  @change_buffers (loaded m pk s) (initialState Images.expandedSubmission .verify (m,pk,widen s))
    (loader m pk s) (loader m pk (widen s)) (short_eq m pk s) (long_eq m pk (widen s))
    (from_loader (loader m pk s) (loader m pk (widen s)) (loader_core m pk s)
      (loader_core m pk (widen s)) (readback m pk s))
end ShrincsGolfCandidate.V3.Selective2940Loader
#print axioms ShrincsGolfCandidate.V3.Selective2940Loader.run
