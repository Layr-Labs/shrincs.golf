import ShrincsGolfCandidate.ShrincsWotsCompressReturn
import ShrincsGolfCandidate.ShrincsKeygenCompressQuery
import ShrincsGolfCandidate.ShrincsRelocatedReads

/-! The verifier's compression helper shares the checked word semantics with key generation. -/
namespace ShrincsGolfCandidate.ShrincsMappedReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option maxHeartbeats 1000000

def rename (mapping : Word → Word) : E → E
  | .c x => .c x
  | .reg r => .reg r
  | .ld (.c a) => .ld (.c (mapping a))
  | .ld a => .ld a
  | .un op a => .un op (rename mapping a)
  | .bin op a b => .bin op (rename mapping a) (rename mapping b)
  | .ite op x y a b => .ite op (rename mapping x) (rename mapping y)
      (rename mapping a) (rename mapping b)

def state (mapping : Word → Word) (s : MachineState) : MachineState :=
  { s with mem := fun addr => s.getMem (mapping addr) }

theorem rename_eval (e : E) (s : MachineState) (mapping : Word → Word)
    (h : ShrincsRelocatedReads.constantReads e = true) :
    (rename mapping e).eval s = e.eval (state mapping s) := by
  induction e with
  | c x => rfl
  | reg r => rfl
  | ld a ih => cases a <;> simp_all [ShrincsRelocatedReads.constantReads, rename, E.eval, state, MachineState.getMem]
  | un op a ih => simp_all [ShrincsRelocatedReads.constantReads, rename, E.eval]
  | bin op a b iha ihb => simp_all [ShrincsRelocatedReads.constantReads, rename, E.eval]
  | ite op x y a b ihx ihy iha ihb => simp_all [ShrincsRelocatedReads.constantReads, rename, E.eval]
end ShrincsGolfCandidate.ShrincsMappedReads

namespace ShrincsGolfCandidate.ShrincsWotsCompressQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def mapping (addr : Word) : Word :=
  if 16770040 ≤ addr.toNat ∧ addr.toNat < 16770600 then addr+6384
  else if 16770616 ≤ addr.toNat ∧ addr.toNat < 16770648 then addr+6448
  else addr+6288

def mapped (s : MachineState) : MachineState := ShrincsMappedReads.state mapping s

def query (s : MachineState) : Query := ShrincsKeygenCompressFrame.compressQuery (mapped s)

private theorem constant_reads (i : Fin 80) :
    ShrincsRelocatedReads.constantReads (ShrincsKeygenCompressFrame.frameExpr i) = true := by
  fin_cases i <;> rfl

private theorem frame_read (i : Fin 80) :
    readMem {} ⟨none, BitVec.ofNat 64 (16775640+8*i.val)⟩ ShrincsWotsCompressHelper.frame.res.st.mem =
      some (ShrincsMappedReads.rename mapping (ShrincsKeygenCompressFrame.frameExpr i), []) := by
  fin_cases i <;> rfl

theorem frame_word (s : MachineState) (i : Fin 80) :
    (ShrincsWotsCompressHelper.frame.res.toState s).getMem (BitVec.ofNat 64 (16775640+8*i.val)) =
      (query s).2.extractLsb' (64*i.val) 64 := by
  have h := Result.toState_getMem_of_read ShrincsWotsCompressHelper.frame.res s (frame_read i)
    (by simp [Oblig.all])
  exact h.trans ((ShrincsMappedReads.rename_eval _ s mapping (constant_reads i)).trans
    ((ShrincsKeygenCompressFrame.frame_word_expr (mapped s) i).symm.trans
    (ShrincsKeygenCompressQuery.frame_word (mapped s) i)))

theorem frame_query (s : MachineState) :
    hashInput (ShrincsWotsCompressHelper.frame.res.toState s) = query s := by
  have words : (ShrincsWotsCompressHelper.frame.res.toState s).readWords 16775640 80 =
      List.ofFn (fun i : Fin 80 => (query s).2.extractLsb' (64*i.val) 64) :=
    (ShrincsWordAssembly.readWords_ofFn (ShrincsWotsCompressHelper.frame.res.toState s) 16775640 80).trans
      (congrArg List.ofFn (funext (frame_word s)))
  rw [hashInput_eq_words (ShrincsWotsCompressHelper.frame.res.toState s) 9 rfl (by decide)
    (by change 16775640 % 8 = 0; decide)]
  change queryOfWords 9 ((ShrincsWotsCompressHelper.frame.res.toState s).readWords 16775640 80) = query s
  rw [words]
  change (⟨9, BitVec.ofNat 5120 (wordsToNat _)⟩ : Query) = query s
  rw [ShrincsWordAssembly.word_slices (n := 80)]
  rfl

end ShrincsGolfCandidate.ShrincsWotsCompressQuery
#print axioms ShrincsGolfCandidate.ShrincsWotsCompressQuery.frame_query
