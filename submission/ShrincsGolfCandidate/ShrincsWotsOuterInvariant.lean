import ShrincsGolfCandidate.ShrincsWotsDigitMemory

/-! The invariant for the 35-chain WOTS recovery loop. -/
namespace ShrincsGolfCandidate.ShrincsWotsOuterInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsIteration ShrincsWotsLoadedChain
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Invariant (i : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776288
  counter : s.getReg .x19 = BitVec.ofNat 64 i
  digitsBase : s.getReg .x22 = 16776344
  lastHash : s.getReg .x23 = 14
  chainLimit : s.getReg .x24 = 15
  endpoints : s.getReg .x25 = 16776424
  count : s.getReg .x26 = 35
  signatureBound : (s.getReg .x27).toNat+560 ≤ 6000
  signatureAlign : (s.getReg .x27).toNat % 8 = 0
  digits : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776344+j.val))).toNat ≤ 15

theorem entry_eq (s : MachineState) (i : Fin 35) (hs : Invariant i.val s)
    (hp : s.pc = 5588) : (ShrincsWotsChainLoad.entry i).toState s 5588 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | exact hs.stack.symm | exact hs.counter.symm | exact hs.digitsBase.symm | rfl
  · exact hp.symm

private theorem endpoint_register (s : MachineState) (i : Fin 35) (r : Reg)
    (hr : r ∈ [.x2, .x22, .x23, .x24, .x27]) :
    ((ShrincsWotsEndpoint.result i).toState s).getReg r = s.getReg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr <;> subst r <;> fin_cases i <;> rfl

private theorem endpoint_limits (s : MachineState) (i : Fin 35) :
    ((ShrincsWotsEndpoint.result i).toState s).getReg .x25 = 16776424 ∧
    ((ShrincsWotsEndpoint.result i).toState s).getReg .x26 = 35 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

private theorem body_register (hash : Hash) (s : MachineState) (d : Fin 16) (r : Reg)
    (hr : r ∈ [.x22, .x27]) :
    (ShrincsWotsChainExecution.body hash s d).state.getReg r = s.getReg r := by
  have h := ShrincsWotsChainPreserved.body_preserved hash s d
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with hr | hr <;> subst r
  · rw [h .x22 (by decide)]
    fin_cases d <;> rfl
  · rw [h .x27 (by decide)]
    fin_cases d <;> rfl

private theorem body_last_hash (hash : Hash) (s : MachineState) (d : Fin 16) :
    (ShrincsWotsChainExecution.body hash s d).state.getReg .x23 = 14 := by
  rw [ShrincsWotsChainPreserved.body_preserved hash s d .x23 (by decide)]
  fin_cases d <;> rfl

private theorem body_invariant (hash : Hash) (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776288) (hl : s.getReg .x24 = 15) :
    ShrincsWotsChainInvariant.Invariant (d.val+(15-d.val))
      (ShrincsWotsChainExecution.body hash s d).state := by
  have hd := d.isLt
  exact ShrincsWotsChainLoop.invariant hash (15-d.val) d.val
    (ShrincsWotsChainExecution.branchState s d) (by omega)
    (ShrincsWotsChainBranch.next_invariant s d hsp hl)

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 35)
    (hs : Invariant i.val s) :
    Invariant (i.val+1) (next hash s i (hs.digits i)) := by
  have hl := loaded_parameters s i
  have hb := body_invariant hash (loaded s i) (digit s i (hs.digits i)) hl.1 (hl.2.2.trans hs.chainLimit)
  have h27 : (next hash s i (hs.digits i)).getReg .x27 = s.getReg .x27 := by
    rw [next, endpoint_register _ i .x27 (by decide)]
    rw [trace, body_register hash _ _ .x27 (by decide)]
    exact (ShrincsWotsChainLoad.parameters s i).2.2.2.2
  constructor
  · rw [next, endpoint_register _ i .x2 (by decide)]
    exact hb.stack
  · exact next_counter hash s i (hs.digits i)
  · rw [next, endpoint_register _ i .x22 (by decide)]
    rw [trace, body_register hash _ _ .x22 (by decide)]
    exact (ShrincsWotsChainLoad.parameters s i).2.2.2.1
  · rw [next, endpoint_register _ i .x23 (by decide)]
    exact body_last_hash hash _ _
  · rw [next, endpoint_register _ i .x24 (by decide)]
    exact hb.limit
  · exact (endpoint_limits _ i).1
  · exact (endpoint_limits _ i).2
  · rw [h27]; exact hs.signatureBound
  · rw [h27]; exact hs.signatureAlign
  · intro j
    rw [ShrincsWotsDigitMemory.bytes_preserved s _
      (ShrincsWotsDigitMemory.iteration_preserved hash s i (hs.digits i)) j]
    exact hs.digits j

end ShrincsGolfCandidate.ShrincsWotsOuterInvariant
#print axioms ShrincsGolfCandidate.ShrincsWotsOuterInvariant.next_invariant
