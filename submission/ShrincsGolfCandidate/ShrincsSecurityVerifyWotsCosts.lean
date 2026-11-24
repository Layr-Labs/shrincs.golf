import ShrincsGolfCandidate.ShrincsSecuritySignAuthCosts
import ShrincsGolfCandidate.ShrincsSecuritySignDigits
import ShrincsGolfCandidate.ShrincsHypertreeRefinement

/-! Every reached hash in a verifier WOTS chain adds one raw query, with the remaining-execution count carried through the loop. -/
namespace ShrincsGolfCandidate.ShrincsSecurityVerifyWotsCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
open ShrincsSecuritySignAuthCosts (query_bind)
open ShrincsWotsChainLoop (run nextState)
open ShrincsWotsChainStep (advanceCost execute_step next_pc)
open ShrincsWotsChainInvariant (Invariant start_eq next_invariant)
open ShrincsWotsChainExecution (body branchState)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000
attribute [local irreducible] execute

theorem chain (h : Hash) (n i : Nat) (s : MachineState) (hn : i+n≤15) (hs : Invariant i s) (hp : s.pc=5624) (fuel : Nat) (hf : 807*n≤fuel) :
    calls h (execute ShrincsMachine.verifyImage fuel s) = n+calls h (execute ShrincsMachine.verifyImage (fuel-(run h n i s).steps) (run h n i s).state) := by
  induction n generalizing i s fuel with
  | zero => simp only [run,Nat.zero_add,Nat.sub_zero]
  | succ n ih =>
    have hi : i<15 := by omega
    let j : Fin 15 := ⟨i,hi⟩
    have hc := ShrincsWotsChainLoop.costs j
    have hv := execute_step s j (fuel-(advanceCost j+802))
    rw [start_eq s j hs hp,show fuel-(advanceCost j+802)+advanceCost j+802=fuel by omega] at hv
    rw [hv,query_bind,calls_map]
    simp only [run,dif_pos hi]
    change 1+calls h (execute ShrincsMachine.verifyImage (fuel-(advanceCost j+802)) (nextState h s j)) = n+1+calls h (execute ShrincsMachine.verifyImage (fuel-(advanceCost j+802+(run h n (i+1) (nextState h s j)).steps)) (run h n (i+1) (nextState h s j)).state)
    by_cases hz : n=0
    · subst n; simp only [run,Nat.add_zero,Nat.zero_add]
    · have hp' : (nextState h s j).pc = 5624 := by
        rw [nextState,next_pc]; unfold ShrincsWotsChainAdvance.nextPc; rw [if_neg]; have hv : j.val=i := rfl; omega
      have hr := ih (i+1) (nextState h s j) (by omega) (next_invariant s j _) hp' (fuel-(advanceCost j+802)) (by omega)
      rw [hr,Nat.sub_sub,←Nat.add_assoc,Nat.add_comm 1 n]

theorem body_calls (h : Hash) (s : MachineState) (d : Fin 16) (hsp : s.getReg .x2=16776288) (hl : s.getReg .x24=15) (fuel : Nat) :
    calls h (execute ShrincsMachine.verifyImage (fuel+12105) (branchState s d)) = 15-d.val + calls h (execute ShrincsMachine.verifyImage (fuel+12105-(body h s d).steps) (body h s d).state) := by
  have hv := d.isLt
  by_cases hd : d.val<15
  · have hp : (branchState s d).pc=5624 := by rw [branchState,ShrincsWotsChainBranch.next_pc]; simp [ShrincsWotsChainBranch.nextPc,show d.val≠15 by omega]
    exact chain h (15-d.val) d.val (branchState s d) (by omega) (ShrincsWotsChainBranch.next_invariant s d hsp hl) hp (fuel+12105) (by omega)
  · have hz : 15-d.val=0 := by omega
    simp only [body,hz,run,Nat.zero_add,Nat.sub_zero]

open ShrincsWotsLoadedChain (loaded digit)
open ShrincsWotsIteration (trace next)

theorem one (h : Hash) (s : MachineState) (i : Fin 35) (hs : ShrincsWotsOuterInvariant.Invariant i.val s) (hp : s.pc=5588) (fuel : Nat) :
    let hd := hs.digits i
    calls h (execute ShrincsMachine.verifyImage (fuel+12147) s) = 15-(digit s i hd).val + calls h (execute ShrincsMachine.verifyImage (fuel+12105-(trace h s i hd).steps) (next h s i hd)) := by
  intro hd
  have he := (ShrincsWotsChainLoad.load_steps s i hs.signatureBound hs.signatureAlign).execute (fuel+33+12106)
  rw [ShrincsWotsOuterInvariant.entry_eq s i hs hp] at he
  rw [show fuel+12147=(fuel+33+12106)+8 by omega,he,calls_map]
  have hl := ShrincsWotsLoadedChain.loaded_parameters s i
  have hbranch := (ShrincsWotsChainBranch.branch_steps (loaded s i) (digit s i hd)).execute (fuel+33+12105)
  rw [ShrincsWotsChainBranch.entry_eq (loaded s i) (digit s i hd) (ShrincsWotsChainLoad.parameters s i).1 (ShrincsWotsLoadedChain.loaded_digit s i hd) (hl.2.1.trans hs.lastHash)] at hbranch
  change calls h (execute ShrincsMachine.verifyImage (fuel+33+12106) (loaded s i)) = _
  rw [show fuel+33+12106=(fuel+33+12105)+1 by omega,hbranch,calls_map]
  change calls h (execute ShrincsMachine.verifyImage (fuel+33+12105) (branchState (loaded s i) (digit s i hd))) = _
  rw [body_calls h _ _ hl.1 (hl.2.2.trans hs.chainLimit)]
  have ht := (ShrincsWotsOuterLoop.iteration_bounds h s i hd).1
  have hstore := (ShrincsWotsEndpoint.store_steps (trace h s i hd).state i).execute (fuel+12105-(trace h s i hd).steps)
  rw [ShrincsWotsIteration.endpoint_entry h s i hd hs.endpoints hs.count] at hstore
  change 15-(digit s i hd).val + calls h (execute ShrincsMachine.verifyImage (fuel+33+12105-(trace h s i hd).steps) (trace h s i hd).state) = _
  rw [show fuel+33+12105-(trace h s i hd).steps=(fuel+12105-(trace h s i hd).steps)+33 by omega,hstore,calls_map]
  rfl

open ShrincsWotsOuterInvariant (entry_eq)
open ShrincsSecuritySignWotsCosts (sum)

theorem outer (h : Hash) (n i : Nat) (s : MachineState) (hs : ShrincsWotsOuterInvariant.Invariant i s) (hp : s.pc=5588)
    (hn : i+n≤35) (d : Fin 35→Nat) (hd : ∀ j : Fin 35, ShrincsWotsRecoveredEndpoints.digitValue s j = d j)
    (fuel : Nat) (hf : 12147*n≤fuel) :
    let t := ShrincsWotsOuterLoop.run h n i s hs
    calls h (execute ShrincsMachine.verifyImage fuel s) = sum (fun j => 15-d j) n i + calls h (execute ShrincsMachine.verifyImage (fuel-t.steps) t.state) := by
  dsimp only
  induction n generalizing i s fuel with
  | zero => simp only [sum,ShrincsWotsOuterLoop.run,Nat.zero_add,Nat.sub_zero]
  | succ n ih =>
    have hi : i<35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    let hj := hs.digits j
    let t := next h s j hj
    have hnxt := ShrincsWotsOuterInvariant.next_invariant h s j hs
    have h1 := one h s j hs hp (fuel-12147)
    dsimp only at h1
    have ht := (ShrincsWotsOuterLoop.iteration_bounds h s j hj).1
    rw [Nat.sub_add_cancel (by omega : 12147≤fuel),show fuel-12147+12105-(trace h s j hj).steps = fuel-((trace h s j hj).steps+42) by omega] at h1
    have dval : (digit s j hj).val = d j := hd j
    rw [dval] at h1
    rw [h1,sum,dif_pos hi,ShrincsWotsOuterLoop.run,dif_pos hi]
    dsimp only
    by_cases hz : n=0
    · subst n; simp only [sum,ShrincsWotsOuterLoop.run,Nat.add_zero,j,hj]
    · have hp' : t.pc=5588 := by
        rw [show t.pc=ShrincsWotsEndpoint.nextPc j from ShrincsWotsIteration.next_pc h s j hj]; unfold ShrincsWotsEndpoint.nextPc; rw [if_neg]; have hv : j.val=i := rfl; omega
      have hd' (k : Fin 35) : ShrincsWotsRecoveredEndpoints.digitValue t k = d k :=
        (congrArg BitVec.toNat (ShrincsWotsDigitMemory.bytes_preserved s t (ShrincsWotsDigitMemory.iteration_preserved h s j hj) k)).trans (hd k)
      have hr := ih (i+1) t hnxt hp' (by omega) hd' (fuel-((trace h s j hj).steps+42)) (by omega)
      change 15-d j+calls h (execute ShrincsMachine.verifyImage (fuel-((trace h s j hj).steps+42)) t) = _
      rw [hr,Nat.sub_sub]
      simp only [Nat.add_assoc,j,t,hj]

end ShrincsGolfCandidate.ShrincsSecurityVerifyWotsCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyWotsCosts.one

#print axioms ShrincsGolfCandidate.ShrincsSecurityVerifyWotsCosts.outer
