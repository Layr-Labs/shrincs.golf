import ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix
import ShrincsGolfCandidate.ShrincsSignLayerSigning
import ShrincsGolfCandidate.ShrincsSignLayerRecovery

/-! Count the exact WOTS digit contribution reached by signing and recovery, for any fixed oracle and sufficient fuel. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignWotsCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionPrefix (value lower)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
attribute [local irreducible] execute

def sum (v : Fin 35 → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => if hi : i < 35 then v ⟨i,hi⟩+sum v n (i+1) else 0

section
open ShrincsSignWotsIteration (steps cycles blocks result)
open ShrincsSignWotsInvariant (Invariant)
open ShrincsSignWotsLoop (run)

private theorem sign_price (s : MachineState) (i : Fin 35) (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    blocks s i hd + cycles s i hd = steps s i hd+300*blocks s i hd := by
  unfold blocks cycles steps ShrincsSignWotsChainBody.cycles ShrincsSignWotsChainBody.steps
  split <;> omega

private theorem sign_one (h : Hash) (s : MachineState) (i : Fin 35) (hs : Invariant i.val s) (hp : s.pc = 6700) (more : Nat) :
    let hd := hs.digits i
    blocks s i hd + calls h (execute ShrincsMachine.signImage more (result h s i hd)) ≤
      calls h (execute ShrincsMachine.signImage (more+steps s i hd) s) := by
  intro hd
  have hv := ShrincsSignWotsIteration.execute_iteration h s i hd hp hs.stack hs.counter hs.base hs.limit hs.pointer hs.alignment 0
  simp only [Nat.zero_add,execute,evalWithAnswerFn_pure,Execution.charge,Nat.add_zero] at hv
  exact lower h ShrincsMachine.signImage s (result h s i hd) (steps s i hd) (cycles s i hd) (blocks s i hd) (blocks s i hd) more hv (sign_price s i hd).le

theorem sign_loop (h : Hash) (n i : Nat) (s : MachineState) (d : Fin 35 → Nat)
    (hs : Invariant i s) (hp : s.pc = 6700) (hn : i+n ≤ 35)
    (hd : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776424+j.val))).toNat = d j)
    (fuel : Nat) (hf : 12949*n ≤ fuel) :
    sum (fun j => 1+(d j)) n i + calls h (execute ShrincsMachine.signImage (fuel-(run h n i s).steps) (run h n i s).state) ≤
      calls h (execute ShrincsMachine.signImage fuel s) := by
  induction n generalizing i s fuel with
  | zero => simp only [sum,run,Nat.zero_add,Nat.sub_zero,le_refl]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    let hj := hs.digits j
    let t := result h s j hj
    have hp1 := (ShrincsSignWotsIteration.bounds s j hj).1
    have hf1 : steps s j hj ≤ fuel := by omega
    have h1 := sign_one h s j hs hp (fuel-steps s j hj)
    dsimp only at h1
    rw [Nat.sub_add_cancel hf1] at h1
    have db : (ShrincsSignWotsSigningChain.digit s j hj).val = d j := hd j
    have bdef : blocks s j hj = 1+(d j) := by unfold blocks; rw [db]
    change blocks s j hj + calls h (execute ShrincsMachine.signImage (fuel-steps s j hj) t) ≤ _ at h1
    rw [bdef] at h1
    dsimp only [j] at hj
    simp only [sum, run, dif_pos hi, dif_pos hj, Nat.sub_add_eq]
    by_cases hz : n=0
    · subst n
      simpa only [sum,run,Nat.add_zero,Nat.sub_zero,j,t] using h1
    · have ht : t.pc = 6700 := by
        rw [show t.pc = ShrincsSignWotsStore.stop j from ShrincsSignWotsIteration.result_pc h s j hj]
        change (if i = 34 then _ else 6700#64) = 6700
        exact if_neg (by omega)
      have hnext := ShrincsSignWotsInvariant.next h s j hj hs
      have hdnext (k : Fin 35) : (t.getByte (BitVec.ofNat 64 (16776424+k.val))).toNat = d k :=
        (congrArg BitVec.toNat (ShrincsSignWotsInvariant.bytes h s j hj hs k)).trans (hd k)
      have hre := ih (i+1) t hnext ht (by omega) hdnext (fuel-steps s j hj) (by omega)
      have hh := Nat.le_trans (Nat.add_le_add_left hre (1+(d j))) h1
      simpa only [Nat.add_assoc,Nat.sub_sub,j,t] using hh
end

section
open ShrincsSignWotsRecoveryIteration (steps cycles blocks result)
open ShrincsSignWotsRecoveryInvariant (Invariant)
open ShrincsSignWotsRecoveryLoop (run)

private theorem recover_price (s : MachineState) (i : Fin 35) (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    blocks s i hd + cycles s i hd = steps s i hd+300*blocks s i hd := by
  unfold blocks cycles steps ShrincsSignWotsRecoveryChainBody.cycles ShrincsSignWotsRecoveryChainBody.steps
  split <;> omega

private theorem recover_one (h : Hash) (s : MachineState) (i : Fin 35) (hs : Invariant i.val s) (hp : s.pc = 7092) (more : Nat) :
    let hd := hs.digits i
    blocks s i hd + calls h (execute ShrincsMachine.signImage more (result h s i hd)) ≤
      calls h (execute ShrincsMachine.signImage (more+steps s i hd) s) := by
  intro hd
  have hv := ShrincsSignWotsRecoveryIteration.execute_iteration h s i hd hp hs.stack hs.counter hs.base hs.limit hs.chainLimit hs.pointer hs.alignment 0
  simp only [Nat.zero_add,execute,evalWithAnswerFn_pure,Execution.charge,Nat.add_zero] at hv
  exact lower h ShrincsMachine.signImage s (result h s i hd) (steps s i hd) (cycles s i hd) (blocks s i hd) (blocks s i hd) more hv (recover_price s i hd).le

theorem recover_loop (h : Hash) (n i : Nat) (s : MachineState) (d : Fin 35 → Nat)
    (hs : Invariant i s) (hp : s.pc = 7092) (hn : i+n ≤ 35)
    (hd : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776344+j.val))).toNat = d j)
    (fuel : Nat) (hf : 12150*n ≤ fuel) :
    sum (fun j => 15-(d j)) n i + calls h (execute ShrincsMachine.signImage (fuel-(run h n i s).steps) (run h n i s).state) ≤
      calls h (execute ShrincsMachine.signImage fuel s) := by
  induction n generalizing i s fuel with
  | zero => simp only [sum,run,Nat.zero_add,Nat.sub_zero,le_refl]
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    let hj := hs.digits j
    let t := result h s j hj
    have hp1 := (ShrincsSignWotsRecoveryIteration.bounds s j hj).1
    have hf1 : steps s j hj ≤ fuel := by omega
    have h1 := recover_one h s j hs hp (fuel-steps s j hj)
    dsimp only at h1
    rw [Nat.sub_add_cancel hf1] at h1
    have db : (ShrincsSignWotsRecoveryLoaded.digit s j hj).val = d j := hd j
    have bdef : blocks s j hj = 15-(d j) := by unfold blocks; rw [db]
    change blocks s j hj + calls h (execute ShrincsMachine.signImage (fuel-steps s j hj) t) ≤ _ at h1
    rw [bdef] at h1
    dsimp only [j] at hj
    simp only [sum, run, dif_pos hi, dif_pos hj, Nat.sub_add_eq]
    by_cases hz : n=0
    · subst n
      simpa only [sum,run,Nat.add_zero,Nat.sub_zero,j,t] using h1
    · have ht : t.pc = 7092 := by
        rw [show t.pc = ShrincsSignWotsRecoveryStore.nextPc j from ShrincsSignWotsRecoveryIteration.result_pc h s j hj]
        change (if i = 34 then _ else 7092#64) = 7092
        exact if_neg (by omega)
      have hnext := ShrincsSignWotsRecoveryInvariant.next h s j hj hs
      have hdnext (k : Fin 35) : (t.getByte (BitVec.ofNat 64 (16776344+k.val))).toNat = d k :=
        (congrArg BitVec.toNat (ShrincsSignWotsRecoveryInvariant.bytes h s j hj k)).trans (hd k)
      have hre := ih (i+1) t hnext ht (by omega) hdnext (fuel-steps s j hj) (by omega)
      have hh := Nat.le_trans (Nat.add_le_add_left hre (15-(d j))) h1
      simpa only [Nat.add_assoc,Nat.sub_sub,j,t] using hh
end

end ShrincsGolfCandidate.ShrincsSecuritySignWotsCosts
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignWotsCosts.sign_loop
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignWotsCosts.recover_loop
