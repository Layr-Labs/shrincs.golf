import ShrincsGolfCandidate.ShrincsSignWotsSigningChain
import ShrincsGolfCandidate.ShrincsSignWotsStore

/-! Caller registers and the digit buffer survive each WOTS signing element. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsPreserved
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def reg (i : Fin 10) : Reg :=
  match i.val with
  | 0 => .x8
  | 1 => .x9
  | 2 => .x18
  | 3 => .x19
  | 4 => .x21
  | 5 => .x22
  | 6 => .x23
  | 7 => .x24
  | 8 => .x26
  | _ => .x27

theorem secret_register (s : MachineState) (a : BitVec 256) (r : Fin 10) :
    (ShrincsSignWotsSecret.returned s a).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem step_register (s : MachineState) (a : BitVec 256) (r : Fin 10) :
    (ShrincsSignWotsChainStep.next s a).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> rfl

theorem loop_register (hash : Hash) (n : Nat) (s : MachineState) (r : Fin 10) :
    (ShrincsSignWotsChainLoop.run hash n s).getReg (reg r) = s.getReg (reg r) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih _).trans (step_register s _ r)

theorem body_register (hash : Hash) (s : MachineState) (d : Fin 16) (r : Fin 10) :
    (ShrincsSignWotsChainBody.result hash s d).getReg (reg r) = s.getReg (reg r) := by
  unfold ShrincsSignWotsChainBody.result
  split
  · rfl
  · have h := loop_register hash d.val (ShrincsSignWotsChainBody.initCounter.res.toState s) r
    fin_cases r <;> exact h

theorem select_register (s : MachineState) (i : Fin 35) (r : Fin 10)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    ((ShrincsSignWotsSelect.frame i).toState s).getReg (reg r) = s.getReg (reg r) := by
  fin_cases r <;> fin_cases i <;> first | exact hc.symm | exact hb.symm | rfl

theorem signing_register (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) (r : Fin 10)
    (hc : s.getReg .x19 = BitVec.ofNat 64 i.val) (hb : s.getReg .x23 = 16776424) :
    (ShrincsSignWotsSigningChain.result hash s i hd).getReg (reg r) = s.getReg (reg r) := by
  have hc' : (ShrincsSignWotsSigningChain.secret hash s).getReg .x19 = BitVec.ofNat 64 i.val :=
    (show (ShrincsSignWotsSigningChain.secret hash s).getReg .x19 = s.getReg .x19 from rfl).trans hc
  have hb' : (ShrincsSignWotsSigningChain.secret hash s).getReg .x23 = 16776424 :=
    (show (ShrincsSignWotsSigningChain.secret hash s).getReg .x23 = s.getReg .x23 from rfl).trans hb
  exact (body_register hash _ _ r).trans ((select_register _ i r hc' hb').trans
    (secret_register s _ r))

theorem body_memory (hash : Hash) (s : MachineState) (d : Fin 16) (addr : Word)
    (ha : ShrincsSignWotsMemory.Protected addr.toNat) :
    (ShrincsSignWotsChainBody.result hash s d).getMem addr = s.getMem addr := by
  unfold ShrincsSignWotsChainBody.result
  split
  · rfl
  · exact ShrincsSignWotsMemory.loop hash d.val
      (ShrincsSignWotsChainBody.initCounter.res.toState s) addr ha

theorem signing_memory (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) (addr : Word)
    (ha : ShrincsSignWotsMemory.Protected addr.toNat) :
    (ShrincsSignWotsSigningChain.result hash s i hd).getMem addr = s.getMem addr :=
  (body_memory hash _ _ addr ha).trans ((ShrincsSignWotsMemory.select _ i addr ha).trans
    (ShrincsSignWotsMemory.secret s _ addr ha))

theorem loop_stack (hash : Hash) (n : Nat) (s : MachineState)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsChainLoop.run hash n s).getReg .x2 = 16776128 := by
  induction n generalizing s with
  | zero => exact hsp
  | succ n ih => exact ih _ (ShrincsSignWotsChainStep.next_stack s _)

theorem body_stack (hash : Hash) (s : MachineState) (d : Fin 16)
    (hsp : s.getReg .x2 = 16776128) :
    (ShrincsSignWotsChainBody.result hash s d).getReg .x2 = 16776128 := by
  unfold ShrincsSignWotsChainBody.result
  split
  · exact hsp
  · exact loop_stack hash d.val (ShrincsSignWotsChainBody.initCounter.res.toState s) hsp

theorem signing_stack (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15) :
    (ShrincsSignWotsSigningChain.result hash s i hd).getReg .x2 = 16776128 :=
  body_stack hash _ _ (ShrincsSignWotsSigningChain.selected_stack hash s i)

theorem store_memory (s : MachineState) (i : Fin 35) (addr : Word)
    (ha : 6000 ≤ addr.toNat) (hb : (s.getReg .x21).toNat+560 ≤ 6000) :
    ((ShrincsSignWotsStore.frame i).toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp heq
  have keys : (ShrincsSignWotsStore.frame i).st.mem.map Prod.fst =
      [⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8)⟩,
       ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val)⟩] := by
    fin_cases i <;> rfl
  have hm := keys ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hn := congrArg BitVec.toNat heq
  rcases hm with h|h <;> rw [h] at hn
  all_goals simp only [Addr.eval, E.eval, BitVec.toNat_add, BitVec.toNat_ofNat] at hn
  all_goals have hi := i.isLt
  all_goals norm_num only at hn
  all_goals omega

end ShrincsGolfCandidate.ShrincsSignWotsPreserved
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPreserved.signing_register
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPreserved.signing_memory
#print axioms ShrincsGolfCandidate.ShrincsSignWotsPreserved.store_memory
