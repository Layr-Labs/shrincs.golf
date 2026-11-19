import ShrincsGolfCandidate.ShrincsWotsChainRefinement
import ShrincsGolfCandidate.ShrincsWotsIteration

/-! Signature nodes are loaded unchanged before reference WOTS recovery. -/
namespace ShrincsGolfCandidate.ShrincsWotsLoadRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsWotsChainContext (value)
open ShrincsWotsChainRefinement (node Context)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def sourceExpr (i : Fin 35) (j : Fin 2) : E :=
  if 16*i.val+8*j.val = 0 then .ld (.reg .x27)
  else .ld (.bin .add (.reg .x27) (.c (BitVec.ofNat 64 (16*i.val+8*j.val))))

private theorem loaded_read (i : Fin 35) (j : Fin 2) :
    readMem {} ⟨none, BitVec.ofNat 64 (16777096+8*j.val)⟩ (ShrincsWotsChainLoad.result i).st.mem =
      some (sourceExpr i j, []) := by fin_cases i <;> fin_cases j <;> rfl

private theorem source_eval (s : MachineState) (i : Fin 35) (j : Fin 2) :
    (sourceExpr i j).eval s = s.getMem (s.getReg .x27 + BitVec.ofNat 64 (16*i.val+8*j.val)) := by
  unfold sourceExpr
  split
  · rename_i h
    simp only [h]
    change s.getMem (s.getReg .x27) = s.getMem (s.getReg .x27 + 0#64)
    rw [BitVec.add_zero]
  · rfl

theorem loaded_word (s : MachineState) (i : Fin 35) (j : Fin 2) :
    (ShrincsWotsLoadedChain.loaded s i).getMem (BitVec.ofNat 64 (16777096+8*j.val)) =
      s.getMem (s.getReg .x27 + BitVec.ofNat 64 (16*i.val+8*j.val)) :=
  (Result.toState_getMem_of_read (ShrincsWotsChainLoad.result i) s (loaded_read i j)
    (by simp [Oblig.all])).trans (source_eval s i j)

def signatureNode (s : MachineState) (i : Fin 35) : Bytes 16 :=
  s.getMem (s.getReg .x27 + BitVec.ofNat 64 (16*i.val+8)) ++
    s.getMem (s.getReg .x27 + BitVec.ofNat 64 (16*i.val))

theorem loaded_value (s : MachineState) (i : Fin 35) :
    value (ShrincsWotsLoadedChain.loaded s i) = signatureNode s i := by
  have h0 := loaded_word s i (⟨0, by decide⟩ : Fin 2)
  have h1 := loaded_word s i (⟨1, by decide⟩ : Fin 2)
  norm_num only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at h0 h1
  exact congrArg₂ BitVec.append h1 h0

private theorem loaded_reg (s : MachineState) (i : Fin 35) (j : Fin 2) :
    (ShrincsWotsLoadedChain.loaded s i).getReg (if j.val = 0 then .x10 else .x11) =
      s.getMem (s.getReg .x27 + BitVec.ofNat 64 (16*i.val+8*j.val)) := by
  have hr : (ShrincsWotsChainLoad.result i).st.regs.get (if j.val = 0 then .x10 else .x11) =
      sourceExpr i j := by fin_cases i <;> fin_cases j <;> rfl
  fin_cases j
  · change ((ShrincsWotsChainLoad.result i).st.regs.get .x10).eval s = _
    change (ShrincsWotsChainLoad.result i).st.regs.get .x10 = sourceExpr i (⟨0, by decide⟩ : Fin 2) at hr
    rw [hr, source_eval]
  · change ((ShrincsWotsChainLoad.result i).st.regs.get .x11).eval s = _
    change (ShrincsWotsChainLoad.result i).st.regs.get .x11 = sourceExpr i (⟨1, by decide⟩ : Fin 2) at hr
    rw [hr, source_eval]

theorem loaded_node (s : MachineState) (i : Fin 35) :
    node (ShrincsWotsLoadedChain.loaded s i) = value (ShrincsWotsLoadedChain.loaded s i) := by
  have h0 := loaded_reg s i (⟨0, by decide⟩ : Fin 2)
  have h1 := loaded_reg s i (⟨1, by decide⟩ : Fin 2)
  norm_num only [Fin.val_mk, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, if_pos, if_neg,
    Nat.one_ne_zero] at h0 h1
  rw [loaded_value]
  exact congrArg₂ BitVec.append h1 h0

theorem loaded_context (s : MachineState) (i : Fin 35)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    Context layer tree leaf (BitVec.ofNat 6 i.val) (ShrincsWotsLoadedChain.loaded s i) := by
  constructor
  · fin_cases i <;> exact hl
  · fin_cases i <;> exact ht
  · fin_cases i <;> exact hk
  · change ((ShrincsWotsChainLoad.result i).toState s).getReg .x19 = _
    rw [(ShrincsWotsChainLoad.parameters s i).2.1]
    fin_cases i <;> rfl

theorem body_node (hash : Hash) (s : MachineState) (d : Fin 16) (hs : node s = value s) :
    node (ShrincsWotsChainExecution.body hash s d).state =
      value (ShrincsWotsChainExecution.body hash s d).state := by
  apply ShrincsWotsChainRefinement.run_node
  have hn : node (ShrincsWotsChainExecution.branchState s d) = node s := by fin_cases d <;> rfl
  exact hn.trans (hs.trans (ShrincsWotsChainRefinement.branch_value s d).symm)

theorem recovered_node (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (hl : s.getReg .x18 = layer.setWidth 64) (ht : s.getReg .x8 = tree.setWidth 64)
    (hk : s.getReg .x9 = leaf.setWidth 64) :
    ShrincsBytes.unpack (node (ShrincsWotsIteration.trace hash s i hd).state) =
      SLHDSA.chain (ShrincsWotsSecurity.rawPrimitives hash) ShrincsMachine.publicSeed
        (ShrincsBoundedAddress.address layer tree 0 leaf (BitVec.ofNat 6 i.val) 0)
        (ShrincsBytes.unpack (signatureNode s i)) (ShrincsWotsLoadedChain.digit s i hd).val
        (15-(ShrincsWotsLoadedChain.digit s i hd).val) := by
  have hv := ShrincsWotsChainRefinement.body_value hash (ShrincsWotsLoadedChain.loaded s i)
    (ShrincsWotsLoadedChain.digit s i hd) layer tree leaf (BitVec.ofNat 6 i.val)
    (loaded_context s i layer tree leaf hl ht hk)
  rw [loaded_value] at hv
  exact (congrArg ShrincsBytes.unpack (body_node hash (ShrincsWotsLoadedChain.loaded s i)
    (ShrincsWotsLoadedChain.digit s i hd) (loaded_node s i))).trans hv

end ShrincsGolfCandidate.ShrincsWotsLoadRefinement
#print axioms ShrincsGolfCandidate.ShrincsWotsLoadRefinement.recovered_node
