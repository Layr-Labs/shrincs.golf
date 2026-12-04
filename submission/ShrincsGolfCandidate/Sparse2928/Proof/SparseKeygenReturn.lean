import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLevels
namespace ShrincsGolfCandidate.Sparse2928.KeygenReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests Spec
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

shrincs_block finish := pathRun {} Images.keygenImage 0 10 0x1678 (pin SymState.init .x2 0xff99b0)

private theorem unpackNode_inj : Function.Injective unpackNode16 := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 64
  · have e := congrArg (fun n : Node => n.1.getLsbD i) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
      Nat.zero_add] using e
  · have hn : i - 64 < 64 := by omega
    have sum : 64 + (i - 64) = i := by omega
    have e := congrArg (fun n : Node => n.2.getLsbD (i - 64)) eq
    simpa only [unpackNode16, BitVec.getLsbD_extractLsb', hn, decide_true, Bool.true_and, sum] using e


theorem output (s : MachineState) (node : Node) (lo : s.getMem 32=node.1) (hi : s.getMem 40=node.2) :
    readOutput Images.submission.sizes Images.submission.layout .keygen s=packNode16 node := by
  change readBuffer s 32 16=_
  apply unpackNode_inj
  rw [unpackNode16_packNode16,readBuffer_packWords s 32 2 (by decide) (by decide)]
  let words : Fin 2→Word:=fun j=>s.getMem (BitVec.ofNat 64 (32+8*j.val))
  change (unpackWord (packWords 2 words) 0,unpackWord (packWords 2 words) 1)=_
  rw [unpackWord_packWords,unpackWord_packWords]
  exact Prod.ext lo hi

theorem run (s : MachineState) (node : Node) (pc : s.pc=0x1678) (h : KeygenLevels.Base s)
    (lo : s.getMem 0xff9ce8=node.1) (hi : s.getMem 0xff9cf0=node.2) :
    ∃ k t,Steps Images.keygenImage s k k t ∧ k≤67 ∧ fetch Images.keygenImage t=some (.base .ECALL) ∧
      t.getReg .x5=1 ∧ t.getReg .x10=0 ∧ readOutput Images.submission.sizes Images.submission.layout .keygen t=packNode16 node := by
  let t := finish.res.toState s
  have path := path_steps finish (s := s) trivial (pin_entry (init_entry s pc) h.stack)
  exact ⟨_, t, path, by decide +kernel, path_ecall finish trivial rfl, rfl, rfl,
    output t node lo hi⟩

end ShrincsGolfCandidate.Sparse2928.KeygenReturn
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenReturn.run
