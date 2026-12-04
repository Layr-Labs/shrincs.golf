import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenLevels
namespace ShrincsGolfCandidate.Sparse2928.KeygenReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests Spec
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

shrincs_block restore := pathRun {} Images.keygenImage 0x16d4 24 0x1678 (pin (pin SymState.init .x2 0xff99b0) .x22 0xffff90)
def writer :=pin (pin (pin SymState.init .x1 0x1728) .x2 0xffff30) .x8 32
shrincs_block serialize := pathRun {} Images.keygenImage 0x17b8 38 0x16d4 writer
shrincs_block done := pathRun {} Images.keygenImage 0 4 0x17b8 (pin SymState.init .x1 0x1010)

def rev (x old : Word) : Nat→Word
  | 0=>old
  | n+1=>StoreKind.b.merge (rev x old n) (7-n) (if n=7 then x else x >>> (8*(7-n)))

theorem reverse_bytes (x old : Word) : rev x old 8=x := by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  interval_cases i <;> simp [rev,StoreKind.merge,replaceByte,extractByte,BitVec.truncate,BitVec.zeroExtend]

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

structure Restored (s : MachineState) (node : Node) : Prop where
  pc : s.pc=0x16d4
  stack : s.getReg .x2=0xffff30
  ret : s.getReg .x1=0x1728
  out : s.getReg .x8=32
  keyReturn : s.getMem 0xffffb8=0x1010
  lo : s.getMem 0xffff90=node.1
  hi : s.getMem 0xffff98=node.2

theorem restored (s : MachineState) (node : Node) (pc : s.pc=0x1678) (h : KeygenLevels.Base s)
    (lo : s.getMem 0xff9ce8=node.1) (hi : s.getMem 0xff9cf0=node.2) :
    ∃ t,Steps Images.keygenImage s restore.res.steps restore.res.cycles t ∧ Restored t node := by
  exact ⟨_,path_steps restore (s:=s) trivial (pin_entry (pin_entry (init_entry s pc) h.stack) h.root),
    rfl,rfl,h.mem.treeReturn,h.mem.publicOut,h.mem.keyReturn,lo,hi⟩

theorem run (s : MachineState) (node : Node) (pc : s.pc=0x1678) (h : KeygenLevels.Base s)
    (lo : s.getMem 0xff9ce8=node.1) (hi : s.getMem 0xff9cf0=node.2) :
    ∃ k t,Steps Images.keygenImage s k k t ∧ k≤67 ∧ fetch Images.keygenImage t=some (.base .ECALL) ∧
      t.getReg .x5=1 ∧ t.getReg .x10=0 ∧ readOutput Images.submission.sizes Images.submission.layout .keygen t=packNode16 node := by
  obtain ⟨u,base,r⟩:=restored s node pc h lo hi
  let v:=serialize.res.toState u
  have writes:=path_steps serialize (s:=u) trivial (pin_entry (pin_entry (pin_entry (init_entry u r.pc) r.ret) r.stack) r.out)
  have last:=path_steps done (s:=v) trivial (pin_entry (init_entry v (by rfl)) (show v.getReg .x1=0x1010 from r.keyReturn))
  refine ⟨_,_,(base.trans writes).trans last,by decide +kernel,path_ecall done trivial rfl,rfl,rfl,output _ _ ?_ ?_⟩
  · change rev (u.getMem 0xffff90) (u.getMem 32) 8=_
    exact (reverse_bytes _ _).trans r.lo
  · change rev (u.getMem 0xffff98) (u.getMem 40) 8=_
    exact (reverse_bytes _ _).trans r.hi
end ShrincsGolfCandidate.Sparse2928.KeygenReturn
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenReturn.run
