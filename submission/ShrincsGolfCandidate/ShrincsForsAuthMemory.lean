import ShrincsGolfCandidate.ShrincsForsAuthLoad

namespace ShrincsGolfCandidate.ShrincsForsAuthMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsForsAuthLoad
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def siblingAddress (s : MachineState) : Word :=
  s.getMem 16776008#64 +
    (((s.getReg .x24).setWidth 32 >>> 4).signExtend 64 <<< 4)

private theorem address_eval (s : MachineState) :
    BinOp.add.eval (s.getMem 16776008#64)
      (BinOp.sll.eval ((BinOp.w .srl).eval (s.getReg .x24) 4#64) 4#64) = siblingAddress s := rfl

/-- Any aligned sibling wholly inside the signature buffer is disjoint from
all scratch words touched by the loader. -/
theorem obligations (s : MachineState)
    (hbound : (siblingAddress s).toNat ≤ 5984)
    (halign : (siblingAddress s).toNat % 8 = 0) : loadSibling.res.obligs s := by
  simp only [Result.obligs, loadSibling.res, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, address_eval]
  repeat' constructor
  all_goals first
    | exact halign
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true,
          decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (intro heq; have hh := congrArg BitVec.toNat heq
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hh
       omega)

theorem execute_bounded (s : MachineState)
    (hbound : (siblingAddress s).toNat ≤ 5984)
    (halign : (siblingAddress s).toNat % 8 = 0) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + 83) (entry.toState s 6352) =
      (fun r : Execution => r.charge 83 0) <$>
        execute ShrincsMachine.verifyImage fuel
          (ShrincsForsAuthOrder.choose.res.toState (loadSibling.res.toState s)) :=
  execute_load_and_choose s (obligations s hbound halign) fuel

end ShrincsGolfCandidate.ShrincsForsAuthMemory
#print axioms ShrincsGolfCandidate.ShrincsForsAuthMemory.obligations

#print axioms ShrincsGolfCandidate.ShrincsForsAuthMemory.execute_bounded
