import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardReduce
namespace ShrincsGolfCandidate.Sparse2928.SignGuardInner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb SignGuardData
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
def digitsCap (row:Fin 11) (digits:Fin 4→Fin 12):Prop := ∀ l:Fin 4,l.val≤SignGuardRoute.upper row→(digits l).val≤(SignGuardRoute.cap row l).val
def level (row:Fin 11):Fin 4:=SignGuardReduce.lev (SignGuardRoute.upper row)
def start (s:MachineState):MachineState:=s.setReg .x1 0xffe178
def cost (row:Fin 11):Nat:=SignGuardReduce.count row (SignGuardRoute.upper row+1)
def result (ans:Tape) (off:Nat) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12) (addr own choose:Word) (old:Nat→Node129):=
  SignGuardReduce.model ans row edge digits addr own choose (SignGuardRoute.upper row+1) off old
structure Input (s:MachineState) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (old:Nat→Node129):Prop where
  pc:s.pc=0x1cd0
  cfg:Common (start s) row edge digits addr own chosen
  tag:s.getMem 0xffaa08=VerifyForestPairs.raw 5 row.val 0 (SignGuardRoute.upper row)
  saved:s.getMem 0xffaa18=0xffe178
  nodes (j:Nat):j<2^(VerifyForestRows.depth row.val)→SignGuardParents.atNode s j (old j)
private theorem top (row:Fin 11):(level row).val=SignGuardRoute.upper row:=by revert row;decide +kernel
private theorem width (row:Fin 11):(SignGuardRoute.n (level row)).val=2^(VerifyForestRows.depth row.val):=by revert row;decide +kernel
theorem cost_concrete (row:Fin 11):cost row=(if row.val=10 then 105 else 195):=by
  revert row;decide +kernel
theorem run (ans:Tape) (off:Nat) (s:MachineState) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (old:Nat→Node129) (caps:digitsCap row digits) (v:Input s row edge digits addr own chosen old):
    ∃ t k c,Trace Images.signImage ans off s k c (cost row) (cost row) t ∧ k≤24004 ∧ c≤120004 ∧
      SignGuardReduce.Complete (start s) t row edge digits addr own chosen (result ans off row edge digits addr own chosen old):=by
  have cfg:=v.cfg
  have lev:=top row
  have init:=SignGuardAdvance.openRow s row (level row) v.pc cfg.stack
    (lev▸v.tag) (lev▸cfg.high) v.saved
  obtain ⟨u,first,pc,x1,tag,l,regs,mem⟩:=init
  have quiet:SignGuardData.quiet (start s) u:=by
    refine ⟨?_,fun a _ _=>congrFun mem a⟩
    intro r hr
    cases r <;> first | cases (show false=true from hr) | exact x1 | exact regs _ (by decide) (by decide) (by decide)
  have base:SignGuardLevel.Input u row (level row) edge digits addr own chosen old:=⟨pc,tag,l,cfg.transport quiet,
    fun j hj z=>(congrFun mem _).trans (v.nodes j (by rwa [width] at hj) z)⟩
  have small:SignGuardRoute.upper row<4:=(by decide +kernel:∀ r:Fin 11,SignGuardRoute.upper r<4) row
  obtain ⟨t,k,c,tr,kb,cb,finish⟩:=SignGuardReduce.run ans row edge digits addr own chosen caps (SignGuardRoute.upper row)
    small (Nat.le_refl _) off u old base
  refine ⟨t,_,_,Trace.ordinary first tr,by omega,by omega,⟨finish.pc,finish.cfg,finish.root,?_,?_,?_⟩⟩
  · intro i z
    have e:=finish.openings i z
    change t.getMem (lane i z)=(match (result ans off row edge digits addr own chosen old).values i with | none=>u.getMem (lane i z) | some v=>which v z) at e
    rw [e]
    cases (result ans off row edge digits addr own chosen old).values i
    · exact congrFun mem _
    · rfl
  · intro r h;exact (finish.regs r h).trans (quiet.1 r h)
  · intro a ha nh;exact (finish.mem a ha nh).trans (congrFun mem a)
end ShrincsGolfCandidate.Sparse2928.SignGuardInner
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardInner.run
