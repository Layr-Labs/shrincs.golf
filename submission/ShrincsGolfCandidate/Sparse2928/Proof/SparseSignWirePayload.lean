import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireBytes
import ShrincsGolfCandidate.Sparse2928.Proof.SparseWireOffsets
namespace ShrincsGolfCandidate.Sparse2928.SignWirePayload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
abbrev W (n : Nat) : Word := BitVec.ofNat 64 n
def src (i : Fin 180) := W (0xffe178+24*i.val)
def dst (i : Fin 180) := W (0xfff280+16*i.val)
def lowAddr : E := .bin .sub (.reg .x14) (.c 15)
def adjusted : E := .bin .add lowAddr (.c 15)
def start : SymState := {SymState.init with regs:=RegFile.init.set .x14 adjusted}
shrincs_block storePair := pathRun {noAlias:=true} Images.signImage 0x2bdc 32 0x2b5c start

theorem entry (s : MachineState) (pc : s.pc=0x2b5c) : start.toState s 0x2b5c=s := by
  change ({SymState.init with regs := SymState.init.regs.set .x14 adjusted} : SymState).toState s 0x2b5c=s
  rw [← SymState.toState_setReg,init_entry s pc]
  apply setReg_eq_self
  change s.getReg .x14=s.getReg .x14-15+15
  simp

theorem valid (s : MachineState) (i : Fin 180) (hs:s.getReg .x13=src i+16) (hd:s.getReg .x14=dst i+15) :
    storePair.res.obligs s := by
  simp only [Result.obligs,storePair.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hs,hd]
  clear s hs hd;revert i;decide +kernel

def lowExpr (x old : Word) : Word := (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge old 1 (BinOp.eval .srl x 8)) 2 (BinOp.eval .srl x 16)) 3 (BinOp.eval .srl x 24)) 4 (BinOp.eval .srl x 32)) 5 (BinOp.eval .srl x 40)) 6 (BinOp.eval .srl x 48)) 0 x) 7 (BinOp.eval .srl x 56))
private theorem low_id (x old : Word) : lowExpr x old = x := by
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  interval_cases k <;> simp [lowExpr,BinOp.eval,StoreKind.merge,replaceByte,BitVec.truncate,BitVec.zeroExtend]

def highExpr (x old : Word) : Word := (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge (StoreKind.b.merge old 0 x) 1 (BinOp.eval .srl x 8)) 2 (BinOp.eval .srl x 16)) 3 (BinOp.eval .srl x 24)) 4 (BinOp.eval .srl x 32)) 5 (BinOp.eval .srl x 40)) 6 (BinOp.eval .srl x 48)) 7 (BinOp.eval .srl x 56))
private theorem high_id (x old : Word) : highExpr x old = x := by
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  interval_cases k <;> simp [highExpr,BinOp.eval,StoreKind.merge,replaceByte,BitVec.truncate,BitVec.zeroExtend]


def held (r : Reg) : Bool := match r with | .x29 | .x30 => false | _=>true
def atLow (k : Word) : Addr := ⟨some lowAddr,k⟩
theorem words (s : MachineState) :
    (storePair.res.toState s).getMem (s.getReg .x14-15)=s.getMem (s.getReg .x13+(-16)) ∧
    (storePair.res.toState s).getMem (s.getReg .x14-15+8)=s.getMem (s.getReg .x13+(-8)) := by
  have lo:=Result.toState_getMem_of_read storePair.res s (cfg:={}) (k:=atLow 0) rfl trivial
  have hi:=Result.toState_getMem_of_read storePair.res s (cfg:={}) (k:=atLow 8) rfl trivial
  have low := lo.trans (low_id _ _)
  have e : (atLow 0).eval s=s.getReg .x14-15 := by change _+0#64=_;exact BitVec.add_zero _
  rw [e] at low
  exact ⟨low,hi.trans (high_id _ _)⟩
theorem frame (s : MachineState) (a : Word) (lo:a≠s.getReg .x14-15) (hi:a≠s.getReg .x14-15+8) :
    (storePair.res.toState s).getMem a = s.getMem a := by
  apply Result.toState_getMem_frame
  intro x h
  simp only [storePair.res,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact hi
  · change a≠(s.getReg .x14-15)+0#64
    simpa only [BitVec.add_zero] using lo
theorem regs (s : MachineState) (r : Reg) (hr : held r) : (storePair.res.toState s).getReg r=s.getReg r := by
  cases r
  case x14 => change s.getReg .x14-15+15=s.getReg .x14;simp
  all_goals first | rfl | cases (show false=true from hr)
end ShrincsGolfCandidate.Sparse2928.SignWirePayload
#print axioms ShrincsGolfCandidate.Sparse2928.SignWirePayload.words
