import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyPadding
namespace ShrincsGolfCandidate.Sparse2928.VerifyWirePayload
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests
set_option maxHeartbeats 700000
set_option maxRecDepth 14000

def base : E := .bin .sub (.reg .x15) (.c 15)
def ptr : E := .bin .add base (.c 15)
def start : SymState := {SymState.init with regs:=RegFile.init.set .x15 ptr}
shrincs_block payload := pathRun {} Images.verifyImage 0x24c4 47 0x2408 start
def addr (i : Fin 180) : Word := BitVec.ofNat 64 (96+16*i.val)
def slot (i : Fin 180) : Word := BitVec.ofNat 64 (0xffecc8+24*i.val)

theorem entry (s : MachineState) (pc : s.pc=0x2408) : start.toState s 0x2408=s := by
  change ({SymState.init with regs := SymState.init.regs.set .x15 ptr} : SymState).toState s 0x2408=s
  rw [← SymState.toState_setReg,init_entry s pc]
  apply setReg_eq_self
  change s.getReg .x15=s.getReg .x15-15+15
  simp

theorem valid (s : MachineState) (i : Fin 180)
    (src : s.getReg .x15=addr i+15) (dest : s.getReg .x14=slot i+16) : payload.res.obligs s := by
  simp only [Result.obligs,payload.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,src,dest]
  clear src dest s
  revert i
  decide +kernel

private def b (w : Word) (i : Nat) := LoadKind.bu.fromWord w i
private def low (w : Word) : Word :=
  (((((b w 7 <<< 16 ||| b w 6 <<< 8 ||| b w 5) <<< 16 ||| (b w 4 <<< 8 ||| b w 3))
     <<< 16 ||| (b w 2 <<< 8 ||| b w 1)) <<< 8) ||| b w 0)
private theorem low_id (w : Word) : low w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have which : (0 ≤ i ∧ i<8) ∨ (8 ≤ i ∧ i<16) ∨ (16 ≤ i ∧ i<24) ∨ (24 ≤ i ∧ i<32) ∨ (32 ≤ i ∧ i<40) ∨ (40 ≤ i ∧ i<48) ∨ (48 ≤ i ∧ i<56) ∨ (56 ≤ i ∧ i<64) := by omega
  rcases which with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
  all_goals simp (disch:=omega) only [low,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)


private def atReg (r : Reg) (k : Word) : Addr := ⟨some (.reg r),k⟩
theorem low_word (s : MachineState) :
    (payload.res.toState s).getMem (s.getReg .x14+(-16)) = s.getMem (s.getReg .x15-15) := by
  have e:=Result.toState_getMem_of_read payload.res s (cfg:={}) (k:=atReg .x14 (-16)) rfl trivial
  exact e.trans (low_id _)
theorem high_word (s : MachineState) :
    (payload.res.toState s).getMem (s.getReg .x14+(-8)) = s.getMem (s.getReg .x15-15+8) := by
  have e:=Result.toState_getMem_of_read payload.res s (cfg:={}) (k:=atReg .x14 (-8)) rfl trivial
  exact e.trans (low_id _)
theorem top_word (s : MachineState) :
    (payload.res.toState s).getMem (s.getReg .x14+0)=s.getReg .x30 := by
  exact Result.toState_getMem_of_read payload.res s (cfg:={}) (k:=atReg .x14 0) rfl trivial


theorem frame (s : MachineState) (a : Word) (zero : a≠s.getReg .x14+(-16))
    (one : a≠s.getReg .x14+(-8)) (two : a≠s.getReg .x14+0) :
    (payload.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro z hz
  simp only [payload.res,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact two
  · exact one
  · exact zero

def keep (r : Reg) : Bool :=
  match r with | .x19 | .x20 | .x21 | .x22 | .x31 => false | _ => true

theorem regs (s : MachineState) (r : Reg) (k : keep r) : (payload.res.toState s).getReg r=s.getReg r := by
  cases r
  case x15 => change s.getReg .x15-15+15=s.getReg .x15;simp
  all_goals first | rfl | cases (show false=true from k)

structure Output (s t : MachineState) (i : Fin 180) : Prop where
  pc : t.pc=0x24c4
  low : t.getMem (slot i)=s.getMem (addr i)
  high : t.getMem (slot i+8)=s.getMem (addr i+8)
  top : t.getMem (slot i+16)=s.getReg .x30
  regs (r : Reg) (preserved : keep r) : t.getReg r=s.getReg r
  other (a : Word) (h₀ : a≠slot i) (h₁ : a≠slot i+8) (h₂ : a≠slot i+16) : t.getMem a=s.getMem a

theorem run (s : MachineState) (i : Fin 180) (pc : s.pc=0x2408)
    (src : s.getReg .x15=addr i+15) (dst : s.getReg .x14=slot i+16) :
    Steps Images.verifyImage s payload.res.steps payload.res.cycles (payload.res.toState s) ∧ Output s (payload.res.toState s) i := by
  have d0 : s.getReg .x14+(-16)=slot i := by simp [dst,BitVec.add_assoc]
  have d1 : s.getReg .x14+(-8)=slot i+8 := by rw [dst,BitVec.add_assoc];rfl
  have d2 : s.getReg .x14+0=slot i+16 := by simp [dst]
  have s0 : s.getReg .x15-15=addr i := by simp [src]
  refine ⟨path_steps payload (valid s i src dst) (entry s pc),rfl,?_,?_,?_,regs s,?_⟩
  · simpa only [d0,s0] using low_word s
  · simpa only [d1,s0] using high_word s
  · simpa only [d2] using top_word s
  · intro a h₀ h₁ h₂;apply frame <;> simpa only [d0,d1,d2]

end ShrincsGolfCandidate.Sparse2928.VerifyWirePayload
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWirePayload.run
