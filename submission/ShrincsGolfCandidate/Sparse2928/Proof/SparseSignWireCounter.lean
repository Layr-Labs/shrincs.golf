import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireHigh
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireState
namespace ShrincsGolfCandidate.Sparse2928.SignWireCounter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireBit (W)
set_option maxRecDepth 24000
set_option maxHeartbeats 1700000
def width (p : Fin 5) : Nat := ![25,23,23,23,22] p
def atBit (p : Fin 5) : Nat := ![23306,23331,23354,23377,23400] p
def addr (p : Fin 5) := 0x2cb8+0x50*p.val
def pcAt (p : Fin 5) (k : Nat) := W (if k=width p then addr p+68 else addr p)
def setup (p : Fin 5) (k : Nat) :=
  pin (pin (pin (pin SymState.init .x8 (W SignWireBit.origin)) .x10 (W (atBit p+k))) .x12 (W k)) .x13 (W (width p))
def idx (p : Fin 5) := (addr p-0x1000)/4
def block (p : Fin 5) (k : Nat) := symRunAux {} (Images.signCode.drop (idx p)) (W (addr p)) 17 (setup p k)
def fromReg (k : Nat) : E := .bin .srl (.reg .x11) (.c (W k))
def changes (p : Fin 5) (k : Nat) : SymMem := [(⟨none,SignWireBit.addr (atBit p+k)⟩,SignWireBit.expr (atBit p+k) (fromReg k))]
def preserved : List Reg := [.x1,.x2,.x8,.x9,.x11,.x13,.x18]
def expected (p : Fin 5) (k : Nat) (r : Result) := E.beq r.pc (.c (pcAt p (k+1))) &&
    SignWireHigh.sameMem r.st.mem (changes p k) && r.st.obl.isEmpty && decide (r.steps=17 ∧ r.cycles=17) &&
    E.beq (r.st.regs.get .x10) (.c (W (atBit p+(k+1)))) && E.beq (r.st.regs.get .x12) (.c (W (k+1))) &&
    preserved.all (fun q=>E.beq (r.st.regs.get q) ((setup p k).regs.get q))
def passes (p : Fin 5) (k : Nat) := (block p k).any (expected p k)

theorem checked (p : Fin 5) (i : Fin (width p)) : passes p i.val=true := by
  revert i;fin_cases p <;> decide +kernel
structure Cursor (s : MachineState) (p : Fin 5) (k : Nat) : Prop where
  pc : s.pc=pcAt p k
  out : s.getReg .x8=W SignWireBit.origin
  index : s.getReg .x12=W k
  bits : s.getReg .x10=W (atBit p+k)
  limit : s.getReg .x13=W (width p)

private theorem pcIndex : ∀ p : Fin 5,(W (addr p)).toNat=4096+4*idx p := by decide +kernel

theorem run (s : MachineState) (p : Fin 5) (i : Fin (width p)) (cur : Cursor s p i.val) :
    ∃ t, Steps Images.signImage s 17 17 t ∧ Cursor t p (i.val+1) ∧
      (∀ r,r∈preserved→t.getReg r=s.getReg r) ∧
      t.mem=SignWireBit.ram s.mem (atBit p+i.val) ((fromReg i.val).eval s) := by
  obtain ⟨r,hr,ok⟩:=(Option.any_eq_true _ _).mp (checked p i)
  simp only [expected,Bool.and_eq_true_iff,decide_eq_true_eq,List.isEmpty_iff,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨pc,mem⟩,obl⟩,⟨price,cost⟩⟩,bit⟩,ix⟩,regs⟩:=ok
  have loc:=codeAt_drop Images.signImage (W (addr p)) (idx p) (pcIndex p) (by decide)
  have valid:r.obligs s:=by rw [Result.obligs,obl];trivial
  have ep:s.pc=W (addr p) := cur.pc.trans (congrArg W (if_neg (Nat.ne_of_lt i.isLt)))
  have en:=pin_entry (pin_entry (pin_entry (pin_entry (init_entry s ep) cur.out) cur.bits) cur.index) cur.limit
  have path:=block_steps hr loc valid en
  have frame (q : Reg) (hq:q∈preserved) : (r.toState s).getReg q=s.getReg q := by
    rw [Result.toState_getReg,E.beq_eq (regs q hq)]
    cases q <;> first | rfl | exact cur.out.symm | exact cur.limit.symm | exact False.elim (absurd hq (by unfold preserved;decide))
  refine ⟨r.toState s,path.of_eq price cost,⟨?_,(frame _ (by decide)).trans cur.out,?_,?_,(frame _ (by decide)).trans cur.limit⟩,frame,?_⟩
  · change r.pc.eval s=_;rw [E.beq_eq pc];rfl
  · change (r.st.regs.get .x12).eval s=_;rw [E.beq_eq ix];rfl
  · change (r.st.regs.get .x10).eval s=_;rw [E.beq_eq bit];rfl
  · funext a;change memEval s r.st.mem a=_
    rw [SignWireHigh.sameMem_eq mem]
    change (if a=SignWireBit.addr _ then _ else _)=_
    unfold SignWireBit.ram
    split
    next eq=>rw [SignWireBit.eval,eq];rfl
    next =>rfl
end ShrincsGolfCandidate.Sparse2928.SignWireCounter
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireCounter.run
