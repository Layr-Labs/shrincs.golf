import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestOuterBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

def initialWord (i : Fin 64) := BitVec.ofNat 32 i.val
def index (i : Fin 64) (j : Fin 6) := i.val/2^j.val
def parity (i : Fin 64) (j : Fin 6) := decide (index i j%2≠0)
theorem parity_ok (i : Fin 64) (j : Fin 6) : oddTest j (initialWord i)=parity i j := by
  revert i j;decide +kernel
theorem row_header (i : Fin 64) (j : Fin 6) :
    hd j.val+(finalIndex (exponent j (initialWord i)) ((initialWord i).signExtend 64) <<< 16) =
    raw 6 0 (index i j/2) j.val := by revert i j; decide +kernel

structure Values (j : Fin 6) (s : MachineState) (i : Fin 64) (addr : Word) (cur sib : Node129) : Prop where
  layerHeader : s.getReg .x17=hd j.val
  init : s.getWord32 0xffeb10=initialWord i
  address : s.getMem reader=addr
  low : s.getReg .x11=cur.1
  high : s.getReg .x10=cur.2.1
  bit : s.getReg .x12=topBit64 cur.2.2
  slo : s.getMem (ptr j.val-16)=sib.1
  shi : s.getMem (ptr j.val-8)=sib.2.1
  sbit : s.getMem (ptr j.val)=topBit64 sib.2.2

def picked (j : Fin 6) (s : MachineState) (odd : Bool) := (order odd).toState ((sel j).toState s)
def first (odd : Bool) (own sibling : Node129) := if odd then sibling else own
def second (odd : Bool) (own sibling : Node129) := if odd then own else sibling

theorem current (j : Fin 6) (s : MachineState) :
    let t := (sel j).toState s
    t.getReg .x11=s.getReg .x11 ∧ t.getReg .x10=s.getReg .x10 ∧ t.getReg .x12=s.getReg .x12 ∧
    t.getReg .x17=s.getReg .x17 ∧ t.getMem reader=s.getMem reader := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem components (j : Fin 6) (s : MachineState) (i : Fin 64) (addr : Word) (cur sib : Node129)
    (v : Values j s i addr cur sib) (odd : Bool) :
    PairInput .outer (picked j s odd) 6 0 (index i j/2) j.val addr (first odd cur sib) (second odd cur sib) := by
  let t:=(sel j).toState s
  obtain ⟨_,x5,x15,x8,x31,x30⟩:=selected j s
  rw [v.init] at x5 x15
  obtain ⟨x11,x10,x12,x17,ar⟩:=current j s
  have hd : t.getReg .x17+(finalIndex (t.getReg .x5) (t.getReg .x15) <<< 16)=raw 6 0 (index i j/2) j.val := by
    rw [x5,x15,x17,v.layerHeader];exact row_header i j
  cases odd with
  | false => exact ⟨hd,ar.trans v.address,x11.trans v.low,x10.trans v.high,x12.trans v.bit,x8.trans v.slo,x31.trans v.shi,x30.trans v.sbit⟩
  | true => exact ⟨hd,ar.trans v.address,x8.trans v.slo,x31.trans v.shi,x30.trans v.sbit,x11.trans v.low,x10.trans v.high,x12.trans v.bit⟩

theorem ordering (j : Fin 6) (s : MachineState) (i : Fin 64) (h : Head j s) (init : s.getWord32 0xffeb10=initialWord i) :
    let o:=parity i j
    let t:=picked j s o
    Steps Images.verifyImage s (7+orderSteps o) (7+orderSteps o) t ∧
      t.pc=0x1bb4 ∧ t.getReg .x2=sp ∧ t.getReg .x18=reader := by
  intro o t
  have pre:=select_steps j s h
  have pc:= (selected j s).1
  rw [init,parity_ok] at pc
  have tr:=pre.trans (order_steps o _ pc)
  refine ⟨tr,?_,?_,?_⟩
  · cases e:o <;> simp only [t,e,picked] <;> rfl
  · have H : ((sel j).toState s).getReg .x2=sp := by fin_cases j <;> rfl
    cases e:o <;> simp only [t,e,picked] <;> exact H
  · have H : ((sel j).toState s).getReg .x18=reader := by fin_cases j <;> rfl
    cases e:o <;> simp only [t,e,picked] <;> exact H

end ShrincsGolfCandidate.Sparse2928.VerifyForestOuter
