import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivWord
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord VerifyDecodeDivBlocks
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

structure Lanes where
  w5 : Word
  w4 : Word
  w3 : Word
  w2 : Word
  w1 : Word
  w0 : Word

def lane (x : Word) := x.toNat % B
def input (s : MachineState) : Lanes := ⟨s.getReg .x18,s.getReg .x15,s.getReg .x17,s.getReg .x14,s.getReg .x16,s.getReg .x13⟩
def output (s : MachineState) : Lanes := ⟨s.getReg .x31,s.getReg .x15,s.getReg .x17,s.getReg .x14,s.getReg .x16,s.getReg .x13⟩
def num (u : Lanes) : Nat := (((((lane u.w5*B+lane u.w4)*B+lane u.w3)*B+lane u.w2)*B+lane u.w1)*B+lane u.w0)

def model (d : Word) (u : Lanes) : Lanes × Word :=
  let q5 := firstQ u.w5 d
  let r5 := firstR u.w5 d
  let q4 := qstep r5 u.w4 d
  let r4 := rstep r5 u.w4 d
  let q3 := qstep r4 u.w3 d
  let r3 := rstep r4 u.w3 d
  let q2 := qstep r3 u.w2 d
  let r2 := rstep r3 u.w2 d
  let q1 := qstep r2 u.w1 d
  let r1 := rstep r2 u.w1 d
  let q0 := qstep r1 u.w0 d
  let r0 := rstep r1 u.w0 d
  (⟨q5,q4,q3,q2,q1,q0⟩,r0)

private theorem combined (p a d : Nat) (positive : 0<d) :
    (p*B+a)/d=p/d*B+(p%d*B+a)/d ∧ (p*B+a)%d=(p%d*B+a)%d := by
  have e : p*B+a=(p%d*B+a)+d*(p/d*B) := by
    calc p*B+a=(p%d + d*(p/d))*B+a := congrArg (fun n => n*B+a) (Nat.mod_add_div p d).symm
         _=_ := by ring
  rw [e,Nat.add_mul_div_left _ _ positive,Nat.add_mul_mod_self_left,Nat.add_comm]
  exact ⟨rfl,rfl⟩

theorem numbers (u : Lanes) (d : Nat) (lo : 2≤d) (hi : d<2^31) :
    num (model (W d) u).1=num u/d ∧ (model (W d) u).2=W (num u%d) := by
  have hd : 0<d := by omega
  let p5:=lane u.w5
  obtain ⟨q5,r5,h5⟩:=first d u.w5 lo hi
  let p4 := p5*B+lane u.w4
  have ⟨quot4,rem4⟩:=combined p5 (lane u.w4) d hd
  obtain ⟨q4,r4,h4⟩:=VerifyDecodeDivWord.lane (p5%d) d u.w4 (Nat.mod_lt _ hd) hi
  let p3 := p4*B+lane u.w3
  have ⟨quot3,rem3⟩:=combined p4 (lane u.w3) d hd
  obtain ⟨q3,r3,h3⟩:=VerifyDecodeDivWord.lane (p4%d) d u.w3 (Nat.mod_lt _ hd) hi
  let p2 := p3*B+lane u.w2
  have ⟨quot2,rem2⟩:=combined p3 (lane u.w2) d hd
  obtain ⟨q2,r2,h2⟩:=VerifyDecodeDivWord.lane (p3%d) d u.w2 (Nat.mod_lt _ hd) hi
  let p1 := p2*B+lane u.w1
  have ⟨quot1,rem1⟩:=combined p2 (lane u.w1) d hd
  obtain ⟨q1,r1,h1⟩:=VerifyDecodeDivWord.lane (p2%d) d u.w1 (Nat.mod_lt _ hd) hi
  let p0 := p1*B+lane u.w0
  have ⟨quot0,rem0⟩:=combined p1 (lane u.w0) d hd
  obtain ⟨q0,r0,h0⟩:=VerifyDecodeDivWord.lane (p1%d) d u.w0 (Nat.mod_lt _ hd) hi
  change firstQ u.w5 (W d)=W (p5/d) at q5
  change firstR u.w5 (W d)=W (p5%d) at r5
  change qstep (W (p5%d)) u.w4 (W d)=W ((p5%d*B+lane u.w4)/d) at q4
  change rstep (W (p5%d)) u.w4 (W d)=W ((p5%d*B+lane u.w4)%d) at r4
  rw [←rem4] at r4
  change _ = W (p4%d) at r4
  change qstep (W (p4%d)) u.w3 (W d)=W ((p4%d*B+lane u.w3)/d) at q3
  change rstep (W (p4%d)) u.w3 (W d)=W ((p4%d*B+lane u.w3)%d) at r3
  rw [←rem3] at r3
  change _ = W (p3%d) at r3
  change qstep (W (p3%d)) u.w2 (W d)=W ((p3%d*B+lane u.w2)/d) at q2
  change rstep (W (p3%d)) u.w2 (W d)=W ((p3%d*B+lane u.w2)%d) at r2
  rw [←rem2] at r2
  change _ = W (p2%d) at r2
  change qstep (W (p2%d)) u.w1 (W d)=W ((p2%d*B+lane u.w1)/d) at q1
  change rstep (W (p2%d)) u.w1 (W d)=W ((p2%d*B+lane u.w1)%d) at r1
  rw [←rem1] at r1
  change _ = W (p1%d) at r1
  change qstep (W (p1%d)) u.w0 (W d)=W ((p1%d*B+lane u.w0)/d) at q0
  change rstep (W (p1%d)) u.w0 (W d)=W ((p1%d*B+lane u.w0)%d) at r0
  rw [←rem0] at r0
  change _ = W (p0%d) at r0
  change p5/d<B at h5
  change (p5%d*B+lane u.w4)/d<B at h4
  change p4/d=p5/d*B+(p5%d*B+lane u.w4)/d at quot4
  change (p4%d*B+lane u.w3)/d<B at h3
  change p3/d=p4/d*B+(p4%d*B+lane u.w3)/d at quot3
  change (p3%d*B+lane u.w2)/d<B at h2
  change p2/d=p3/d*B+(p3%d*B+lane u.w2)/d at quot2
  change (p2%d*B+lane u.w1)/d<B at h1
  change p1/d=p2/d*B+(p2%d*B+lane u.w1)/d at quot1
  change (p1%d*B+lane u.w0)/d<B at h0
  change p0/d=p1/d*B+(p1%d*B+lane u.w0)/d at quot0
  have small (a : Nat) (ha : a<B) : lane (W a)=a := by
    unfold lane
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (ha.trans (by decide : B<2^64)),Nat.mod_eq_of_lt ha]
  unfold model
  dsimp only
  simp only [q5,r5,q4,r4,q3,r3,q2,r2,q1,r1,q0,r0]
  constructor
  · change (((((lane (W (p5/d))*B+lane (W ((p5%d*B+lane u.w4)/d)))*B+lane (W ((p4%d*B+lane u.w3)/d)))*B+lane (W ((p3%d*B+lane u.w2)/d)))*B+lane (W ((p2%d*B+lane u.w1)/d)))*B+lane (W ((p1%d*B+lane u.w0)/d)))=p0/d
    rw [small _ h5,small _ h4,small _ h3,small _ h2,small _ h1,small _ h0]
    rw [←quot4,←quot3,←quot2,←quot1,←quot0]
  · rfl

private def joinM (mask r x : Word) : Word := (r <<< 32) ||| (x &&& mask)
private def qstepM (mask r x d : Word) : Word := rv64_divu (joinM mask r x) d
private def rstepM (mask r x d : Word) : Word := (((joinM mask r x).truncate 32) - (qstepM mask r x d*d).truncate 32).signExtend 64
private def nativeModel (mask d : Word) (u : Lanes) : Lanes × Word :=
  let q5 := firstQ u.w5 d
  let r5 := firstR u.w5 d
  let q4 := qstepM mask r5 u.w4 d
  let r4 := rstepM mask r5 u.w4 d
  let q3 := qstepM mask r4 u.w3 d
  let r3 := rstepM mask r4 u.w3 d
  let q2 := qstepM mask r3 u.w2 d
  let r2 := rstepM mask r3 u.w2 d
  let q1 := qstepM mask r2 u.w1 d
  let r1 := rstepM mask r2 u.w1 d
  let q0 := qstepM mask r1 u.w0 d
  let r0 := rstepM mask r1 u.w0 d
  (⟨q5,q4,q3,q2,q1,q0⟩,r0)


private theorem native (s : MachineState) :
    (output (divide.res.toState s),(divide.res.toState s).getReg .x9) =
    nativeModel (s.getReg .x12) (s.getReg .x9) (input s) := rfl

theorem actual (s : MachineState) (mask : s.getReg .x12=0xffffffff) :
    (output (divide.res.toState s),(divide.res.toState s).getReg .x9) =
    model (s.getReg .x9) (input s) := by rw [native,mask];rfl

theorem run (s : MachineState) (d : Nat) (pc : s.pc=0x12dc) (den : s.getReg .x9=W d)
    (lo : 2≤d) (hi : d<2^31) (mask : s.getReg .x12=0xffffffff) :
    let t:=divide.res.toState s
    Steps Images.verifyImage s divide.res.steps divide.res.cycles t ∧ t.pc=0x1368 ∧
      num (output t)=num (input s)/d ∧ t.getReg .x9=W (num (input s)%d) ∧ t.mem=s.mem := by
  intro t
  have e:=actual s mask
  rw [den] at e
  obtain ⟨q,r⟩:=numbers (input s) d lo hi
  exact ⟨divide_steps s pc,rfl,(congrArg (fun p:Lanes×Word => num p.1) e).trans q,
    (congrArg Prod.snd e).trans r,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivide
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeDivide.run
