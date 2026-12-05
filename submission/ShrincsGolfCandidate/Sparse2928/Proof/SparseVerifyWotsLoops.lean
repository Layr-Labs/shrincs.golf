import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsBodies
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsLoops
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWotsBodies VerifyWotsDigitStep
set_option maxRecDepth 14000
set_option maxHeartbeats 800000

def digits (d z : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => z%d :: digits d (z/d) n

def writeDigits (m : Word→Word) (j : Nat) : List Nat→Word→Word
  | [] => m
  | x::xs => writeDigits (write m j x) (j+1) xs

structure Fixed (mode : Bool) (s : MachineState) (d stop : Nat) : Prop where
  radix : s.getReg .x10=W d
  base : s.getReg .x16=0xffea88
  endReg : if mode then s.getReg .x12=W stop else s.getReg .x17=slot stop

def posReg (mode : Bool) (s : MachineState) (j : Nat) : Prop :=
  if mode then s.getReg .x13=W j else s.getReg .x5=slot j

def keeps (mode : Bool) (r : Reg) : Prop :=
  if mode then r∉[Reg.x5,.x11,.x13,.x15,.x17] else r∉[Reg.x5,.x6,.x7,.x11,.x15]

def bodyPc (mode : Bool) : Word := if mode then 0x1668 else 0x15c0
def exitPc (mode : Bool) : Word := if mode then 0x1694 else 0x15e0
def kStep (mode : Bool) : Nat := if mode then 11 else 8
def cStep (mode : Bool) : Nat := if mode then 17 else 14

theorem step (mode : Bool) (s : MachineState) (j : Fin 24) (stop : Fin 25) (d z total : Nat)
    (pc : s.pc=bodyPc mode) (p:posReg mode s j.val) (f:Fixed mode s d stop.val)
    (num:s.getReg .x15=W z) (sum:s.getReg .x11=W total)
    (dz:0<d) (dr:d<2^31) (zr:z<2^64) (room:total+z%d<2^31) :
    ∃ t, Steps Images.verifyImage s (kStep mode) (cStep mode) t ∧
      t.pc=(if j.val+1=stop.val then exitPc mode else bodyPc mode) ∧
      posReg mode t (j.val+1) ∧ Fixed mode t d stop.val ∧
      t.getReg .x15=W (z/d) ∧ t.getReg .x11=W (total+z%d) ∧
      t.mem=write s.mem j.val (z%d) ∧ (mode=true → t.getReg .x17=t.getReg .x15) ∧ ∀ r,keeps mode r → t.getReg r=s.getReg r := by
  cases mode
  · obtain ⟨addr,q,v,pos,mem⟩:=valueLow s j z d total num f.radix sum dz dr zr room p
    exact ⟨afterLow s, stepsLow s pc (addr ▸ validSlot j),nextLow s j stop p f.endReg,pos,
      ⟨(frameLow s .x10 (by decide)).trans f.radix,(frameLow s .x16 (by decide)).trans f.base,
        (frameLow s .x17 (by decide)).trans f.endReg⟩,q,v,mem,fun h => Bool.noConfusion h,frameLow s⟩
  · obtain ⟨addr,q,v,pos,mem⟩:=valueHigh s j z d total num f.radix sum dz dr zr room p f.base
    exact ⟨afterHigh s, stepsHigh s pc (addr ▸ validSlot j),nextHigh s j stop p f.endReg,pos,
      ⟨(frameHigh s .x10 (by decide)).trans f.radix,(frameHigh s .x16 (by decide)).trans f.base,
        (frameHigh s .x12 (by decide)).trans f.endReg⟩,q,v,mem,fun _ => rfl,frameHigh s⟩


theorem decode (mode : Bool) (fuel : Nat) (s : MachineState) (j : Nat) (stop : Fin 25)
    (d z total : Nat) (pc : s.pc=bodyPc mode) (p:posReg mode s j) (f:Fixed mode s d stop.val)
    (num:s.getReg .x15=W z) (sum:s.getReg .x11=W total)
    (dz:0<d) (dr:d<2^31) (zr:z<2^64) (room:total+fuel*d<2^31)
    (len:j+fuel=stop.val) (nonempty:0<fuel) :
    ∃ t, Steps Images.verifyImage s (kStep mode*fuel) (cStep mode*fuel) t ∧
      t.pc=exitPc mode ∧ posReg mode t stop.val ∧ Fixed mode t d stop.val ∧
      t.getReg .x15=W (z/(d^fuel)) ∧ t.getReg .x11=W (total+(digits d z fuel).sum) ∧
      t.mem=writeDigits s.mem j (digits d z fuel) ∧ (mode=true → t.getReg .x17=t.getReg .x15) ∧ ∀ r,keeps mode r → t.getReg r=s.getReg r := by
  induction fuel generalizing j z total s with
  | zero => omega
  | succ k ih =>
    let jj : Fin 24 := ⟨j,by omega⟩
    have rd : z%d<d := Nat.mod_lt _ dz
    rw [Nat.succ_mul] at room
    obtain ⟨t,path,stopPc,pos,fix,nextZ,nextSum,mem,dup,frame⟩:=step mode s jj stop d z total pc p f num sum dz dr zr (by omega)
    change t.pc=(if j+1=stop.val then _ else _) at stopPc
    cases k with
    | zero =>
      have e : j+1=stop.val := by omega
      rw [if_pos e] at stopPc
      refine ⟨t,?_,stopPc,e ▸ pos,fix,?_,?_,mem,dup,frame⟩
      · simpa using path
      · simpa using nextZ
      · simpa [digits] using nextSum
    | succ k =>
      rw [if_neg (by omega)] at stopPc
      have zr' : z/d<2^64 := (Nat.div_le_self _ _).trans_lt zr
      obtain ⟨u,rec,done,upos,uf,uz,us,um,udup,ur⟩:=ih t (j+1) (z/d) (total+z%d) stopPc pos fix nextZ nextSum zr'
        (by omega) (by omega) (by omega)
      have joined:=path.trans rec
      rw [mem] at um
      refine ⟨u,?_,done,upos,uf,?_,?_,um,udup,fun r h => (ur r h).trans (frame r h)⟩
      · simpa [Nat.mul_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using joined
      · simpa [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm] using uz
      · simpa [digits,Nat.add_assoc] using us

end ShrincsGolfCandidate.Sparse2928.VerifyWotsLoops
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsLoops.decode
