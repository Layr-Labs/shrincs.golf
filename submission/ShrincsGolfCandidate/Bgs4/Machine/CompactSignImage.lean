import ShrincsGolfCandidate.Bgs4.Machine.CompactSignModel
import ShrincsGolfCandidate.Bgs4.Machine.CompactBlocks
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Images CompactBlocks
set_option maxRecDepth 65000
set_option maxHeartbeats 2000000

private def machineRank (a b c d : Word) : Word :=
  let x := a >>> 19
  let ab := x + (b >>> 19)
  let abc := (ab+1) + (c >>> 18)
  let abcd := (abc+1) + (d >>> 20)
  let choose2 := (ab*(ab+1)) >>> 1
  let choose3 := rv64_divu ((abc*(abc+1))*(abc+0xffffffffffffffff)) 6
  let choose4 := rv64_divu (((abcd*(abcd+1))*(abcd+0xffffffffffffffff))*(abcd+0xfffffffffffffffe)) 24
  ((x+choose2)+choose3)+choose4

private theorem two_at (v : Word) : two (v+1)=(v*(v+1)) >>> 1 := by
  unfold two
  rw [BitVec.add_assoc v 1 _,show (1:Word)+0xffffffffffffffff=0 by decide,(show v+(0:Word)=v from BitVec.add_zero v)]

private theorem three_at (v : Word) : three (v+1)=rv64_divu ((v*(v+1))*(v+0xffffffffffffffff)) 6 := by
  unfold three
  rw [BitVec.add_assoc v 1 _,show (1:Word)+0xffffffffffffffff=0 by decide,(show v+(0:Word)=v from BitVec.add_zero v),
    BitVec.add_assoc v 1 _,show (1:Word)+0xfffffffffffffffe=0xffffffffffffffff by decide]

private theorem four_at (v : Word) : four (v+1)=rv64_divu (((v*(v+1))*(v+0xffffffffffffffff))*(v+0xfffffffffffffffe)) 24 := by
  unfold four
  rw [BitVec.add_assoc v 1 _,show (1:Word)+0xffffffffffffffff=0 by decide,(show v+(0:Word)=v from BitVec.add_zero v),
    BitVec.add_assoc v 1 _,show (1:Word)+0xfffffffffffffffe=0xffffffffffffffff by decide,
    BitVec.add_assoc v 1 _,show (1:Word)+0xfffffffffffffffd=0xfffffffffffffffe by decide]

private theorem machineRank_eq (a b c d : Word) : machineRank a b c d=rank a b c d := by
  dsimp only [rank,machineRank]
  rw [two_at,three_at,four_at]
  <;> rfl

private theorem write_raw (s : MachineState) (p : Word) :
    let a := s.getMem 4952
    let b := s.getMem 4960
    let c := s.getMem 4968
    let d := s.getMem 4976
    let lo := low (s.getMem 4944) a b c
    let hi := high c d (machineRank a b c d)
    (sg.res.toState s).getMem p =
      if p=3072 then hi >>> 8 else if p=3064 then (lo >>> 8) ||| (hi <<< 56)
      else if p=3056 then ((s.getMem 3056 <<< 8) >>> 8) ||| (lo <<< 56) else s.getMem p := by
  rfl

theorem write_words (s : MachineState) (p : Word) :
    let a := s.getMem 4952
    let b := s.getMem 4960
    let c := s.getMem 4968
    let d := s.getMem 4976
    let lo := low (s.getMem 4944) a b c
    let hi := high c d (rank a b c d)
    (sg.res.toState s).getMem p =
      if p=3072 then hi >>> 8 else if p=3064 then (lo >>> 8) ||| (hi <<< 56)
      else if p=3056 then ((s.getMem 3056 <<< 8) >>> 8) ||| (lo <<< 56) else s.getMem p := by
  exact (write_raw s p).trans (by rw [machineRank_eq])

theorem run (s : MachineState) (hp : s.pc=0x224c) : Steps signImage s 76 100 (sg.res.toState s) :=
  sg_steps s hp (by simp [sg.res,Oblig.holds,Addr.eval])

theorem end_pc (s : MachineState) : (sg.res.toState s).pc=0x13c8 := rfl
end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
#print axioms ShrincsGolfCandidate.Bgs4.Machine.CompactSign.write_words
