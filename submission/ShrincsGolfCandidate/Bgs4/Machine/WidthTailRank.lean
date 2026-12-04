import ShrincsGolfCandidate.Bgs4.Machine.WidthTailCode
import ShrincsGolfCandidate.Bgs4.WidthCounter
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
def pairTerm (x : Word) := (x*(x+1)) >>> 1
def tripleTerm (x : Word) := rv64_divu (((x+1)*(x+2))*x) 6
def quadTerm (x : Word) := rv64_divu ((((x+2)*(x+3))*(x+1))*x) 24
def rank (a b c d : Word) : Word :=
  let x := a >>> 19
  let ab := (b >>> 19)+x
  let abc := (c >>> 19)+ab
  let all := (d >>> 20)+abc
  ((x+pairTerm ab)+tripleTerm abc)+quadTerm all

private theorem terms : ∀ x : Fin 128,
    pairTerm (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 ((x.val+1).choose 2) ∧
    tripleTerm (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 ((x.val+2).choose 3) ∧
    quadTerm (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 ((x.val+3).choose 4) := by decide +kernel

theorem down (x n : Nat) (hx : x<2^64) : (BitVec.ofNat 64 x >>> n)=BitVec.ofNat 64 (x/2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt ((Nat.div_le_self x _).trans_lt hx)).symm

theorem add_const (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x+y) := BitVec.ofNat_add_ofNat x y

theorem rank_eq (a b c d : Nat) (ha:a<2^23) (hb:b<2^23) (hc:c<2^24) (hd:d<2^24) :
    rank (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)=
    BitVec.ofNat 64 (CompactColex.rank (CompactColex.bars (WidthCounter.high a b c d))) := by
  let ab := b/524288+a/524288
  let abc := c/524288+ab
  let abcd := d/1048576+abc
  have h2 := (terms ⟨ab, by dsimp [ab];omega⟩).1
  have h3 := (terms ⟨abc, by dsimp [abc,ab];omega⟩).2.1
  have h4 := (terms ⟨abcd, by dsimp [abcd,abc,ab];omega⟩).2.2
  dsimp only at h2 h3 h4
  dsimp only [rank]
  rw [down a 19 (by omega),down b 19 (by omega),down c 19 (by omega),down d 20 (by omega)]
  simp only [add_const]
  change (BitVec.ofNat 64 (a/524288) + pairTerm (BitVec.ofNat 64 ab) + tripleTerm (BitVec.ofNat 64 abc) + quadTerm (BitVec.ofNat 64 abcd))=_
  rw [h2,h3,h4,add_const,add_const,add_const,CompactColex.rank_formula]
  simp only [WidthCounter.high,ab,abc,abcd,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def topBar (a b c d : Word) : Word :=
  ((d >>> 20)+((c >>> 19)+((b >>> 19)+(a >>> 19))))+3
def failMask (count dirty f a b c d : Word) : Word :=
  ((dirty ||| ((if count.ult 120 then 1#64 else 0#64) ^^^ 1)) ||| (f >>> 25)) |||
    ((if (topBar a b c d).ult 16 then 1#64 else 0#64) ^^^ 1)
structure Ranked (s t : MachineState) : Prop where
  pc : t.pc=0x2b60#64
  ptr : t.getReg .x8=s.getReg .x8
  low : t.getReg .x19=s.getReg .x19
  high : t.getReg .x20=s.getReg .x20
  f : t.getReg .x11=s.getMem 4944
  a : t.getReg .x12=s.getMem 4952
  b : t.getReg .x13=s.getMem 4960
  c : t.getReg .x14=s.getMem 4968
  d : t.getReg .x15=s.getMem 4976
  r : t.getReg .x16=rank (s.getMem 4952) (s.getMem 4960) (s.getMem 4968) (s.getMem 4976)
  err : t.getReg .x22=failMask (s.getReg .x21) (s.getReg .x22) (s.getMem 4944)
    (s.getMem 4952) (s.getMem 4960) (s.getMem 4968) (s.getMem 4976)
  ra : t.getReg .x1=s.getReg .x1
  mem : ∀ a,t.getMem a=s.getMem a

theorem rank_run {img : Image} (loaded : CodeAt img 0x2a30 code) (s : MachineState)
    (pc : s.pc=0x2aac#64) : ∃ t n, Steps img s 45 n t ∧ n≤100 ∧ Ranked s t := by
  have atRank : CodeAt img 0x2aac rankCode := CodeAt.sub loaded 31 45 (by decide)
  refine ⟨rankBlock.res.toState s,_,symRun_sound rankBlock atRank s pc trivial,by decide,?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
#print axioms rank_run
#print axioms rank_eq
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
