import ShrincsGolfCandidate.V3.Compact2941.VerifyParsed

namespace ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Wire VerifyGridRoute
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

def digitHigh (s : MachineState) (l : Fin 4) : Word :=
  ![s.getReg .x27,(s.getReg .x24+(-1))-s.getReg .x27,
    (s.getReg .x25+(-2))-(s.getReg .x24+(-1)),(s.getReg .x26+(-3))-(s.getReg .x25+(-2))] l

def radix (l : Fin 4) : Nat := ![25,28,34,41] l

def wordGroup (s : MachineState) (l : Fin 4) : Word :=
  (((digitHigh s l * W (radix l) + s.getMem (W (0x2620+8*l.val))) <<< (8 : Nat)) +
    s.getMem (W (0x2600+8*l.val)))

def shift (l : Fin 4) : Nat := if l.val=3 then 3 else 4

def highAt (h : Colex.Highs) (l : Fin 4) : Nat := ![h.h0,h.h1,h.h2,h.h3] l

structure HighRegs (s : MachineState) (h : Colex.Highs) : Prop where
  d : s.getReg .x26 = W (values h).d
  c : s.getReg .x25 = W (values h).c
  b : s.getReg .x24 = W (values h).b
  a : s.getReg .x27 = W (values h).a

private theorem dropNat (n k : Nat) : W (n+k) + -(W k) = W n := by
  calc
    _ = (W n+W k) + -(W k) := congrArg (fun a : Word => a+ -(W k)) (ofNat64_add n k).symm
    _ = W n := BitVec.add_neg_eq_sub.trans (BitVec.add_sub_cancel _ _)
private theorem dropLeft (n k : Nat) : W (n+k)-W n=W k := by
  calc
    _ = (W k+W n)-W n := congrArg (fun z : Word => z-W n) ((congrArg W (Nat.add_comm n k)).trans (ofNat64_add k n).symm)
    _ = W k := BitVec.add_sub_cancel _ _

theorem hi_decode (s : MachineState) (h : Colex.Highs) (e : HighRegs s h) (l : Fin 4) :
    digitHigh s l = W (highAt h l) := by
  fin_cases l
  · exact e.a
  · change (s.getReg .x24+(-1))-s.getReg .x27=W h.h1
    rw [e.b,e.a]
    change (W ((h.h0+h.h1)+1) + -(W 1))-W h.h0=W h.h1
    rw [dropNat,dropLeft]
  · change (s.getReg .x25+(-2))-(s.getReg .x24+(-1))=W h.h2
    rw [e.c,e.b]
    change (W ((h.h0+h.h1+h.h2)+2)+ -(W 2))-(W ((h.h0+h.h1)+1)+ -(W 1))=_
    rw [dropNat,dropNat,dropLeft]
  · change (s.getReg .x26+(-3))-(s.getReg .x25+(-2))=W h.h3
    rw [e.d,e.c]
    change (W ((h.h0+h.h1+h.h2+h.h3)+3)+ -(W 3))-(W ((h.h0+h.h1+h.h2)+2)+ -(W 2))=_
    rw [dropNat,dropNat,dropLeft]

private theorem leftNat (x n : Nat) : W x <<< n = W (x*2^n) := by
  have power : BitVec.twoPow 64 n = W (2^n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_twoPow,BitVec.toNat_ofNat]
  rw [BitVec.shiftLeft_eq_mul_twoPow,power,ofNat64_mul]

theorem word_decode (s : MachineState) (q : ShortParts) (p : Parsed s q)
    (e : HighRegs s (Colex.decode (rank q))) (l : Fin 4) :
    wordGroup s l = W (ShortModel.groupAt (Counters.decode q.counters) l) := by
  rw [wordGroup,hi_decode _ _ e,p.middles,p.lows,ofNat64_mul,ofNat64_add,leftNat,ofNat64_add]
  apply congrArg W
  let u:=q.counters.mixed.toNat
  let h:=Colex.decode (u/975800)
  fin_cases l
  · change (h.h0*25+(u%25))*256+q.counters.l0.toNat=q.counters.l0.toNat+256*((u%25)+25*h.h0);omega
  · change (h.h1*28+(u/25%28))*256+q.counters.l1.toNat=q.counters.l1.toNat+256*((u/25%28)+28*h.h1);omega
  · change (h.h2*34+(u/700%34))*256+q.counters.l2.toNat=q.counters.l2.toNat+256*((u/700%34)+34*h.h2);omega
  · change (h.h3*41+(u/23800%41))*256+q.counters.l3.toNat=q.counters.l3.toNat+256*((u/23800%41)+41*h.h3);omega

theorem word_small (q : ShortParts) (valid : Counters.valid q.counters) (l : Fin 4) :
    ShortModel.groupAt (Counters.decode q.counters) l < 2^32 := by
  let h := Colex.decode (rank q)
  have f := (Colex.decode_spec (rank q) valid).1
  change h.h3+(h.h2+(h.h1+(h.h0+0)))≤54 at f
  have a := q.counters.l0.isLt;have b := q.counters.l1.isLt
  have c := q.counters.l2.isLt;have d := q.counters.l3.isLt
  fin_cases l
  · change q.counters.l0.toNat+256*(q.counters.mixed.toNat%25+25*h.h0)<2^32;omega
  · change q.counters.l1.toNat+256*(q.counters.mixed.toNat/25%28+28*h.h1)<2^32;omega
  · change q.counters.l2.toNat+256*(q.counters.mixed.toNat/700%34+34*h.h2)<2^32;omega
  · change q.counters.l3.toNat+256*(q.counters.mixed.toNat/23800%41+41*h.h3)<2^32;omega

theorem saved (s : MachineState) (l : Fin 4) :
    (gridFinish.res.toState s).getMem (W (0x23e0+8*l.val)) = wordGroup s l <<< shift l := by
  fin_cases l <;> rfl

theorem overflow (s : MachineState) : (gridFinish.res.toState s).getReg .x22 =
    ((wordGroup s 0 >>> (19 : Nat)) ||| (wordGroup s 1 >>> (19 : Nat)) |||
    (wordGroup s 2 >>> (19 : Nat)) ||| (wordGroup s 3 >>> (19 : Nat))) := by
  let a := wordGroup s 0 >>> (19 : Nat)
  let b := wordGroup s 1 >>> (19 : Nat)
  let c := wordGroup s 2 >>> (19 : Nat)
  let d := wordGroup s 3 >>> (19 : Nat)
  change (0#64 ||| a ||| b ||| c ||| d)=((a ||| b ||| c) ||| d)
  exact congrArg (fun x : Word => x ||| b ||| c ||| d) (BitVec.zero_or (x:=a))

private theorem shrZero (x : Nat) (hx : x<2^32) : (W x >>> (19 : Nat))=0 ↔ x < 2^19 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  change x/2^19=0 ↔ x<2^19
  omega

theorem range_flag (s : MachineState) (q : ShortParts) (p : Parsed s q)
    (e : HighRegs s (Colex.decode (rank q))) (v : Counters.valid q.counters) :
    (gridFinish.res.toState s).getReg .x22=0 ↔ inRange (Counters.decode q.counters) := by
  rw [overflow]
  have orZ (a b : Word) : (a ||| b = (0 : Word)) ↔ a=0 ∧ b=0 := BitVec.or_eq_zero_iff
  simp only [orZ,word_decode s q p e,shrZero _ (word_small q v 0),shrZero _ (word_small q v 1),
    shrZero _ (word_small q v 2),shrZero _ (word_small q v 3)]
  let r:=Counters.decode q.counters
  change ((r.c0<2^19 ∧ r.c1<2^19) ∧ r.c2<2^19) ∧ r.c3<2^19 ↔
    16*(r.c0+1)≤2^23 ∧ 16*(r.c1+1)≤2^23 ∧ 16*(r.c2+1)≤2^23 ∧ 8*(r.c3+1)≤2^22
  omega

theorem saved_counter (s : MachineState) (q : ShortParts) (p : Parsed s q)
    (e : HighRegs s (Colex.decode (rank q))) (l : Fin 4) :
    (gridFinish.res.toState s).getMem (W (0x23e0+8*l.val)) =
    W (Spec.kHt l * ShortModel.groupAt (Counters.decode q.counters) l) := by
  rw [saved,word_decode s q p e,leftNat,Nat.mul_comm]
  fin_cases l <;> rfl

theorem grid_steps (s : MachineState) (pc : s.pc = 0x2168) (sx : s.getReg .x21 = 0x2600)
    (gp : s.getReg .x3=0x2200) :
    Steps Images.verifyImage s gridFinish.res.steps gridFinish.res.cycles (gridFinish.res.toState s) :=
  path_steps gridFinish trivial (pin_entry (pin_entry (init_entry s pc) sx) gp)

theorem grid_fixed (s : MachineState) (q : ShortParts) (p : Parsed s q) :
    let t := gridFinish.res.toState s
    t.getMem 0x2400 = W (16*q.group.toNat) ∧ t.getMem 0x2408=q.bgs.setWidth 64 ∧
    ∀ l : Fin 4, t.getMem (W (0x2410+8*l.val))=mask q l := by
  intro t
  refine ⟨p.group,p.flags,?_⟩
  intro l
  fin_cases l <;> exact p.masks _

theorem grid_low (s : MachineState) (a : Word) (ha : a.toNat<0x2000) :
    (gridFinish.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants gridFinish.res s 0x2300 0x2660 a (Or.inl (by omega)) (by decide)

end ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
