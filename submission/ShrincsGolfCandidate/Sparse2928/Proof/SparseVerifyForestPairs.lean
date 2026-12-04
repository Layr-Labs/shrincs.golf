import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyPairBlocks
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestPairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000
set_option maxHeartbeats 300000
def parentIndex (z : Word) : Word :=
  BinOp.eval (.w .sra) (z + BinOp.eval (.w .srl) z 31) 1
def finalIndex (z init : Word) : Word := (BinOp.eval (.w .add) z (BinOp.eval (.w .srl) init 31)) >>> 1
def lowHeader (w : Site) (s : MachineState) : Word :=
  match w with
  | .row=> (s.getReg .x19+s.getReg .x20) + (parentIndex (s.getReg .x28) <<< 16)
  | .outer=>s.getReg .x17+(finalIndex (s.getReg .x5) (s.getReg .x15) <<< 16)

theorem head_raw (w : Site) (s : MachineState) : ((code w).toState s).getMem 0xffe848=
    lowHeader w s+((s.getReg (rightBit w) <<< 41) ||| (s.getReg (leftBit w) <<< 40)) := by
  cases w with
  | row => rfl
  | outer =>
    change (s.getReg .x17+_)+(finalIndex (s.getReg .x5) (s.getReg .x15) <<< 16)=
      (s.getReg .x17+(finalIndex (s.getReg .x5) (s.getReg .x15) <<< 16))+_
    exact add_right_comm _ _ _

def sourceAddress (w : Site) (s : MachineState) : Word :=
  match w with | .row=>s.getReg .x1 | .outer=>s.getMem reader

theorem address_raw (w : Site) (s : MachineState) : ((code w).toState s).getMem 0xffe850=
    sourceAddress w s := by cases w <;> rfl

theorem mask_shift (x y : BitVec 1) :
    (topBit64 y <<< 41) ||| (topBit64 x <<< 40) = ((topBit64 x ||| (topBit64 y <<< 1)) <<< 40) := by
  revert x y;decide +kernel

def raw (kind layer i j : Nat) := BitVec.ofNat 64 (256*kind+4096*layer+65536*i+2^28*j)

theorem header_ok (kind layer i j : Nat) (k_ok : kind<7) (l_ok : layer<11) (i_ok : i<64) (j_ok : j<7)
    (x y : BitVec 1) : raw kind layer i j + ((topBit64 y <<< 41) ||| (topBit64 x <<< 40)) =
      Frames.header (Frames.base 0 kind layer i j 0) (topBit64 x ||| (topBit64 y <<< 1)) := by
  rw [mask_shift]
  let mask:=topBit64 x ||| (topBit64 y <<< 1)
  have small : mask.toNat<4 := by revert x y;decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [Frames.header,BitVec.toNat_append,←Nat.shiftLeft_add_eq_or_of_lt (Frames.base 0 kind layer i j 0).isLt]
  change (raw kind layer i j+(mask <<< 40)).toNat=_
  simp only [raw,Frames.base,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftLeft_eq,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  dsimp [mask] at small ⊢
  omega

structure PairInput (w : Site) (s : MachineState) (k l i j : Nat) (addr : Word) (a b : Node129) : Prop where
  head : lowHeader w s=raw k l i j
  address : sourceAddress w s=addr
  aLow : s.getReg (leftLo w)=a.1
  aHigh : s.getReg (leftHi w)=a.2.1
  aBit : s.getReg (leftBit w)=topBit64 a.2.2
  bLow : s.getReg (rightLo w)=b.1
  bHigh : s.getReg (rightHi w)=b.2.1
  bBit : s.getReg (rightBit w)=topBit64 b.2.2

theorem packet (w : Site) (s : MachineState) (k l i j : Nat) (addr : Word) (a b : Node129)
    (h : PairInput w s k l i j addr a b) (kc:k<7) (lc:l<11) (ic:i<64) (jc:j<7) :
    let t:=(code w).toState s
    hashArgumentsValid t=true ∧ hashInput t=Frames.pairRequest k l i j addr a b := by
  intro t
  have srcReg : t.getReg .x10=BitVec.ofNat 64 src := by cases w <;> rfl
  have sz : t.getReg .x11=64 := by cases w <;> rfl
  have hd : t.getMem 0xffe848=Frames.header (Frames.base 0 k l i j 0) (topBit64 a.2.2 ||| (topBit64 b.2.2 <<< 1)) := (head_raw w s).trans (by rw [h.head,h.aBit,h.bBit]; exact header_ok _ _ _ _ kc lc ic jc _ _)
  constructor
  · cases w with
    | row => change hashArgumentsValid (((initialMachine.setReg .x10 0xffe848).setReg .x11 64).setReg .x12 0xffe828)=true; decide
    | outer => change hashArgumentsValid (((initialMachine.setReg .x10 0xffe848).setReg .x11 64).setReg .x12 0xffe7e0)=true; decide
  · rw [hashInput_words t src 0 srcReg sz (by decide) (by decide)]
    apply qBlock1_congr
    · exact hd
    · exact (address_raw w s).trans h.address
    · cases w <;> exact h.aLow
    · cases w <;> exact h.aHigh
    · cases w <;> exact h.bLow
    · cases w <;> exact h.bHigh
    · cases w <;> rfl
    · cases w <;> rfl

theorem query (answer : Tape) (n : Nat) (w : Site) (s : MachineState) (k l i j : Nat)
    (addr : Word) (a b : Node129) (h : PairInput w s k l i j addr a b) (kc:k<7) (lc:l<11) (ic:i<64) (jc:j<7)
    (pc:s.pc=before w) (stack:s.getReg .x2=sp) (read : w=.outer→s.getReg .x18=reader) :
    let q:=Frames.pairRequest k l i j addr a b
    let t:=writeHash ((code w).toState s) (answer n q)
    Trace Images.verifyImage answer n s 23 152 1 1 t ∧ t.pc=post w := by
  intro q t
  obtain ⟨pre,hf,hs,_,_,_⟩:=actual w s pc stack read
  obtain ⟨valid,eq⟩:=packet w s k l i j addr a b h kc lc ic jc
  have use : Trace Images.verifyImage answer n ((code w).toState s) 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 t :=
    Trace.oneHash hf hs valid eq (show 0<6 by decide)
  exact ⟨Trace.ordinary pre use,by cases w <;> rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestPairs
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestPairs.query
