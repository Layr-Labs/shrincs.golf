import ShrincsGolfCandidate.Bgs4.Machine.WidthTailCode

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def byteExpr (a : Nat) : E :=
  .un (.ld .bu (a%8)) (.ld (.c (BitVec.ofNat 64 ((a/8)*8))))
def rawBit (i : Nat) : E := .bin .and (.bin .srl (byteExpr (3040+i/8)) (.c (BitVec.ofNat 64 (i%8)))) (.c 1)
def narrow (i : Nat) : E := .bin .sltu (.c 0) (byteExpr (0x2001d+i))
def wide (i : Nat) : E := .bin .xor (narrow i) (.c 1)
def lowOut (i : Nat) : E := .bin .or (.bin .sll (.reg .x19) (wide i)) (rawBit i)
def highOut (i : Nat) : E := .bin .or (.bin .sll (.reg .x20) (wide i))
  (.bin .and (.bin .srl (.reg .x19) (.c 63)) (wide i))
def countOut (i : Nat) : E := .bin .add (.reg .x21) (wide i)
def dirtOut (i : Nat) : E := .bin .or (.reg .x22) (.bin .and (rawBit i) (narrow i))
def nextPcOf (i : Nat) : Word := if i=0 then 0x2aac else 0x2aa8

def stepChecks (i : Nat) (r : Result) : Bool :=
  (r.steps==21) && (r.cycles==21) && r.st.mem.isEmpty && r.st.obl.isEmpty &&
  r.pc.beq (.c (nextPcOf i)) && (r.st.regs.get .x8).beq (.c 3040) &&
  (r.st.regs.get .x9).beq (.c 0x2001d) && (r.st.regs.get .x18).beq (.c (BitVec.ofNat 64 i)) &&
  (r.st.regs.get .x19).beq (lowOut i) && (r.st.regs.get .x20).beq (highOut i) &&
  (r.st.regs.get .x21).beq (countOut i) && (r.st.regs.get .x22).beq (dirtOut i) &&
  (r.st.regs.get .x1).beq (.reg .x1)

theorem matches_all : ∀ i : Fin 184, (probe i.val).any (stepChecks i.val)=true := by decide +kernel
#print axioms matches_all

end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
