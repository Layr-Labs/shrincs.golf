import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LoadAccess
import ShrincsGolfCandidate.Caps2833.Forest.Rows
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RomParams
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def offsetOf (sg : Bool) (sign verify : Nat) : Nat := if sg then sign-16337280 else verify-16337216
def locationAt (sg : Bool) (off : Nat) := baseFor sg+BitVec.ofNat 64 off
def raw (sg : Bool) (off bits : Nat) := readSmall (chunkFor sg) off bits
def shapeOff (sg r : Bool) (j : Fin 12) := offsetOf sg 0xffd760 0xffd766 + 12*r.toNat+j.val
def capsOff (sg : Bool) (shape k : Nat) := offsetOf sg 0xffd77e 0xffd784+5*shape+k
def wtOff (sg : Bool) (shape : Nat) := offsetOf sg 0xffd778 0xffd77e+shape
def lowOff (sg : Bool) (j : Nat) := offsetOf sg 0xffd73c 0xffd742+j
def laneOff (sg : Bool) (j : Nat) := offsetOf sg 0xffd748 0xffd74e+j
def shiftOff (sg : Bool) (j : Nat) := offsetOf sg 0xffd754 0xffd75a+j
def gateOff (sg r : Bool) := offsetOf sg 0xffd69e 0xffd73e+2*r.toNat

def shape (r : Bool) (j : Nat) : Nat :=
  match j with | 0=>0 | 5=>if r then 5 else 2 | 9=>3 | 11=>4 | _=>1

theorem byte {s : MachineState} {sg : Bool} (rom : Loaded sg s) (off : Nat) (h : off<sizeFor sg) :
    (s.getByte (locationAt sg off)).toNat=raw sg off 8 := by
  rw [locationAt,rom off h,data_byte sg off h,packed_toNat];rfl

theorem half {s : MachineState} {sg : Bool} (rom : Loaded sg s) (off : Nat)
    (al : off%2=0) (h : off+2≤sizeFor sg) : (s.getHalfword (locationAt sg off)).toNat=raw sg off 16 := by
  rw [locationAt,rom.halfword off al h,packed_toNat];rfl

theorem rank_reads (sg : Bool) (j : Fin 12) :
    raw sg (lowOff sg j) 8=rankBits j ∧ raw sg (laneOff sg j) 8=rankLane j ∧
    raw sg (shiftOff sg j) 8=rankOffset j := by
  have check : ∀ (sg : Bool) (j : Fin 12), raw sg (lowOff sg j) 8=rankBits j ∧
      raw sg (laneOff sg j) 8=rankLane j ∧ raw sg (shiftOff sg j) 8=rankOffset j := by decide +kernel
  exact check sg j

theorem rows (sg r : Bool) (j : Fin 12) (k : Fin 5) :
    raw sg (shapeOff sg r j) 8=shape r j ∧
    raw sg (capsOff sg (shape r j) k) 8=((rowCaps r j)[k.val]?).getD 0 ∧
    raw sg (wtOff sg (shape r j)) 8=rowWeight j := by
  have check (sg r : Bool) (j : Fin 12) : ∀ k : Fin 5, raw sg (shapeOff sg r j) 8=shape r j ∧
      raw sg (capsOff sg (shape r j) k) 8=((rowCaps r j)[k.val]?).getD 0 ∧
      raw sg (wtOff sg (shape r j)) 8=rowWeight j := by
    cases sg <;> cases r <;> fin_cases j <;> decide +kernel
  exact check sg r j k

theorem gate_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) :
    (s.getHalfword (locationAt sg (gateOff sg r))).toNat=gateSize r := by
  rw [half rom _ (by cases sg <;> cases r <;> decide) (by cases sg <;> cases r <;> decide)]
  cases sg <;> cases r <;> decide +kernel

theorem row_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s) (r : Bool) (j : Fin 12) (k : Fin 5) :
    let a:=(s.getByte (locationAt sg (shapeOff sg r j))).toNat
    a=shape r j ∧ (s.getByte (locationAt sg (capsOff sg a k))).toNat=((rowCaps r j)[k.val]?).getD 0 ∧
    (s.getByte (locationAt sg (wtOff sg a))).toNat=rowWeight j := by
  dsimp only
  have bounds : shapeOff sg r j<sizeFor sg ∧ capsOff sg (shape r j) k<sizeFor sg ∧ wtOff sg (shape r j)<sizeFor sg := by
    have chk : ∀ (sg r : Bool) (j : Fin 12) (k : Fin 5), shapeOff sg r j<sizeFor sg ∧ capsOff sg (shape r j) k<sizeFor sg ∧ wtOff sg (shape r j)<sizeFor sg := by decide +kernel
    exact chk sg r j k
  have h:=rows sg r j k
  rw [byte rom _ bounds.1,h.1,byte rom _ bounds.2.1,byte rom _ bounds.2.2]
  exact ⟨rfl,h.2⟩
#print axioms row_loaded
#print axioms gate_loaded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RomParams
