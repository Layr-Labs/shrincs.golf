import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.WidthDigitFlags
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

abbrev Layer := Fin D_LAYERS
def image (sg : Bool) := if sg then WidthImages.signImage else WidthImages.verifyImage
def base (sg : Bool) : Word := if sg then 0x26a8 else 0x223c
def donor (sg : Bool) : Word := if sg then 0x190c else 0x1a3c
def back (sg : Bool) : Word := if sg then 0x1364 else 0x14a8
def first (l : Layer) : Nat := if l.val<3 then 62+33*l.val else 157

inductive Leg | call | invalid | start | emit | auth | finish | reject
  deriving DecidableEq

def src (sg : Bool) : Leg → Word
  | .call => back sg-4 | .invalid | .start => base sg+4 | .emit => base sg+180
  | .auth => base sg+184 | .finish => base sg+216 | .reject => base sg+224

def dst (sg : Bool) : Leg → Word
  | .call => donor sg | .start => base sg+88 | .emit | .auth => base sg+240 | _ => back sg

def prime (k : Leg) (l : Layer) : SymState :=
  let rf := match k with
    | .start => (RegFile.init.set .x3 (.c (BitVec.ofNat 64 l.val))).set .x10 (.c 1)
    | .auth => RegFile.init.set .x3 (.c (BitVec.ofNat 64 l.val))
    | .invalid => RegFile.init.set .x10 (.c 0)
    | _ => RegFile.init
  {SymState.init with regs:=rf}

def expect (sg : Bool) (k : Leg) (l : Layer) (r : Reg) : E :=
  match k,r with
  | .call,.x1 => .c (base sg+4)
  | .invalid,.x1 | .finish,.x1 | .reject,.x1 => .c (back sg)
  | .invalid,.x10 | .reject,.x10 => .c 0
  | .finish,.x10 => .c 1
  | .start,.x10 => .c (BitVec.ofNat 64 (first l))
  | .start,.x29 => .c (BitVec.ofNat 64 (htL l.val))
  | .start,.x30 => .c (WidthDigitScan.parity l)
  | .start,.x3 | .auth,.x3 => .c (BitVec.ofNat 64 l.val)
  | .emit,.x1 => .c (base sg+184)
  | .auth,.x1 => .c (base sg+216)
  | .auth,.x29 => .c (BitVec.ofNat 64 (htHeight l.val))
  | .auth,.x12 => .c 341
  | _,.x0 => .c 0 | _,_ => .reg r

def regs : List Reg := [.x0,.x1,.x2,.x3,.x4,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

def check (sg : Bool) (k : Leg) (l : Layer) (r : Result) : Bool :=
  (r.steps≤12) && (r.cycles==r.steps) && r.st.mem.isEmpty && r.st.obl.isEmpty &&
  r.pc.beq (.c (dst sg k)) && regs.all (fun g => (r.st.regs.get g).beq (expect sg k l g))

def probe (sg : Bool) (k : Leg) (l : Layer) :=
  pathRun {} (image sg) (dst sg k) 13 (src sg k) (prime k l)

theorem checked : ∀ sg k l,(probe sg k l).any (check sg k l)=true := by
  intro sg k;cases sg <;> cases k <;> decide +kernel

theorem scanCode : ∀ sg, CodeAt (image sg) (base sg+88) WidthDigitScan.code := by
  intro sg;cases sg <;> apply CodeAt.of_take <;> decide

theorem donorCode : ∀ sg, CodeAt (image sg) (donor sg) decodeWotsCode := by
  intro sg;cases sg <;> apply CodeAt.of_take <;> decide

#print axioms checked
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
