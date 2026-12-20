-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen code from 0x15ac moves -8 (the leaf at 0x1604, chain bases 0x160c/0x1608, headers at 0x16a0).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v1h): keygen-only chain bodies shared through jal x4.
import ShrincsGolfCandidate.Match.Machine.FoldRun

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Image} {base : Word} {tab : Nat}

def opsLen (c : Nat) := if plainAt 3 c then 4 else 5
def headLen (p : Bool) := if p then 4 else 3

def bodyHead (p : Bool) : List (BitVec 32) :=
  if p then [insI 0x813 42, 0x01c69693#32, 0x0186e6b3#32, 0x000d0513#32]
  else [insI 0x813 42, 0x01c69693#32, 0x0186e6b3#32]

def kgRet : List (BitVec 32) := [0x00020067#32]
def kgBody (p : Bool) := bodyHead p ++ (loopCode p ++ kgRet)

def kgLeaf : Word := 0x1600#64
def kgTarget (p : Bool) : Word := if p then 0x198c#64 else 0x19e8#64

def kgSkip : Nat → Nat
  | 0 => 0
  | c+1 => kgSkip c + (opsLen c + 1 + (endCode (row91 3) c).length)

def kgSite (c : Nat) : Word :=
  kgLeaf + BitVec.ofNat 64 (4*kgSkip c) + BitVec.ofNat 64 (4*opsLen c)
def kgDelta (c : Nat) := (kgTarget (plainAt 3 c) - kgSite c).toNat % 2^21

def jalX4 (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x26f + (a/2%1024)*2^21 + (a/2048%2)*2^20 +
    (a/4096%256)*2^12 + (a/1048576%2)*2^31)

def kgCall (c : Nat) := jalX4 (kgDelta c)

def isCallX4 (w : BitVec 32) (a : BitVec 21) : Bool :=
  match decodeInstruction w with
  | some (.base (.JAL .x4 offset)) => offset == a
  | _ => false

def KgCallOK (c : Nat) : Prop :=
  isCallX4 (kgCall c) (BitVec.ofNat 21 (kgDelta c)) = true ∧
  kgSite c + signExtend21 (BitVec.ofNat 21 (kgDelta c)) = kgTarget (plainAt 3 c) ∧
  (kgSite c + 4#64) &&& ~~~1#64 = kgSite c + 4#64

instance (c : Nat) : Decidable (KgCallOK c) := by unfold KgCallOK; infer_instance

section
set_option Elab.async false
set_option maxHeartbeats 850000

end

theorem x4_regs (s : MachineState) (a : Word) : RegsPreserved [.x4] s (s.setReg .x4 a) := by
  intro r h
  have hn : r ≠ .x4 := by intro e; subst r; exact h (by decide)
  exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hn)

def charge' (c : Nat) : ExecCost := (charge 3 c).add ⟨2,2,0,0⟩

structure KgBodies (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget p) (kgBody p)

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
