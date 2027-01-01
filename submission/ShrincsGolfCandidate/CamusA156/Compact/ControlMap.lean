-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Priced

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 36000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain A156.VerifyWalk
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.HTCaller
open A156.KeyExit A156.Trace
attribute [local irreducible] verifyImage A156.Trace.play Frozen.recover Frozen.verifier
namespace A156.Compact.Graph
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

abbrev late (p : Word) : Prop :=
  p=0x1008 ∨ (0x1070 ≤ p.toNat ∧ p.toNat < 0x10b4) ∨ (0x177c ≤ p.toNat ∧ p.toNat < 0x34fc)

abbrev past (p : Word) : Prop :=
  (0x1334 < p.toNat ∧ p.toNat ≤ 0x1c78) ∨ (0x1cc0 ≤ p.toNat ∧ p.toNat ≤ 0x1d48) ∨
  (0x1d8c ≤ p.toNat ∧ p.toNat ≤ 0x1e00) ∨ (0x1070 < p.toNat ∧ p.toNat < 0x10b4) ∨
  p = 0x1008 ∨ p = 0x100c

abbrev gatePC (p : Word) : Prop := (0x1254 ≤ p.toNat ∧ p.toNat ≤ 0x1334) ∨ p = 0x1070
def potential (p : Word) : Nat := if p=0x1070 then 0 else 0x1334-p.toNat

abbrev edge (p q : Word) : Prop :=
  q ≠ 0x1000 ∧ ((late p ∨ p = 0x1778) → p ≠ 0x1008 → late q)

abbrev ordinaryEdge (p q : Word) (c : Nat) : Prop :=
  edge p q ∧ (past p → past q) ∧
    (gatePC p → past q ∨ gatePC q ∧ potential q + c ≤ potential p)

set_option synthInstance.maxSize 1024

def check (p : Word) (op : Instruction) : Bool :=
  match op with
  | .base .ECALL => decide (edge p (p+4))
  | _ =>
    match Control.succs p op with
    | some ls => ls.all fun q => decide (ordinaryEdge p q (instructionCycles op))
    | none => false

def scan : Nat → List (BitVec 32) → Bool
  | _,[] => true
  | k,x::xs =>
    (match decodeInstruction x with
    | none => false
    | some op => check (Sign.addr k) op) && scan (k+1) xs

theorem scan_ok : scan 0 verifyImage.code = true := by decide +kernel

theorem at_index {k j : Nat} {xs : List (BitVec 32)} {w : BitVec 32} {op : Instruction}
    (yes : scan k xs = true) (elem : xs[j]? = some w) (op_eq : decodeInstruction w = some op) :
    check (Sign.addr (k+j)) op = true := by
  induction xs generalizing k j with
  | nil => simp at elem
  | cons a xs ih =>
    rw [scan,Bool.and_eq_true] at yes
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at elem
      subst a
      simpa only [op_eq,Nat.add_zero] using yes.1
    | succ j =>
      rw [show k+j.succ=k+1+j by omega]
      exact ih yes.2 (by simpa using elem)

variable {op : Instruction}
theorem checked (hf : fetch verifyImage s = some op) : check s.pc op = true := by
  unfold fetch at hf
  split at hf
  next e =>
    cases h : verifyImage.code[(s.pc.toNat - 0x1000)/4]? with
    | none => rw [h] at hf; contradiction
    | some w =>
      rw [h] at hf
      have ok := at_index scan_ok h hf
      have pc : Sign.addr (0+((s.pc.toNat - 0x1000)/4))=s.pc := by
        unfold Sign.addr
        rw [show 4096+4*(0+((s.pc.toNat - 0x1000)/4)) = s.pc.toNat by omega]
        simp
      rwa [pc] at ok
  contradiction

theorem ordinary (hf : fetch verifyImage s = some op) (ho : ordinaryStep s op = some t) :
    ordinaryEdge s.pc t.pc (instructionCycles op) := by
  have ok := checked hf
  have ch : (match Control.succs s.pc op with
      | some ls => ls.all fun q => decide (ordinaryEdge s.pc q (instructionCycles op))
      | none => false) = true := by
    cases op with
    | base a => cases a <;> first | exact ok | contradiction
    | _ => exact ok
  cases e : Control.succs s.pc op with
  | none => rw [e] at ch; contradiction
  | some ls =>
    rw [e] at ch
    exact of_decide_eq_true (List.all_eq_true.mp ch _ (Control.succs_sound ho e))

end A156.Compact.Graph
