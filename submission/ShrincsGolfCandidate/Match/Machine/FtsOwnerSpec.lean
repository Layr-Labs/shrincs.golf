import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.UnsentBudCost

/-! 
# Statement of `bgs_build_owner`

`bgs_sign` (`FtsSign*.lean`) needs `OwnerSpec 11000 ownB`, with merge calls charged separately in middle rounds. New against 2,790: every owner writes its two top nodes, 64 bytes, round 0 too.
 -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

/-- Tops of a round, 64 bytes per owner. -/
def TopsAt (s : MachineState) (a : Nat) (tops : List (Node × Node)) : Prop :=
  ∀ i < tops.length, NodeAt s (BitVec.ofNat 64 (a + 64 * i)) (tops.getD i 0).1 ∧ NodeAt s (BitVec.ofNat 64 (a + 64 * i + 32)) (tops.getD i 0).2
/-- A completed row stays live throughout the owner loop. -/
def RowAt (s : MachineState) (r : Nat) (mg : List (List Node)) : Prop :=
  2 ≤ r → r < 14 → ∀ t < 512, ∀ j < 8,
    NodeAt s (BitVec.ofNat 64 (0xb0000 + 256 * t + 32 * j)) ((mg.getD t []).getD j 0)

/-- Slots that the opened owner of round `r` writes. -/
def edgeRange (r : Nat) : List (Nat × Nat) :=
  [(slotA (1 + ftsEdgeOff r), slotA (1 + ftsEdgeOff r + roundL r)), if r = 14 then (slotA 0, slotA 1) else (0, 0)]

/-- Compressions of an owner of round `r`, at most. -/
def ownB (r : Nat) : Nat := if r = 0 then 256 else if r = 1 then 191 else if r < 14 then 103 else 155

/-- Own host cycles/steps of an owner of round `r`, at most (hybrid `VM_CODE_bbo` + native `NAT_CODE_bbo_hot`). -/
def ownK (r : Nat) : Nat := if r = 0 then 22409 else if r = 1 then 20891 else if r < 14 then 8397 else 10577

/-- `bgs_build_owner` (`VM_CODE_bbo` at `0x2a8c` calling native `NAT_CODE_bbo_hot`): owner `ow` of round `r`,
    in `F r` host steps/cycles and at most `B r` compressions; with `act` it also saves what the target opens. -/
def OwnerSpec (F : Nat → Nat) (B : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = 0x2a8c#64) (seed : BitVec 128) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (act : Bool) (_ : r < 15) (_ : ow < nOwners gd.pos.U r) (_ : RodataAt s) (_ : DigestInMem s gd)
    (_ : SkSeedInMem s seed) (_ : FDigs s r (gd.ch.digits r)) (_ : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (_ : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (_ : RowAt s r mg)
    (_ : StackOK s 160) (_ : VM_HI + 160 ≤ (s.getReg .x2).toNat) (_ : (s.getReg .x2).toNat ≤ RODATA_LO)
    (_ : s.getReg .x10 = BitVec.ofNat 64 r) (_ : s.getReg .x11 = BitVec.ofNat 64 ow) (_ : s.getReg .x12 = BitVec.ofNat 64 src)
    (_ : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (_ : s.getReg .x14 = BitVec.ofNat 64 (dst + 64 * ow)),
    HybRun s (ftsOwnerM seed gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) ow) (F r) (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * ow, dst + 64 * (ow + 1)), stk s 160] ++
        if act then edgeRange r else []) ∧
      NodeAt t (BitVec.ofNat 64 (dst + 64 * ow)) o.1.1 ∧ NodeAt t (BitVec.ofNat 64 (dst + 64 * ow + 32)) o.1.2 ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r, NodeAt t (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) (o.2.2.getD d 0)) ∧
      Cost c (F r) (B r))

end ShrincsGolfCandidate.S2769.Machine
