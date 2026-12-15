import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.SgVmSpec

/-! # Owner loop inputs and outputs

Round 14 reads the one shared difference row. Rounds 1 to 13 read
precomputed merges. Round 0 produces four pairs per owner and leaves
the two initial edge slots for the successful quarter search.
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

set_option maxRecDepth 8000

/-- Tops of a round, 64 bytes per owner. -/
def TopsAt (s : MachineState) (a : Nat) (tops : List (Node × Node)) : Prop :=
  ∀ i < tops.length, NodeAt s (BitVec.ofNat 64 (a + 64 * i)) (tops.getD i 0).1 ∧ NodeAt s (BitVec.ofNat 64 (a + 64 * i + 32)) (tops.getD i 0).2
/-- All 1,024 possible round-one octets fit below the HT heap. -/
def RowAt (s : MachineState) (r : Nat) (mg : List (List Node)) : Prop :=
  1 ≤ r → r < 14 → ∀ t < mg.length, ∀ j < 8,
    NodeAt s (BitVec.ofNat 64 (0xb0000 + 256 * t + 32 * j)) ((mg.getD t []).getD j 0)

def SeedsAt (s : MachineState) (seeds : List Node) : Prop :=
  ∀ i < 2048, W2At s (BitVec.ofNat 64 (0x611000 + 16 * i)) (seeds.getD i 0).toNat ∧
    (seeds.getD i 0).toNat < 2 ^ 128

def ownerPairs (r : Nat) : Nat := if r = 0 then 4 else 1
def ownerBase (dst r ow : Nat) : Nat := dst + 64 * ownerPairs r * ow
def edgeStart (r : Nat) : Nat := if r = 0 then 2 else ftsEdgeOff r

def edgeRange (r : Nat) : List (Nat × Nat) :=
  [(slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + roundL r)),
   if r = 14 then (slotA 0, slotA 1) else (0, 0)]

/-- A round-one lookup recovers the owner even across the 256-owner boundary. -/
theorem round1_lookup {U ow lf : Nat} (hu : U = 16 ∨ U = 32 ∨ U = 64)
    (ho : ow < nOwners U 1) (hl : lf < 16) :
    smGroup 1 ow lf < smGroups U 1 ∧ smGroups U 1 ≤ 1024 ∧
    smGroup 1 ow lf % 512 = child 1 ow lf ∧ smLaneAt 1 ow < 8 ∧
    smOwnerAt 1 (smGroup 1 ow lf) (smLaneAt 1 ow) = ow ∧
    smGroup 1 ow lf % 16 = lf := by
  simp only [smGroup, smGroups, smLaneAt, smOwnerAt, child, nOwners, roundL,
    if_pos (by decide : 1 < (2 : Nat)), if_neg (by decide : ¬ 1 = (0 : Nat)), ite_true,
    Nat.reducePow] at *
  omega

theorem owner_room {U : Nat} (hu : U = 16 ∨ U = 32 ∨ U = 64) :
    ∀ r < 15, ownerPairs r * nOwners U r ≤ 512 ∧
      0xb0000 + 256 * smGroups U r ≤ 0xf0000 ∧
      edgeStart r ≤ ftsEdgeOff r + roundL r ∧ ftsEdgeOff r + roundL r ≤ 46 := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

/-- Leaves, guards and joins below the stopping level. -/
def ownB (r : Nat) : Nat := if r = 0 then 216 else if r = 1 then 174 else if r < 14 then 102 else 144

theorem owner_counts :
    ownB 0 = 16 + 16 * cap 0 3 + 8 + 8 * cap 0 2 ∧
    ownB 1 = 16 * cap 1 3 + 8 + 8 * cap 1 2 + 4 + 4 * cap 1 1 + 2 + 2 * cap 1 0 ∧
    (∀ r < 14, 2 ≤ r → ownB r = 8 * cap r 2 + 4 + 4 * cap r 1 + 2 + 2 * cap r 0) ∧
    ownB 14 = 4 * cap 14 2 + 4 * cap 14 1 + 2 + 2 * cap 14 0 ∧
    D_CALLS + 64 * ownB 0 + 512 * ownB 1 + 12 * 512 * ownB 2 + 512 * ownB 14 +
      1024 * 5 + 12 * 512 * 8 ≤ BG_BASE := by decide +kernel

/-- `bgs_build_owner` (native `bbo` at `NAT_PC_bbo` in `emuSignImage`; PR 898 statement): owner `ow` of round `r`, in `F` steps and at most `B r` compressions; with `act` it also saves what the target opens. -/
def OwnerSpec (F : Nat) (B : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = NAT_PC_bbo) (seeds : List Node) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (act : Bool) (_ : r < 15) (_ : ow < nOwners gd.pos.U r) (_ : RodataAt s) (_ : DigestInMem s gd)
    (_ : r = 14 → SeedsAt s seeds) (_ : FDigs s r (gd.ch.digits r)) (_ : (src = 0xa0000 ∨ src = 0xa8000) ∧
      (if r = 0 then dst = 0xc0000 else src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000))
    (_ : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (_ : mg.length = smGroups gd.pos.U r) (_ : RowAt s r mg) (_ : StackSign s 144) (_ : (s.getReg .x2).toNat ≤ RODATA_LO)
    (_ : s.getReg .x10 = BitVec.ofNat 64 r) (_ : s.getReg .x11 = BitVec.ofNat 64 ow) (_ : s.getReg .x12 = BitVec.ofNat 64 src)
    (_ : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (_ : s.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r ow)),
    SimRun emuSignImage s (ftsOwnerM seeds gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) ow) F (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk s 144] ++
        if act then edgeRange r else []) ∧
      o.1.length = ownerPairs r ∧ TopsAt t (ownerBase dst r ow) o.1 ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r - (if r = 0 then 2 else 0),
          NodeAt t (BitVec.ofNat 64 (slotA (1 + edgeStart r + d))) (o.2.2.getD d 0)) ∧
      Cost c 11000 (B r))

end ShrincsGolfCandidate.S2769.Machine
