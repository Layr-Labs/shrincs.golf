-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Machine.Defs

/-!
# Memory predicates and ideal pieces of the 2,769 verifier

`S2795/Machine/Defs.lean` with the new scheme. Predicates without scheme constants (`Ret`, `NodeRegs`, `W2At`, `MsgInMem`, `HoutAt`, `WDigs`, `DpInMem`, ...)
are imported from there. What is declared here again wins, because `S2769.Machine` encloses all ported files.

Path nodes: `path_slots` turns the bit stream of the signature into 36 slots of 32 bytes, in path order. A slot holds the node without its matched bits (words
0 and 1), 0, and the mask of the matched bits (word 3). Slot 36 is the top sibling of layer 3, written by the main program.
-/

namespace ShrincsGolfCandidate.S2769.Machine

set_option maxRecDepth 8000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

def RodataAt (s : MachineState) : Prop := ∀ i < 178, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0
def MetaAt (s : MachineState) (m : Word) (l : Nat) : Prop := ∀ i < 16, s.getMem (m + BitVec.ofNat 64 (8 * i)) = roWords.getD (16 * l + i) 0


def slotBase (p : HTPos) (sg : ParsedSig) (j : Nat) : Nat :=
  (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) * 2 ^ 120 + (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat * 2 ^ (slotBits p).getD j 0

structure SlotAt (s : MachineState) (a v b : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 v
  hi : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (v / 2 ^ 64)
  mask : s.getMem (BitVec.ofNat 64 (a + 24)) = BitVec.ofNat 64 (2 ^ b - 1)
def SlotsInMem (s : MachineState) (p : HTPos) (sg : ParsedSig) : Prop := ∀ j < 36, SlotAt s (mnodeA j) (slotBase p sg j) ((slotBits p).getD j 0)
def TopSlot (s : MachineState) (v : Nat) : Prop := SlotAt s (mnodeA 36) (v * 2 ^ mBit 3 1) (mBit 3 1)


structure SigInMem (s : MachineState) (p : ParsedSig) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 (p.non t)
  hi : ∀ j : Fin N_MERKLE, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j.val))) = BitVec.ofNat 64 (p.hi j)

structure DigestInMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)

def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]

/-! ### Ideal pieces that single routines compute -/

def layersM (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) : Nat → Nat → Node × Node → OracleComp HashSpec (Option PublicKey)
  | n, l, msg => do
    match ← verifyLayerM p sg pkSum authTop l msg with
    | none => pure none
    | some (m, pk) => match n with
      | 0 => pure (some pk)
      | n' + 1 => layersM p sg pkSum authTop n' (l + 1) m

def verifyParsedM (pk : PublicKey) (msg : Message) (sg : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← hQuery (wireHMsg (widen sg.r) msg)
  match decodeHMsg a with
  | none => pure false
  | some (gd, carry) => match authTopJoin sg.authTopRem carry with
    | none => pure false
    | some authTop =>
      if !padOK gd.pos sg then pure false
      else do
        let m0 ← ftsVerifyM gd sg
        let o ← layersM gd.pos sg (pkUnpackSum pk) authTop 3 0 m0
        pure (match o with | none => false | some k => k == pk)

theorem verifyIdeal_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedM pk msg sg := by
  unfold verifyIdeal verifyParsedM
  generalize decodeSig sig = decoded, decodeHMsg = digest, authTopJoin = join, pkUnpackSum pk = ps
  as_aux_lemma =>
    cases decoded with
    | none => rfl
    | some sg =>
      dsimp only
      refine bind_congr fun a => ?_
      rcases digest a with _ | ⟨gd, carry⟩
      · rfl
      simp only
      cases join sg.authTopRem carry with
      | none => rfl
      | some authTop =>
        simp only
        split_ifs
        · rfl
        refine bind_congr fun m0 => ?_
        simp only [layersM, bind_assoc]
        refine bind_congr fun x0 => ?_
        rcases x0 with _ | ⟨m1, r1⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x1 => ?_
        rcases x1 with _ | ⟨m2, r2⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x2 => ?_
        rcases x2 with _ | ⟨m3, r3⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x3 => ?_
        rcases x3 with _ | ⟨m4, r4⟩ <;> simp only [pure_bind]

namespace Survive

def DataAt (data : List Byte) (base : Nat) (s : MachineState) : Prop :=
  ∀ i, 8 * i < data.length →
    s.getMem (BitVec.ofNat 64 (base + 8 * i)) = bytesToWordLE ((data.drop (8 * i)).take 8)

abbrev RodataAt := DataAt verifyData RO_FOLD_ODD

/-- Yukon C16: the op table the entry stub copied to 0xfc0 (idea: RKursatV, submission 979dcf0d (change 16)). -/
-- In v264 this aligned view includes seven bytes before the first op.
def TableAt := DataAt (diskStream.drop 680) 0xffffb8

-- The memory after the 74 aligned stores between the last op and the wire check.
def cleared (s : MachineState) : MachineState :=
  {s with mem := fun a =>
    if 0xfffdb0 ≤ a.toNat ∧ a.toNat < 0x1000000 ∧ a.toNat % 8 = 0 then 0 else s.mem a}

theorem cleared_low (s : MachineState) (a : Word) (ha : a.toNat < 0xfffdb0) :
    (cleared s).getMem a = s.getMem a := by
  simp [cleared, MachineState.getMem, Nat.not_le.mpr ha]

theorem cleared_keep {s : MachineState} {d : List Byte} {b : Nat} (h : DataAt d b s)
    (hb : b + d.length ≤ 0xfffdb0) : DataAt d b (cleared s) := by
  intro i hi
  rw [cleared_low, h i hi]
  simp only [BitVec.toNat_ofNat]
  omega

def slotBase (p : HTPos) (sg : ParsedSig) (j : Nat) : Nat :=
  let k := slotIndex p j
  let hi := if h : k < N_MERKLE then sg.hi ⟨k, h⟩ else 0
  let lo := (sg.stream.extractLsb' (slotOff p j) (slotWidth p j)).toNat
  (hi * 2 ^ slotWidth p j + lo) * slotMod p j

theorem _root_.ShrincsGolfCandidate.S2769.Machine.sibAt_eq
    (p : HTPos) (sg : ParsedSig) (j : Nat) (cur : Node) :
    sibAt p sg j cur = BitVec.ofNat 129 (slotBase p sg j + cur.toNat % slotMod p j) := rfl

structure SlotAt (s : MachineState) (a value modulus : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 value
  hi : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (value / 2 ^ 64)
  modulusWord : s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 modulus
  radixResidue : s.getMem (BitVec.ofNat 64 (a + 24)) = BitVec.ofNat 64 (2 ^ 64 % modulus)

def SlotsInMem (s : MachineState) (p : HTPos) (sg : ParsedSig) : Prop :=
  ∀ j < 36, SlotAt s (mnodeA j) (slotBase p sg j) (slotMod p j)

end Survive

end ShrincsGolfCandidate.S2769.Machine
