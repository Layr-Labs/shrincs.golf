import ShrincsGolfCandidate.Match.Machine.Img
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

/-- The data section. -/
def RodataAt (s : MachineState) : Prop := ∀ i < 178, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0
/-- The metadata row of layer `l` at `m`. -/
def MetaAt (s : MachineState) (m : Word) (l : Nat) : Prop := ∀ i < 16, s.getMem (m + BitVec.ofNat 64 (8 * i)) = roWords.getD (16 * l + i) 0

/-! ### Path slots -/

/-- Path node `j` without its matched bits. -/
def slotBase (p : HTPos) (sg : ParsedSig) (j : Nat) : Nat :=
  (if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) * 2 ^ 120 + (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat * 2 ^ (slotBits p).getD j 0
theorem sibAt_eq (p : HTPos) (sg : ParsedSig) (j : Nat) (cur : Node) :
    sibAt p sg j cur = BitVec.ofNat 129 (slotBase p sg j + cur.toNat % 2 ^ (slotBits p).getD j 0) := rfl

/-- A path node whose low `b` bits are to be copied: `v` is a multiple of `2 ^ b`. -/
structure SlotAt (s : MachineState) (a v b : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 v
  hi : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (v / 2 ^ 64)
  mask : s.getMem (BitVec.ofNat 64 (a + 24)) = BitVec.ofNat 64 (2 ^ b - 1)
/-- The 36 slots that `path_slots` writes. -/
def SlotsInMem (s : MachineState) (p : HTPos) (sg : ParsedSig) : Prop := ∀ j < 36, SlotAt s (mnodeA j) (slotBase p sg j) ((slotBits p).getD j 0)
/-- Slot 36: the sent bits `v` of the top sibling of layer 3. -/
def TopSlot (s : MachineState) (v : Nat) : Prop := SlotAt s (mnodeA 36) (v * 2 ^ mBit 3 1) (mBit 3 1)

/-! ### Signature and digest -/

/-- What `unpack_sig` writes: everything but the node stream, which stays in the signature. Digits `4, ..., 8` are the nonces, digits `149, ...` the top digits
of the path nodes. -/
structure SigInMem (s : MachineState) (p : ParsedSig) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 (p.non t)
  hi : ∀ j : Fin N_MERKLE, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j.val))) = BitVec.ofNat 64 (p.hi j)

/-- A decoded message digest. -/
structure DigestInMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)

/-- Words written by `decode_hmsg_fields`. -/
def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]

/-! ### Ideal pieces that single routines compute -/

/-- Verify layers `l, ..., l + n`; the result is the public key that the last one gives. -/
def layersM (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) : Nat → Nat → Node × Node → OracleComp HashSpec (Option PublicKey)
  | n, l, msg => do
    match ← verifyLayerM p sg pkSum authTop l msg with
    | none => pure none
    | some (m, pk) => match n with
      | 0 => pure (some pk)
      | n' + 1 => layersM p sg pkSum authTop n' (l + 1) m


private def runLayers (step : Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey))) :
    Nat → Nat → Node × Node → OracleComp HashSpec (Option PublicKey)
  | n, l, msg => do
    match ← step l msg with
    | none => pure none
    | some (m, k) => match n with
      | 0 => pure (some k)
      | n' + 1 => runLayers step n' (l + 1) m

private theorem runLayers_eq (p : HTPos) (sg : ParsedSig) (ps t n l : Nat) (m : Node × Node) :
    runLayers (verifyLayerM p sg ps t) n l m = layersM p sg ps t n l m := by
  induction n generalizing l m with
  | zero => rw [runLayers, layersM]
  | succ n ih =>
    rw [runLayers, layersM]
    refine bind_congr fun o => ?_
    rcases o with _ | ⟨m', k⟩
    · rfl
    · exact ih _ _

private theorem runFour (step : Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey))) (pk : PublicKey) (m0 : Node × Node) :
    (do
      match ← step 0 m0 with
      | none => pure false
      | some (m1, _) => match ← step 1 m1 with
        | none => pure false
        | some (m2, _) => match ← step 2 m2 with
          | none => pure false
          | some (m3, _) => match ← step 3 m3 with
            | none => pure false
            | some (_, pk') => pure (pk' == pk)) =
    (do let o ← runLayers step 3 0 m0; pure (match o with | none => false | some k => k == pk)) := by
  simp only [runLayers, bind_assoc]
  refine bind_congr fun x0 => ?_
  rcases x0 with _ | ⟨m1, r1⟩ <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x1 => ?_
  rcases x1 with _ | ⟨m2, r2⟩ <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x2 => ?_
  rcases x2 with _ | ⟨m3, r3⟩ <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x3 => ?_
  rcases x3 with _ | ⟨m4, r4⟩ <;> simp only [pure_bind]

/-- Parsing and layer iteration are checked while the oracle programs are variables. -/
def parsedWith
    (qMsg : ParsedSig → Query)
    (decH : BitVec 256 → Option (GoodDigest × Nat)) (join : ParsedSig → Nat → Option Nat)
    (pad : GoodDigest → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (pk : PublicKey)
    (lays : GoodDigest → ParsedSig → Nat → Node × Node → OracleComp HashSpec (Option PublicKey))
    (sg : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← hQuery (qMsg sg)
  match decH a with
  | none => pure false
  | some (gd, carry) => match join sg carry with
    | none => pure false
    | some authTop =>
      if !pad gd sg then pure false
      else do
        let m0 ← fts gd sg
        let o ← lays gd sg authTop m0
        pure (match o with | none => false | some k => k == pk)

def verifyParsedM (pk : PublicKey) (msg : Message) (sg : ParsedSig) : OracleComp HashSpec Bool :=
  parsedWith (fun x => wireHMsg (widen x.r) msg) decodeHMsg (fun x c => authTopJoin x.authTopRem c)
    (fun gd x => padOK gd.pos x) ftsVerifyM pk
    (fun gd x t m => layersM gd.pos x (pkUnpackSum pk) t 3 0 m) sg

private theorem verifyBody_eq_parsed
    (dec : Option ParsedSig) (qMsg : ParsedSig → Query)
    (decH : BitVec 256 → Option (GoodDigest × Nat)) (join : ParsedSig → Nat → Option Nat)
    (pad : GoodDigest → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (lay : GoodDigest → ParsedSig → Nat → Nat → Node × Node → OracleComp HashSpec (Option ((Node × Node) × PublicKey)))
    (pk : PublicKey)
    (lays : GoodDigest → ParsedSig → Nat → Node × Node → OracleComp HashSpec (Option PublicKey))
    (hl : ∀ gd sg t m, runLayers (lay gd sg t) 3 0 m = lays gd sg t m) :
    verifyBody dec qMsg decH join pad fts lay pk =
      (match dec with
      | none => pure false
      | some sg => parsedWith qMsg decH join pad fts pk lays sg) := by
  unfold verifyBody
  cases dec with
  | none => rfl
  | some sg =>
    unfold parsedWith
    refine bind_congr fun a => ?_
    rcases decH a with _ | ⟨gd, carry⟩
    · rfl
    simp only
    cases join sg carry with
    | none => rfl
    | some t =>
      simp only
      split_ifs
      · rfl
      refine bind_congr fun m => ?_
      rw [← hl]
      exact runFour (lay gd sg t) pk m

theorem verifyIdeal_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedM pk msg sg := by
  exact verifyBody_eq_parsed (decodeSig sig) (fun sg => wireHMsg (widen sg.r) msg) decodeHMsg
    (fun sg c => authTopJoin sg.authTopRem c) (fun gd sg => padOK gd.pos sg)
    ftsVerifyM (fun gd sg authTop l m => verifyLayerM gd.pos sg (pkUnpackSum pk) authTop l m) pk
    (fun gd sg authTop m0 => layersM gd.pos sg (pkUnpackSum pk) authTop 3 0 m0)
    fun gd sg authTop m0 => runLayers_eq gd.pos sg _ authTop 3 0 m0

end ShrincsGolfCandidate.S2769.Machine
