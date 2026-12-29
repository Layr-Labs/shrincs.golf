import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Machine.Defs
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
set_option maxRecDepth 8000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
def RodataAt (s:MachineState):Prop := ∀ i < 178, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0
def MetaAt (s:MachineState) (m:Word) (l:Nat):Prop := ∀ i < 16, s.getMem (m + BitVec.ofNat 64 (8 * i)) = roWords.getD (16 * l + i) 0
def slotBase (p:HTPos) (sg:ParsedSig) (j:Nat):Nat :=
  (if h:j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) * 2 ^ 120 + (sg.stream.extractLsb' (slotOff p j) (120 - (slotBits p).getD j 0)).toNat * 2 ^ (slotBits p).getD j 0
structure SlotAt (s:MachineState) (a v b:Nat):Prop where
  lo:s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 v
  hi:s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (v / 2 ^ 64)
  mask:s.getMem (BitVec.ofNat 64 (a + 24)) = BitVec.ofNat 64 (2 ^ b - 1)
def SlotsInMem (s:MachineState) (p:HTPos) (sg:ParsedSig):Prop := ∀ j < 36, SlotAt s (mnodeA j) (slotBase p sg j) ((slotBits p).getD j 0)
def TopSlot (s:MachineState) (v:Nat):Prop:=SlotAt s (mnodeA 36) (v * 2 ^ mBit 3 1) (mBit 3 1)
structure SigInMem (s:MachineState) (p:ParsedSig):Prop where
  r0:s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1:s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l:Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  top:W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 (p.non t)
  hi : ∀ j:Fin N_MERKLE, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (149 + j.val))) = BitVec.ofNat 64 (p.hi j)
structure DigestInMem (s:MachineState) (gd:GoodDigest):Prop where
  pos:s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0:s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog:s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r:Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)
def digestRange:List (Nat × Nat):=[(0x10e0, 0x1120), (0x1400, 0x1578)]
def layersM (p:HTPos) (sg:ParsedSig) (pkSum authTop:Nat):Nat → Nat → Node × Node → OracleComp HashSpec (Option PublicKey)
  | n, l, msg => do
    match ← verifyLayerM p sg pkSum authTop l msg with
    | none => pure none
    | some (m, pk) => match n with
      | 0 => pure (some pk)
      | n' + 1 => layersM p sg pkSum authTop n' (l + 1) m
def verifyParsedM (pk:PublicKey) (msg:Message) (sg:ParsedSig):OracleComp HashSpec Bool:=do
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
theorem verifyIdeal_eq (pk:PublicKey) (msg:Message) (sig:Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedM pk msg sg:=by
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
def DataAt (data:List Byte) (base:Nat) (s:MachineState):Prop :=
  ∀ i, 8 * i < data.length →
    s.getMem (BitVec.ofNat 64 (base + 8 * i)) = bytesToWordLE ((data.drop (8 * i)).take 8)
abbrev RodataAt:=DataAt verifyData RO_FOLD_ODD
abbrev VF_RO_ROUNDS:Nat:=0xfffc70
abbrev VF_RO_DIVS:Nat:=0xfffea0
def vfDesc:=(dataSections.getD 18 (0, [])).2
def vfMeta:=vfDesc.take 512
def vfRounds:=(vfDesc.drop 712).take 120
def vfCells:List (BitVec 32) :=
  let ds:=suffixDivisors.reverse.map (BitVec.ofNat 32)
  ds.take 10 ++ (ds.drop 41).take 2
def vfDivBytes:List Byte :=
  vfCells.flatMap fun c =>
    (List.range 4).map fun j =>
      extractByte (c.zeroExtend 64) j
def vfIx (i:Nat) :=
  if i < 2 then i else if i < 34 then 2 else i - 31
def vfAddr (i:Nat) :=
  0xfffecc - 4 * vfIx i
def VfLow (bs:List Byte) (s:MachineState):Prop :=
  ∀ i, 8*i < bs.length → (i < 4700 ∨ 4702 ≤ i) →
    s.getMem (BitVec.ofNat 64 (0xff3c90 + 8*i)) =
      bytesToWordLE ((bs.drop (8*i)).take 8)
theorem gapJoin {x m y:List Byte} {s:MachineState}
    (hx:DataAt x 0xff3c90 s) (hy:DataAt y 0xffcf80 s)
    (lx:x.length = 37600) (lm:m.length = 16) :
    VfLow (x ++ (m ++ y)) s:=by
  intro i hi hg
  rw [List.length_append,List.length_append] at hi
  rcases hg with h|h
  · rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact hx i (by omega)
  · have e:=hy (i-4702) (by omega)
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
        List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
    rw [show 0xffcf80+8*(i-4702) = 0xff3c90+8*i by omega,
        show 8*(i-4702) = 8*i-x.length-m.length by omega] at e
    exact e
structure VfRodataAt (s:MachineState):Prop where
  low:VfLow (verifyData.take 47904) s
  md:DataAt vfMeta RO_META s
  rounds:DataAt vfRounds VF_RO_ROUNDS s
  divs:DataAt vfDivBytes VF_RO_DIVS s
  mask0:s.getMem 0xffffe0#64 = 0xff3fd77f26381448#64
  mask1:s.getMem 0xffffe8#64 = 0xff3f17ffff3f17ff#64
  mask2:s.getMem 0xfffff0#64 = 0xff#64
def slotBase (p:HTPos) (sg:ParsedSig) (j:Nat):Nat :=
  let k:=slotIndex p j
  let hi:=if h:k < N_MERKLE then sg.hi ⟨k, h⟩ else 0
  let lo:=(sg.stream.extractLsb' (slotOff p j) (slotWidth p j)).toNat
  (hi * 2 ^ slotWidth p j + lo) * slotMod p j
theorem _root_.ShrincsGolfCandidate.S2769.Machine.sibAt_eq
    (p:HTPos) (sg:ParsedSig) (j:Nat) (cur:Node) :
    sibAt p sg j cur = BitVec.ofNat 129 (slotBase p sg j + cur.toNat % slotMod p j):=rfl
structure SlotAt (s:MachineState) (a value modulus:Nat):Prop where
  lo:s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 value
  hi:s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (value / 2 ^ 64)
  modulusWord:s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 modulus
  radixResidue:s.getMem (BitVec.ofNat 64 (a + 24)) = BitVec.ofNat 64 (2 ^ 64 % modulus)
def SlotsInMem (s:MachineState) (p:HTPos) (sg:ParsedSig):Prop :=
  ∀ j < 36, SlotAt s (mnodeA j) (slotBase p sg j) (slotMod p j)
def TableAt (s:MachineState):Prop :=
  ∀ i < 8, s.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = opWords.getD i 0
end Survive
end ShrincsGolfCandidate.S2769.Machine
