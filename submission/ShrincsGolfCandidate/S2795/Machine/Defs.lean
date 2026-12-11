import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-!
# Memory predicates and ideal pieces for the routine specs

Conventions of every spec: it starts at the entry of the routine and ends after its return (`Ret`). `SimRun` gives lockstep with the ideal
computation: same output, same hash calls in the same order. Costs are counted as "130 per compression plus a constant" (`Cost`).
-/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

/-! ### Control, registers, costs -/

/-- Return to `ra`; only registers in `clob` and words in `rs` changed. -/
def Ret (s t : MachineState) (clob : List Reg) (rs : List (Nat × Nat)) : Prop :=
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved clob s t ∧ MemEqOutside rs s t

/-- Registers that leaf routines may change (`ra` is kept). -/
def leafClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
/-- `unpack_sig`, `bgs_verify` and `ht_verify` keep only `sp` (and `gp`, `tp`). -/
def allClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- The stack pointer is aligned and has `n` free bytes above the work memory. -/
def StackOK (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ 0x200000 + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
/-- The `n` bytes below the stack pointer. -/
def stk (s : MachineState) (n : Nat) : Nat × Nat := ((s.getReg .x2).toNat - n, (s.getReg .x2).toNat)

/-- At most `K` cycles besides the hash calls, and at most `B` compressions. -/
def Cost (c : ExecCost) (K B : Nat) : Prop := c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B

/-- A node in three registers. -/
def NodeRegs (s : MachineState) (a b c : Reg) (nd : Node) : Prop :=
  s.getReg a = nodeLo0 nd ∧ s.getReg b = nodeLo1 nd ∧ s.getReg c = BitVec.ofNat 64 (nodeHiBit nd)
/-- A number below `2 ^ 129` in three registers. -/
def NatRegs (s : MachineState) (a b c : Reg) (x : Nat) : Prop :=
  s.getReg a = BitVec.ofNat 64 x ∧ s.getReg b = BitVec.ofNat 64 (x / 2 ^ 64) ∧ s.getReg c = BitVec.ofNat 64 (x / 2 ^ 128)

/-! ### Memory -/

/-- A number below `2 ^ 128` in two words. -/
def W2At (s : MachineState) (a : Word) (x : Nat) : Prop := s.getMem a = BitVec.ofNat 64 x ∧ s.getMem (a + 8#64) = BitVec.ofNat 64 (x / 2 ^ 64)
def MsgInMem (s : MachineState) (msg : Message) : Prop := ∀ i < 4, s.getMem (BitVec.ofNat 64 (48 + 8 * i)) = msg.extractLsb' (64 * i) 64
def PkInMem (s : MachineState) (pk : PublicKey) : Prop := s.getMem 32#64 = pk.extractLsb' 0 64 ∧ s.getMem 40#64 = pk.extractLsb' 64 64
/-- The last hash answer. -/
def HoutAt (s : MachineState) (ans : BitVec 256) : Prop := ∀ i < 4, s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = ans.extractLsb' (64 * i) 64
/-- The data section of sign and verify. -/
def RodataAt (s : MachineState) : Prop := ∀ i < 155, s.getMem (BitVec.ofNat 64 (RODATA_LO + 8 * i)) = roWords.getD i 0
/-- The metadata row of layer `l` at `m`. -/
def MetaAt (s : MachineState) (m : Word) (l : Nat) : Prop := ∀ i < 16, s.getMem (m + BitVec.ofNat 64 (8 * i)) = roWords.getD (16 * l + i) 0

/-- Address of chain slot `i` (guard value, 46 edges, then the WOTS chains of the four layers) and of path node `j`. -/
def slotA (i : Nat) : Nat := 0x2000 + 32 * i
def mnodeA (j : Nat) : Nat := 0x30a0 + 32 * j

/-- Digits of the current layer, and of the current few-time round. -/
def WDigs (s : MachineState) (ds : List Nat) (n : Nat) : Prop := ∀ c < n, s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (ds.getD c 0)
def FDigs (s : MachineState) (r : Nat) (ds : List Nat) : Prop := ∀ d < (caps r).length, s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 (ds.getD d 0)

/-- Counting table: entry `x` of row `k` is the number of `k`-digit words with digits below `w` and sum `x`. -/
def DpInMem (s : MachineState) (tbl w V : Nat) : Prop := ∀ k ≤ 11, ∀ x ≤ V, s.getMem (BitVec.ofNat 64 (tbl + 8192 * k + 512 + 8 * x)) = BitVec.ofNat 64 (cntW w k x)
/-- Counting table of layer `l`. -/
def dpA (l : Nat) : Nat := if l % 2 = 0 then 0x28000 else 0x10000

/-- Polynomial coefficients as `coefs` leaves them: 32 bytes each, address of the last one at offset 288. -/
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
  pos : 1 ≤ cs.length
  len : cs.length ≤ 9
  lt : ∀ x ∈ cs, x < P_F
  mem : ∀ i < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
  last : s.getMem (a + 288#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))

/-- A tree of layer `l` without its root: node `i` of height `k` is at `heap + 32 (2 ^ (H - k) + i)`. All nodes are below `2 ^ 128`: sign divides
some of them by their two low words only. -/
structure HeapAt (s : MachineState) (heap : Word) (l : Nat) (lv : List (List Node)) : Prop where
  deep : (lv.getD 0 []).length = htDeep l
  len : ∀ k, 1 ≤ k → k < htHeight l → (lv.getD k []).length = 2 ^ (htHeight l - k)
  lt : ∀ k < htHeight l, ∀ nd ∈ lv.getD k [], nd.toNat < CARRY_RADIX
  mem : ∀ k < htHeight l, ∀ i < (lv.getD k []).length, NodeAt s (heap + BitVec.ofNat 64 (32 * (2 ^ (htHeight l - k) + i))) ((lv.getD k []).getD i 0)

/-- A parsed signature: what `unpack_sig` writes and `pack_sig` reads. -/
structure SigInMem (s : MachineState) (p : ParsedSig) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 33).setWidth 64
  ctr : ∀ l : Fin 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (p.ctr l)
  carried : ∀ c < 5, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * c)) (p.carried c)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (p.node j)

/-- A decoded message digest. -/
structure DigestInMem (s : MachineState) (gd : GoodDigest) : Prop where
  pos : s.getMem ADDR_POS = BitVec.ofNat 64 gd.pos.nat
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
  own0 : s.getMem ADDR_UINIT = BitVec.ofNat 64 (gd.owner 0)
  uLog : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog
  sing1 : s.getMem (ADDR_SINGLE + 8#64) = BitVec.ofNat 64 (mnodeA gd.pos.uLog)
  sing3 : s.getMem (ADDR_SINGLE + 24#64) = BitVec.ofNat 64 (mnodeA 5)
  leaves : ∀ r < 15, s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.ch.leaf r)
  owners : ∀ r < 15, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) = BitVec.ofNat 64 (gd.owner r)
  words : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (gd.ch.wd r).val

/-- Words written by `decode_hmsg_fields`. -/
def digestRange : List (Nat × Nat) := [(0x10e0, 0x1120), (0x13c8, 0x13e0), (0x1400, 0x1578)]

/-! ### Ideal pieces that single routines compute -/

/-- Verify layers `l, ..., l + n`; the result is the root hash of the last one. -/
def layersM (p : HTPos) (sg : ParsedSig) (authTop : Node) : Nat → Nat → Node × Node → OracleComp HashSpec (Option (BitVec 256))
  | n, l, msg => do
    match ← verifyLayerM p sg authTop l msg with
    | none => pure none
    | some (m, raw) => match n with
      | 0 => pure (some raw)
      | n' + 1 => layersM p sg authTop n' (l + 1) m

/-- Verification after the signature is parsed. -/
def verifyParsedM (pk : PublicKey) (msg : Message) (sg : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← hQuery (wireHMsg sg.r msg)
  match decodeHMsg a with
  | none => pure false
  | some (gd, carry) => match authTopJoin sg.authTopRem carry with
    | none => pure false
    | some authTop => do
      let m0 ← ftsVerifyM gd sg
      let o ← layersM gd.pos sg authTop 3 0 m0
      pure (match o with | none => false | some raw => pkRootOf raw == pk)

theorem verifyIdeal_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedM pk msg sg := by
  unfold verifyIdeal
  cases decodeSig sig with
  | none => rfl
  | some sg =>
    simp only [verifyParsedM]
    refine bind_congr fun a => ?_
    rcases decodeHMsg a with _ | ⟨gd, carry⟩
    · rfl
    simp only
    cases authTopJoin sg.authTopRem carry with
    | none => rfl
    | some authTop =>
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

/-- Sign layers `l, ..., l + n`: what each layer adds, or the layer that failed. -/
def signLayersM (seed : BitVec 128) (lv3 : List (List Node)) (p : HTPos) : Nat → Nat → Node × Node → OracleComp HashSpec (Nat ⊕ List LayerOut)
  | 0, _, _ => pure (.inr [])
  | n + 1, l, msg => do
    match ← signLayerM seed lv3 p l msg with
    | none => pure (.inl l)
    | some o => do
      match ← signLayersM seed lv3 p n (l + 1) o.top with
      | .inl k => pure (.inl k)
      | .inr os => pure (.inr (o :: os))

theorem signAttemptM_eq (seed : BitVec 128) (lv3 : List (List Node)) (r : RVal) (gd : GoodDigest) :
    signAttemptM seed lv3 r gd = (do
      let (m0, guard, eds, fpath) ← ftsSignM seed gd
      match ← signLayersM seed lv3 gd.pos 4 0 m0 with
      | .inl l => pure (.inl l)
      | .inr os => pure (.inr (encodeSig (mkSig r (topSib lv3 gd.pos.lf3.val) guard (fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)) eds fpath)))) := by
  unfold signAttemptM
  refine bind_congr fun x => ?_
  obtain ⟨m0, guard, eds, fpath⟩ := x
  simp only [signLayersM, bind_assoc]
  refine bind_congr fun x0 => ?_
  cases x0 <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x1 => ?_
  cases x1 <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x2 => ?_
  cases x2 <;> simp only [pure_bind, bind_assoc]
  refine bind_congr fun x3 => ?_
  cases x3 <;> simp only [pure_bind] <;> rfl

/-- What layer `l` leaves in memory for `pack_sig`. -/
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) o.a0Rem
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  single : ∀ j < singleLen p l, NodeAt s (BitVec.ofNat 64 (mnodeA (singleOff p l + j))) (o.path.getD (1 + j) 0)
  double : ∀ j < htDbl l, NodeAt s (BitVec.ofNat 64 (mnodeA (dblOff l + j))) (o.path.getD (1 + singleLen p l + j) 0)

end ShrincsGolfCandidate.S2795.Machine.Specs
